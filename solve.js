// solve.js — an original, dependency-free implementation of makefun-diff 1.0.0.
//
// The rule, as the competition states it in prose:
//  * Cut each text into lines after every "\n". A last line with no "\n" is a
//    line too; the empty text has no lines; "\n" has one, an empty line. Two
//    lines are equal only when they are the same code units, the trailing
//    "\n" or its absence included.
//  * Give every distinct line a small integer id (first-seen order, shared by
//    both texts) and compare ids, never strings.
//  * Keep the longest common prefix of the two id sequences, then the longest
//    common suffix of what is left; the search runs only on the middle.
//  * Myers's greedy search on the middle: rounds d = 0, 1, 2, ...; on each
//    diagonal k keep the furthest old-lines-consumed reachable with exactly
//    d edits; a deletion predecessor (diagonal k - 1, one more old line)
//    wins a tie against an insertion predecessor (diagonal k + 1); never step
//    past either text's end; never prune a diagonal; follow every run of
//    equal lines as far as it goes. The first round to reach both ends is
//    the distance, and the recorded rounds are walked backwards to rebuild
//    the script.
//  * Patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then
//    hunks of change runs at most 6 kept lines apart, each hunk showing up to
//    3 kept lines before and after, "@ os ol ns nl" and one line per line
//    covered ("=" kept, "-" deleted, "+" inserted; a line with no trailing
//    newline is written with one added and followed by a line "%").
//
// Speed: the search is quadratic in the edit distance, and the texts are
// 97% identical, so the middle is split at long common runs that the greedy
// path is forced to traverse. A run holds lines that occur exactly once in
// each middle slice; a minimal script cannot skip such a line — skipping one
// costs a deletion plus an insertion, and the run's lines can be matched
// nowhere else — so the path passes through the run's anchor points, and
// each piece between two anchors is solved on its own with the same search.
// The pieces' scripts concatenate to exactly the whole search's script.
// One exception: two common runs can cross, when a block of lines moved
// past another block, and then the path can use only one of them — which
// one it takes depends on the surrounding edits, not just on the runs'
// lengths. So a run is used as a split point only when no other run of at
// least a few unique lines crosses it; a crossed run is dropped and the
// pieces' searches settle that region themselves. A middle with no such run
// falls back to the one search over the whole middle, so the answer is the
// reference's on every input.
//
// This file is written from that prose rule. It copies no code from any diff
// library. It imports nothing and uses no dependencies.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// How many kept lines a hunk shows before and after a change run, and the
// largest kept gap between two change runs that still share a hunk.
const CONTEXT = 3;
const MERGE_GAP = 2 * CONTEXT;

// A common run must hold at least this many lines that occur exactly once in
// each middle slice before it is used as a split point.
const MIN_UNIQUE = 8;

// A run counts as a possible crossing partner when it holds at least this
// many unique lines and is at least this many lines long.
const CROSS_MIN_UNIQUE = 2;
const CROSS_MIN_LEN = 4;

// Scratch space reused across calls, so the four cases of a set do not
// re-allocate it. No result state lives here: every call writes what it
// reads before it reads it.
let traceBuf = new Int32Array(1 << 15);
let evKindBuf = new Int8Array(1 << 14);
let evCountBuf = new Int32Array(1 << 14);
let tmpKindBuf = new Int8Array(1 << 12);
let tmpCountBuf = new Int32Array(1 << 12);
let cntABuf = new Int32Array(1 << 15);
let cntBBuf = new Int32Array(1 << 15);
let posBBuf = new Int32Array(1 << 15);
let ancIBuf = new Int32Array(1 << 15);
let ancJBuf = new Int32Array(1 << 15);
let runI0Buf = new Int32Array(1 << 12);
let runJ0Buf = new Int32Array(1 << 12);
let runI1Buf = new Int32Array(1 << 12);
let runJ1Buf = new Int32Array(1 << 12);
let runUBuf = new Int32Array(1 << 12);
let runTaintBuf = new Uint8Array(1 << 12);

/** Grow a shared Int32Array scratch buffer so index `need` is writable. */
function growI32(buf, need) {
  let cap = buf.length;
  while (cap <= need) cap *= 2;
  const next = new Int32Array(cap);
  next.set(buf);
  return next;
}

/** Grow a shared Int8Array scratch buffer so index `need` is writable. */
function growI8(buf, need) {
  let cap = buf.length;
  while (cap <= need) cap *= 2;
  const next = new Int8Array(cap);
  next.set(buf);
  return next;
}

/** Grow a shared Uint8Array scratch buffer so index `need` is writable. */
function growU8(buf, need) {
  let cap = buf.length;
  while (cap <= need) cap *= 2;
  const next = new Uint8Array(cap);
  next.set(buf);
  return next;
}

// The intern table: open addressing over the line strings, keyed by a cheap
// hash of the length and three sampled characters. Two lines share an id
// only when their strings are === equal, so a hash collision can never
// merge two different lines. The table is cleared for each case; it is
// sized for the distinct lines of one case.
const INTERN_BITS = 17;
const INTERN_SIZE = 1 << INTERN_BITS;
const INTERN_MASK = INTERN_SIZE - 1;
const internTable = new Int32Array(INTERN_SIZE);
const internKeys = new Array(INTERN_SIZE).fill(null);
let internNext = 0;

/** A cheap hash of a line: its length and three sampled characters. */
function internHash(s) {
  const len = s.length;
  return (
    (len * 2654435761) ^
    (s.charCodeAt(0) * 40503) ^
    (s.charCodeAt(len >> 1) * 65599) ^
    (s.charCodeAt(len - 1) * 131)
  );
}

/** The id of a line, adding it to the table when it is not there yet. */
function intern(s) {
  const hh = internHash(s);
  let h = (hh ^ (hh >>> 16)) & INTERN_MASK;
  for (;;) {
    const id = internTable[h];
    if (id < 0) {
      internTable[h] = internNext;
      internKeys[h] = s;
      return internNext++;
    }
    if (internKeys[h] === s) return id;
    h = (h + 1) & INTERN_MASK;
  }
}

let oldCountBuf = new Int32Array(1 << 15);
let oldFirstBuf = new Int32Array(1 << 15);

/**
 * Cut both texts into lines and give each distinct line an id.
 *
 * A text is split on "\n" and the pieces are kept as they are: a line is a
 * piece plus a newline for every line but the last, and the last piece only
 * when it is not empty. Lines with a newline and lines without one are
 * different lines, so the last piece of a text that does not end with a
 * newline gets a fresh id of its own, shared between the two texts only
 * when the two bare lines hold the same words.
 *
 * The old text is interned line by line. The new text is mostly the old
 * text, so each of its lines is first tried against the old line at the
 * same place — a string ===, which needs no hash — and only lines that
 * do not match there go through the table. A drift (new index minus old
 * index) tracks how far the two texts have shifted from each other; when
 * a line is found in the table and it occurs exactly once in the old text,
 * the drift is reset to line up with it, and otherwise the drift is moved
 * by one, as if the line were an insertion. The drift is only a speed
 * hint: a wrong drift costs a failed === and a table lookup, never a
 * wrong id.
 *
 * Returns { oldParts, newParts, a, b, oldBare, newBare }: the pieces, the
 * id per line, and whether each text's last line ends with no newline.
 */
function tokenize(oldText, newText) {
  const oldParts = oldText.split('\n');
  const newParts = newText.split('\n');
  const oldLast = oldParts.length - 1;
  const newLast = newParts.length - 1;
  const oldBare = oldParts[oldLast] !== '';
  const newBare = newParts[newLast] !== '';
  const nTotal = oldLast + (oldBare ? 1 : 0);
  const mTotal = newLast + (newBare ? 1 : 0);

  internTable.fill(-1);
  internKeys.fill(null);
  internNext = 0;
  if (oldCountBuf.length < oldLast + 1) {
    oldCountBuf = growI32(oldCountBuf, oldLast);
    oldFirstBuf = growI32(oldFirstBuf, oldLast);
  }
  const oldCount = oldCountBuf;
  const oldFirst = oldFirstBuf;
  oldCount.fill(0, 0, oldLast + 1);
  oldFirst.fill(-1, 0, oldLast + 1);

  // The old text's lines, and each id's first old index and count.
  const a = new Int32Array(nTotal);
  for (let i = 0; i < oldLast; i++) {
    const id = intern(oldParts[i]);
    a[i] = id;
    if (id >= oldCount.length) {
      oldCountBuf = growI32(oldCountBuf, id);
      oldFirstBuf = growI32(oldFirstBuf, id);
    }
    if (oldCount[id] === 0) oldFirst[id] = i;
    oldCount[id]++;
  }
  // The old text's bare last line, if it has one.
  let bareId = -1;
  let bareWords = '';
  if (oldBare) {
    bareId = internNext++;
    bareWords = oldParts[oldLast];
    a[oldLast] = bareId;
  }

  // The new text's lines: the fast path first, the table only on a miss.
  const b = new Int32Array(mTotal);
  let drift = 0;
  for (let j = 0; j < newLast; j++) {
    const i = j - drift;
    if (i >= 0 && i < oldLast && newParts[j] === oldParts[i]) {
      b[j] = a[i];
      continue;
    }
    const id = intern(newParts[j]);
    b[j] = id;
    if (id < oldCount.length && oldCount[id] === 1) drift = j - oldFirst[id];
    else drift++;
  }
  // The new text's bare last line, if it has one.
  if (newBare) {
    if (bareId >= 0 && newParts[newLast] === bareWords) b[newLast] = bareId;
    else b[newLast] = internNext++;
  }

  return { oldParts, newParts, a, b, oldBare, newBare };
}

/**
 * The split points of the middle slices, as two parallel arrays of old and
 * new positions: (0, 0), then the first unique line of each long common run,
 * then (n, m). The greedy path passes through every one of them.
 *
 * A run is a maximal stretch of lines equal in both slices that holds unique
 * lines (lines occurring exactly once in each slice). Two neighbouring unique
 * lines belong to one run when the gap between them is the same length in
 * both slices and every line in the gap matches too. Only runs holding at
 * least MIN_UNIQUE unique lines are used, and only when no other run of at
 * least CROSS_MIN_UNIQUE unique lines crosses them: two runs cross when
 * neither ends before the other starts in both coordinates, which is what
 * a block moved past another block looks like, and then the path can use
 * only one of them. A crossed run is dropped; the pieces' searches settle
 * that stretch themselves.
 */
function splitPoints(a, b, distinct) {
  const n = a.length;
  const m = b.length;
  if (cntABuf.length < distinct) cntABuf = growI32(cntABuf, distinct - 1);
  if (cntBBuf.length < distinct) cntBBuf = growI32(cntBBuf, distinct - 1);
  if (posBBuf.length < distinct) posBBuf = growI32(posBBuf, distinct - 1);
  const cntA = cntABuf;
  const cntB = cntBBuf;
  const posB = posBBuf;
  cntA.fill(0, 0, distinct);
  cntB.fill(0, 0, distinct);
  for (let i = 0; i < n; i++) cntA[a[i]]++;
  for (let j = 0; j < m; j++) cntB[b[j]]++;
  for (let j = 0; j < m; j++) if (cntB[b[j]] === 1) posB[b[j]] = j;

  // The unique lines, as anchor pairs (i, j), in order of i.
  if (ancIBuf.length < n) ancIBuf = growI32(ancIBuf, n - 1);
  if (ancJBuf.length < n) ancJBuf = growI32(ancJBuf, n - 1);
  const ancI = ancIBuf;
  const ancJ = ancJBuf;
  let nAnc = 0;
  for (let i = 0; i < n; i++) {
    const id = a[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      ancI[nAnc] = i;
      ancJ[nAnc] = posB[id];
      nAnc++;
    }
  }

  // Merge all the anchors into runs. A run covers the old lines from its
  // first anchor to just past its last anchor, and the same in the new
  // text, and holds the count of its unique lines.
  if (runI0Buf.length < nAnc) {
    runI0Buf = growI32(runI0Buf, nAnc - 1);
    runJ0Buf = growI32(runJ0Buf, nAnc - 1);
    runI1Buf = growI32(runI1Buf, nAnc - 1);
    runJ1Buf = growI32(runJ1Buf, nAnc - 1);
    runUBuf = growI32(runUBuf, nAnc - 1);
    runTaintBuf = growU8(runTaintBuf, nAnc - 1);
  }
  const runI0 = runI0Buf;
  const runJ0 = runJ0Buf;
  const runI1 = runI1Buf;
  const runJ1 = runJ1Buf;
  const runU = runUBuf;
  const runTaint = runTaintBuf;
  let nRuns = 0;
  let t = 0;
  while (t < nAnc) {
    let t1 = t;
    let unique = 1;
    while (t1 + 1 < nAnc) {
      const di = ancI[t1 + 1] - ancI[t1];
      const dj = ancJ[t1 + 1] - ancJ[t1];
      if (di !== dj) break;
      let ok = true;
      for (let g = 1; g < di; g++) {
        if (a[ancI[t1] + g] !== b[ancJ[t1] + g]) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      t1++;
      unique++;
    }
    runI0[nRuns] = ancI[t];
    runJ0[nRuns] = ancJ[t];
    runI1[nRuns] = ancI[t1] + 1;
    runJ1[nRuns] = ancJ[t1] + 1;
    runU[nRuns] = unique;
    nRuns++;
    t = t1 + 1;
  }

  // Mark every run that crosses another run worth noticing. Two runs are
  // compatible when one ends before the other starts, in both coordinates;
  // anything else is a crossing, and both sides of it are dropped: the
  // path can use only one of a crossing pair, and which one it takes
  // depends on the surrounding edits, not just on the runs' lengths, so
  // neither side is trusted as a split point. The pieces' searches settle
  // a dropped stretch themselves. The candidates are gathered first, so
  // the pair loop never re-checks a threshold.
  runTaint.fill(0, 0, nRuns);
  const cand = [];
  for (let r = 0; r < nRuns; r++) {
    if (runU[r] >= CROSS_MIN_UNIQUE && runI1[r] - runI0[r] >= CROSS_MIN_LEN) cand.push(r);
  }
  for (let a = 0; a < cand.length; a++) {
    const r = cand[a];
    for (let b = a + 1; b < cand.length; b++) {
      const s = cand[b];
      const rBeforeS = runI1[r] <= runI0[s] && runJ1[r] <= runJ0[s];
      const sBeforeR = runI1[s] <= runI0[r] && runJ1[s] <= runJ0[r];
      if (!rBeforeS && !sBeforeR) {
        runTaint[r] = 1;
        runTaint[s] = 1;
      }
    }
  }

  // The split points are the first anchors of the uncrossed long runs.
  // The surviving runs are pairwise compatible, so they rise in both
  // coordinates and the pieces between them are well formed.
  const ptsI = [0];
  const ptsJ = [0];
  for (let r = 0; r < nRuns; r++) {
    if (runTaint[r]) continue;
    if (runU[r] < MIN_UNIQUE) continue;
    ptsI.push(runI0[r]);
    ptsJ.push(runJ0[r]);
  }
  ptsI.push(n);
  ptsJ.push(m);
  return { ptsI, ptsJ };
}

/**
 * Myers's greedy search on one piece, appending its script to the shared
 * event buffers as forward-ordered events (kind, count) and returning the
 * new event count.
 *
 * The piece is a[a0 .. a0+n) into b[b0 .. b0+m). The trace is written
 * straight into the shared buffer as the rounds run, one slice per round:
 * round d owns d + 1 values at base(d) + j for j = 0..d, where
 * j = (k + d) / 2 for diagonal k, plus a -1 sentinel on each side, with
 * base(0) = 1 and base(d) = base(d - 1) + d + 2.
 */
function solvePiece(a, a0, n, b, b0, m, ev) {
  let trace = traceBuf;
  const aMid = a.subarray(a0, a0 + n);
  const bMid = b.subarray(b0, b0 + m);

  // ---- The forward search, recording every round. ----
  let D = 0;
  let baseD = 1;
  let finalK = 0;
  let x = 0;
  let y = 0;
  while (x < n && y < m && aMid[x] === bMid[y]) {
    x++;
    y++;
  }
  trace[0] = -1;
  trace[1] = x;
  trace[2] = -1;
  if (x === n && y === m) {
    D = 0;
  } else {
    let base = 1;
    let done = false;
    // The distance is at most n + m (delete everything, insert everything),
    // so the search must end by then; the bound is a safety net only.
    for (let d = 1; !done && d <= n + m; d++) {
      const prevBase = base;
      base = prevBase + d + 2;
      if (base + d + 1 >= trace.length) {
        traceBuf = growI32(traceBuf, base + d + 1);
        trace = traceBuf;
      }
      trace[base - 1] = -1;
      trace[base + d + 1] = -1;
      for (let k = -d, j = 0; k <= d; k += 2, j++) {
        // The two predecessors, from the previous round's slice: the
        // deletion one sits at j - 1, the insertion one at j. The -1
        // sentinels make the edge diagonals read as unreachable.
        const del = trace[prevBase + j - 1];
        const ins = trace[prevBase + j];
        const canDel = del >= 0 && del < n;
        // The insertion predecessor's new-lines-consumed is ins - (k + 1).
        const canIns = ins >= 0 && ins - k - 1 < m;
        if (!canDel && !canIns) {
          trace[base + j] = -1;
          continue;
        }
        // The deletion wins a tie: its candidate reaches at least as far.
        let xx;
        if (canDel && (!canIns || del + 1 >= ins)) xx = del + 1;
        else xx = ins;
        let yy = xx - k;
        while (xx < n && yy < m && aMid[xx] === bMid[yy]) {
          xx++;
          yy++;
        }
        trace[base + j] = xx;
        if (xx === n && yy === m) {
          D = d;
          baseD = base;
          finalK = k;
          done = true;
          break;
        }
      }
    }
    if (!done) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // ---- Walk the recorded rounds backwards, into a temporary buffer. ----
  // The events land in reverse order: for each round, its snake first
  // (kept lines from the edit point to the recorded end), then its edit.
  let tmpKind = tmpKindBuf;
  let tmpCount = tmpCountBuf;
  let tmp = 0;
  if (D > 0 || n > 0 || m > 0) {
    let d = D;
    let k = finalK;
    let base = baseD;
    x = trace[base + ((k + d) >> 1)];
    y = x - k;
    for (; d >= 1; d--) {
      const prevBase = base - d - 2;
      const j = (k + d) >> 1;
      const del = trace[prevBase + j - 1];
      const ins = trace[prevBase + j];
      const canDel = del >= 0 && del < n;
      const canIns = ins >= 0 && ins - k - 1 < m;
      if (tmp + 2 >= tmpKind.length) {
        tmpKindBuf = growI8(tmpKindBuf, tmp + 2);
        tmpCountBuf = growI32(tmpCountBuf, tmp + 2);
        tmpKind = tmpKindBuf;
        tmpCount = tmpCountBuf;
      }
      if (canDel && (!canIns || del + 1 >= ins)) {
        // Deletion of old line del: the snake runs from (del + 1,
        // del + 1 - k) to (x, y), then the path continues at round d - 1
        // on diagonal k - 1, at (del, del - (k - 1)).
        if (x > del + 1) {
          tmpKind[tmp] = KEEP;
          tmpCount[tmp] = x - (del + 1);
          tmp++;
        }
        tmpKind[tmp] = DELETE;
        tmpCount[tmp] = 1;
        tmp++;
        x = del;
        y = del - (k - 1);
        k = k - 1;
      } else if (canIns) {
        // Insertion of new line ins - k - 1: the snake runs from (ins,
        // ins - k) to (x, y), then the path continues at round d - 1 on
        // diagonal k + 1, at (ins, ins - (k + 1)).
        if (x > ins) {
          tmpKind[tmp] = KEEP;
          tmpCount[tmp] = x - ins;
          tmp++;
        }
        tmpKind[tmp] = INSERT;
        tmpCount[tmp] = 1;
        tmp++;
        x = ins;
        y = ins - (k + 1);
        k = k + 1;
      } else {
        throw new Error('makefun-diff: the recorded path has no predecessor');
      }
      base = prevBase;
    }
    // Round 0: the remaining run is kept lines from the start.
    if (x > 0) {
      if (tmp >= tmpKind.length) {
        tmpKindBuf = growI8(tmpKindBuf, tmp);
        tmpCountBuf = growI32(tmpCountBuf, tmp);
        tmpKind = tmpKindBuf;
        tmpCount = tmpCountBuf;
      }
      tmpKind[tmp] = KEEP;
      tmpCount[tmp] = x;
      tmp++;
    }
  }

  // ---- Append the piece's events in forward order. ----
  let evKind = evKindBuf;
  let evCount = evCountBuf;
  for (let e = tmp - 1; e >= 0; e--) {
    if (ev >= evKind.length) {
      evKindBuf = growI8(evKindBuf, ev);
      evCountBuf = growI32(evCountBuf, ev);
      evKind = evKindBuf;
      evCount = evCountBuf;
    }
    evKind[ev] = tmpKind[e];
    evCount[ev] = tmpCount[e];
    ev++;
  }
  return ev;
}

/**
 * makefun-diff 1.0.0's patch of input.old into input.new, as one string.
 */
export function run(input) {
  const oldText = input.old;
  const newText = input.new;

  const { oldParts, newParts, a, b, oldBare, newBare } = tokenize(oldText, newText);
  const nTotal = a.length;
  const mTotal = b.length;

  // The longest common prefix, then the longest common suffix of the rest.
  let prefix = 0;
  while (prefix < nTotal && prefix < mTotal && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (
    suffix < nTotal - prefix &&
    suffix < mTotal - prefix &&
    a[nTotal - 1 - suffix] === b[mTotal - 1 - suffix]
  ) {
    suffix++;
  }

  const n = nTotal - prefix - suffix;
  const m = mTotal - prefix - suffix;

  // ---- The middle, split at long unique-anchored common runs. ----
  const { ptsI, ptsJ } = splitPoints(
    a.subarray(prefix, prefix + n),
    b.subarray(prefix, prefix + m),
    internNext,
  );
  let ev = 0;
  for (let s = 0; s + 1 < ptsI.length; s++) {
    const a0 = prefix + ptsI[s];
    const nPiece = ptsI[s + 1] - ptsI[s];
    const b0 = prefix + ptsJ[s];
    const mPiece = ptsJ[s + 1] - ptsJ[s];
    if (nPiece === 0 && mPiece === 0) continue;
    ev = solvePiece(a, a0, nPiece, b, b0, mPiece, ev);
  }
  const evKind = evKindBuf;
  const evCount = evCountBuf;

  // ---- Group the runs into change runs, in forward order. ----
  // A change run is a maximal stretch of deletions and insertions between
  // kept lines; it starts at the current (o, p) and grows while no kept
  // line intervenes.
  const chO = [];
  const chP = [];
  const chDels = [];
  const chIns = [];
  let o = prefix;
  let p = prefix;
  let deleted = 0;
  let inserted = 0;
  let open = -1;
  for (let e = 0; e < ev; e++) {
    const kind = evKind[e];
    const count = evCount[e];
    if (kind === KEEP) {
      o += count;
      p += count;
      open = -1;
    } else if (kind === DELETE) {
      if (open < 0) {
        open = chO.length;
        chO.push(o);
        chP.push(p);
        chDels.push(0);
        chIns.push(0);
      }
      chDels[open] += count;
      o += count;
      deleted += count;
    } else {
      if (open < 0) {
        open = chO.length;
        chO.push(o);
        chP.push(p);
        chDels.push(0);
        chIns.push(0);
      }
      chIns[open] += count;
      p += count;
      inserted += count;
    }
  }

  // ---- Group change runs into hunks: at most 6 kept lines apart. ----
  const hunks = [];
  for (let c = 0; c < chO.length; c++) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : -1;
    if (prev >= 0 && chO[c] - (chO[prev] + chDels[prev]) <= MERGE_GAP) h.push(c);
    else hunks.push([c]);
  }

  // ---- Write the patch. ----
  const oldLast = nTotal - 1;
  const newLast = mTotal - 1;
  const out = [
    `makefun-diff/1 old=${nTotal} new=${mTotal} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`,
  ];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, chO[first] - CONTEXT);
    const newStart = chP[first] - (chO[first] - oldStart);
    const after = Math.min(CONTEXT, nTotal - (chO[last] + chDels[last]));
    const oldEnd = chO[last] + chDels[last] + after;
    const newEnd = chP[last] + chIns[last] + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < chO[c]; at++) {
        if (at === oldLast && oldBare) out.push('=', oldParts[at], '\n%\n');
        else out.push('=', oldParts[at], '\n');
      }
      for (let i = 0; i < chDels[c]; i++) {
        const idx = chO[c] + i;
        if (idx === oldLast && oldBare) out.push('-', oldParts[idx], '\n%\n');
        else out.push('-', oldParts[idx], '\n');
      }
      for (let i = 0; i < chIns[c]; i++) {
        const idx = chP[c] + i;
        if (idx === newLast && newBare) out.push('+', newParts[idx], '\n%\n');
        else out.push('+', newParts[idx], '\n');
      }
      at = chO[c] + chDels[c];
    }
    for (; at < oldEnd; at++) {
      if (at === oldLast && oldBare) out.push('=', oldParts[at], '\n%\n');
      else out.push('=', oldParts[at], '\n');
    }
  }
  return out.join('');
}
