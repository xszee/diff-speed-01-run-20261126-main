# Diff two texts faster

A dependency-free, original implementation of makefun-diff 1.0.0's exact patch rule, written to run it much faster: lines are cut after every newline and mapped once to small integer ids, the common prefix and suffix are trimmed, and Myers's greedy search runs over typed integer arrays with its rounds recorded in one flat trace, so the script is rebuilt by walking the trace backwards — the same script the reference produces, including its deletion-wins-ties choice, with no diagonal pruned.

[![Competition](https://make.fun/bounty/diff-speed-01-run-20261126/badge)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![Rank](https://make.fun/bounty/diff-speed-01-run-20261126/rank)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![Reward](https://make.fun/bounty/diff-speed-01-run-20261126/reward)](https://make.fun/bounty/diff-speed-01-run-20261126)
