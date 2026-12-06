# Rubik's Cube solver

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/li1233-stack/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/li1233-stack/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261206)

An original implementation of Kociemba's two-phase algorithm, written from
the algorithm itself (no public solver code is used).

## How it works

The cube is kept in cubie form (corner/edge permutation and orientation).
Two searches, both iterative-deepening A* (IDA*):

- **Phase 1** drives the cube into the subgroup G1 (all corners and edges
  oriented, the four UD-slice edges back in the slice), using the
  coordinates twist / flip / slice and two combined pruning tables,
  `(flip, slice)` and `(twist, slice)`, built by breadth-first search.
- **Phase 2** solves inside G1 with the ten moves U, U2, U', D, D2, D',
  R2, L2, F2, B2, using corner-permutation, edge-permutation and
  slice-permutation coordinates and two combined pruning tables,
  `(corner perm, slice perm)` and `(edge perm, slice perm)`.

Phase 1 runs by iterative deepening from its lower bound to depth 12. At
each depth many phase-1 solutions are enumerated (a solution whose last
move is itself a phase-2 move is skipped — dropping it gives a shorter
phase-1 solution for the same total) and each is finished in phase 2; only
a total shorter than the best so far is accepted, so phase-2 searches stay
shallow as the best improves. Opposite-face moves are only tried in the
order U D, R L, F B, since the two orders of a commuting pair reach the
same cube.

All pruning tables are generated at run time from the move tables. Every
search is bounded by fixed node counts, never by the wall clock, so two
runs produce identical bytes.

## Files

- `main.ts` — the whole solver (entry point, run as `node main.ts`).
- `LICENSE` — MIT.

## Local run

```
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
