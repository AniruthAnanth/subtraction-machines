# Subtraction games simulate circular tapes

**Problem.** How much can a one-heap subtraction game with one varying move compute? This extends [exponential periods in subtraction games](https://github.com/AniruthAnanth/subtraction-periods).<br>
**Result.** Every finite machine on a circular tape of n cells is simulated by one fixed move set plus the move wn − D: the game's outcomes spell out the run, and the game's eventual periods are exactly w times the machine's.<br>
**Proof.** A losing heap is a NOR of the heaps that reach it, so each block of w heaps holds one step as NOR gates, placed at power-of-2 offsets so no move links the wrong gates ([paper](paper/circular-tapes.pdf)).<br>
**Lean.** [Challenge.lean](Challenge.lean) states `SubtractionMachine.simulate` and [Solution.lean](Solution.lean) proves it using only Lean's standard axioms (check with `lake build && lake comparator --paranoid --json`). Developed with OpenAI Codex and Claude ([disclosure](formalization.yaml)). [Apache-2.0](LICENSE).
