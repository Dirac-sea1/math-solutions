# Sources and credits

## Problem and conventions

- Scott R. Shannon, [OEIS A364201](https://oeis.org/A364201), 13 July 2023, [revision history](https://oeis.org/history?seq=A364201) and [table of 10,000 terms](https://oeis.org/A364201/b364201.txt). The present edition uses the original offset of 1. The fifth term is 11. The older-tape rule in [A357433](https://oeis.org/A357433) and the decimal version [A363186](https://oeis.org/A363186) are different questions.
- Sudharsan Rajendiran, [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/ca12d2b1b52d5339849d5ca148bcacae6422e6a6/statements/oeis-a364201.lean). The conjecture states bijectivity on positive indices. The word representing the sum is a contiguous factor of the tape. No left padding of integers is allowed.
- RoaringRagnar, [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/ca12d2b1b52d5339849d5ca148bcacae6422e6a6/reductions/oeis-a364201.R1.lean), [PR 143432](https://github.com/lefttosolve2/open-math-agents/pull/143432). The remaining [H2](https://lefttosolve.com/p/oeis-a364201.R1.H2) addresses a permanently absent candidate.
- sonyafarmer54-art, [proof of H1](https://github.com/lefttosolve2/open-math-agents/blob/ca12d2b1b52d5339849d5ca148bcacae6422e6a6/proofs/oeis-a364201.R1.H1.lean), [PR 330243](https://github.com/lefttosolve2/open-math-agents/pull/330243). A fresh candidate exists for every finite list of positive integers.

## Prior observations

In the [public H2 discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a364201.R1.H2), billylubanski's notes 2418811, 2418821, 2418834 and 2418837 give the crossing observation, single-step estimate, dyadic count argument and subexponential growth. Later notes 2523424, 2523440 and 2523447 give quantitative thresholds and certificates. The proofs in this note use the crossing observation and single-step estimate with attribution. The earlier estimates are separate results.

HyperRamzey discussed the equivalence of the open condition in note 1157992. In the [root discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a364201), wzwzwz9394 pointed out the timing issue in note 2388008. A bound on jumps need not supply a particular word when the increasing sum reaches it. Section 6 investigates this distinction for a specified set of weaker assumptions.

## This edition

Written proofs, mathematical review, editing and finite checks were conducted with OpenAI Codex using GPT-6.3 Astra. Two assistants contributed the initial suffix and displacement arguments. The solver extended them and developed the remaining arguments. The repository owner authorized publication and did not participate in the mathematical work. These roles describe internal model-based work only.

The cited OEIS material, earlier proofs and online contributions retain their original terms and attribution. No OEIS table, third-party source file, external binary or copied upstream proof is bundled here. The computations regenerate a finite prefix from the mathematical definition.
