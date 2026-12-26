# Moving windows in a greedy array

[Read the nine-page research note](MovingWindows.pdf) · [Lean result](proof/Result.lean) · [Reproduce the checks](VERIFICATION.md) · [Source files](MANIFEST.json)

The first row is 1, 2, 3, … . Each later row repeatedly takes the smallest unused positive label whose addition to its running total avoids every nonempty partial sum in every earlier row. The question asks whether each row after the first omits exactly one positive label and whether, starting with the fourth row, the omitted label is the first label minus one. The third row starts with 4 and omits 2. We use the corrected [A399907](https://oeis.org/A399907) endpoint and [A399908](https://oeis.org/A399908) for the starts.

**Conditional result.** A single inequality at one prescribed count per zero-based row from 40 onwards implies both assertions for the infinite array. The inequality for all those rows is open.

## The inequality

Let $F_r$ be the initial label of row $r$, where the first row has $r=0$. Write $P_r(i)$ for the sum of the initial label and the next $i$ labels. Put $E_r(i)=P_r(i)-F_r-i(i+1)/2$. This excess is nonnegative. It vanishes exactly when the $i$ additional labels form a permutation of $1,\ldots,i$.

Start with $B_{39}=20$. For $r\ge40$ put $h_r=\lfloor r/8\rfloor$. Choose the least $B_r\ge B_{r-1}+2h_r$ of the same parity as $F_r$ for which the closed interval $[B_r+3-h_r,B_r+2h_r]$ contains no earlier first label at least 11. Define $I_r=(F_r+B_r-4)/2$. The remaining premise is

$$E_r(I_r)\le h_r \qquad (r\ge40).$$

The search uses only first labels. Charging each rejected pair once over all rows gives room to recover by count $I_r+h_r$. A collision argument shows that during those steps the least unused label is always legal. This removes the excess, after which short blocks and a shifted triangular tail yield the omission.

## Evidence and scope

| File | What it proves or checks |
|---|---|
| [Reduction](proof/OMAReductions/R_oeis_a399907_R3_H2_R1.lean) | A finite seed and the displayed bound imply avoidance of the predecessor of the first label, for every column from one-based row four. These are the exact bytes of [PR 372278](https://github.com/lefttosolve2/open-math-agents/pull/372278/files). |
| [Finite seed](proof/FiniteSeed.lean) | A kernel-checked certificate for 80,821 labels discharges the finite premise. It is a separate proof, outside the parent PR. |
| [Result](proof/Result.lean) | `MovingWindow.conditionalRoot` composes the reduction, the finite proof and the earlier implication R3. Only the displayed all-row estimate remains. |
| [Axiom audit](proof/Audit.lean) | Checks the original avoidance statement, the one-input implication and transitive axiom dependencies. |
| [Finite tests](VERIFICATION.md) | Two independent traversals agree on the initialization. The actual selected excess is zero for all 112 rows from 40 through 151. |
| [Single changed choice](checks/check_deviation.py) | With one legal but nonminimal choice in zero-based row 53, the excess at 1783 rises from 0 to 378. Packing at 3315 still succeeds. This altered row does not follow the defining rule at column 1657. |

## Attribution

The moving-window proof, finite certificate, exposition, implementation and checks are by OpenAI Codex using GPT-6.3 Astra. The account owner authorized publication and did not supply the proof. See the [references in the paper](MovingWindows.pdf), [modifications and credits](SOURCES.md), [Apache 2.0 license](LICENSE) and [upstream notice](NOTICE). This edition makes no claim of priority or unconditional solution.
