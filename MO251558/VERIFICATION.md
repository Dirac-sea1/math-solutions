# Verification

The proof in [THEOREM.md](THEOREM.md) is combinatorial. It does not rely on a computer enumeration or a formal Lean proof. The source predicate at lines 368–387 of [the pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/dd62071435173775f473adce51affccb5e998097/reductions/mo-251558.R3.H2.R1.lean#L368-L387) was compared with the registered child statement on 29 December 2026. Section 1 explains the two witness translations. A non-author review checked the hypotheses, the two directions of the insertion argument, escape, the short-cycle switch, the slot bounds and the cost proof.

## Replaying the finite illustrations

From this directory with standard Python 3.13, run

~~~sh
python -I -B -X utf8 check.py
~~~

The file [examples.json](examples.json) gives three permutations per example. These small certificates were found by permutation swaps and are below the sufficient size bound used in the general existence argument. The checker verifies the properties needed after completion. It uses Python integers and sets with no bounded-width arithmetic.

| Cost | Letters | Positions in one copy | Prescribed cuts by left position |
|---|---:|---:|---|
| 3 | 36 | 1,512 | 6, 42, 351 |
| 4 | 700 | 29,400 | 8, 16, 708, 716 |

Positions and slots are numbered from zero. The private position $i$ supplies label $n+i$, where $n$ is the length of the copy. The script checks the two prefix permutations' parity condition. It also starts at every common position and propagates the forced choices of Section 3 until two adjacent positions are forced. For the short-cycle test it checks a simple graph on letters. Any cycle of length at most $2k-3$ other than the prescribed cycle has an edge outside it. Deleting that edge would leave a path of length at most $2k-4$ between its ends, which the two radius-$(k-2)$ searches exclude.

Finally the script builds the rows and traversal on the actual positions of each copy, checks label use and strict gain, and checks the three marking templates and the numerical inequality (2). The proof in Section 2 handles all traversals of the resulting larger lists. The script does not enumerate those traversals or test all instances of the registered child.
