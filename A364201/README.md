# Which offsets can the binary tape see?

[Read the 18-page paper](BinarySums.pdf) · [TeX source](paper/BinarySums.tex) · [Reproduce the finite checks](VERIFICATION.md) · [Sources and credits](SOURCES.md)

Scott R. Shannon's [A364201](https://oeis.org/A364201) chooses distinct positive integers. At each step it takes the smallest unused integer whose addition makes the binary expansion of the new sum occur in the concatenated digits, **including the candidate's own digits**. The question is whether every positive integer is eventually selected.

**The permutation question remains open in this work.** This directory contains written partial results and reproducible finite computations. There is no new Lean proof or official verdict for these results.

## Main results

Write $S_n$ for the sum, $T_n$ for the concatenated digits and $D_k=\sum_{i\le k}|a_i-i|$ for displacement. An offset $d$ is useful only when the word representing $S_n+d$ occurs at the required time.

| Section | Result | Scope |
|---|---|---|
| 1 | Every finite binary word occurs in the infinite tape exactly when $a_{n+1}/S_n\to 0$. A missing word forces a uniformly large step on every interval, relative to its sum. | Actual sequence. Neither branch is selected here. |
| 2–3 | A suffix test classifies appended witnesses. The number of times on $[N,2N)$ with such a witness for some $1\le m\le M$ is $O(M+\sqrt{M D_{2N}})$. | Arbitrary distinct positive terms, dyadic $N$. This is an upper bound. |
| 4 | $D_{2N}\gg N^{3/2}$ and the sum of the excesses $S_k-k(k+1)/2$ through $3N$ is $\gg N^2$. | Actual sequence for all sufficiently large dyadic $N$, with no growth assumption. |
| 5 | For every sufficiently large dyadic $N$, in every interval in $[1,N]$ of width $W\ge C(\sqrt{D_{2N}}+N^{2/3})$, there are at least $cW$ witnessing times for old digits. | Offsets may repeat, and the size threshold can exceed $N$. The distribution conclusion requires $D_{2N}=o(N^2)$. |
| 6 | After any finite prefix of distinct positive integers missing $m$, a relaxed continuation can omit exactly $m$ while meeting the stated displacement, variation and small-candidate bounds. | The selected terms themselves eventually fail their tests. This construction does not disprove the conjecture. |

## Reproducibility

The [Python script](verify.py) builds the sequence from scratch by two algorithms. Both produce the first 10,000 terms of Shannon's table and agree on every accepted term requiring new digits. The [output](results.json) also distinguishes the number of witnessing times from the number of distinct offsets. For example, the single construction in Section 5 gives 3,129 qualifying times and 2,202 distinct offsets at $N=4096$.

The [manifest](MANIFEST.json) records the SHA-256 digest and byte length of each other file in this directory. The script does not require a saved copy of the terms or a network connection.

Prepared with OpenAI Codex using GPT-6.3 Astra. The repository owner authorized publication and did not supply mathematical arguments. No global priority or external peer review is claimed.
