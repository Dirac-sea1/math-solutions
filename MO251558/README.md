# Exact jump costs with marked triples

[Proof](THEOREM.md) · [Examples and checks](VERIFICATION.md) · [Sources](SOURCES.md)

**Partial result for [mo-251558.R3.H2.R1.H2](https://lefttosolve.com/p/mo-251558.R3.H2.R1.H2).** The registered child asks whether every specified path cover admits a traversal with more jumps than omitted positions. Each jump needs its own label. The cover satisfies an independent-set escape condition and contains three or four marked triples with deficit four.

For every $k\ge3$, each possible type of marking and every order of its points, there are covers with a spanning win using $k$ jumps, no cheaper win, and no win using a marked label. All rows can be triples. The construction uses at most $378\cdot25^k+8$ positions, or can be made arbitrarily large.

The proof also embeds any cover satisfying the unmarked hypotheses into the marked problem, preserving the minimum winning cost and preserving failure if there is no win. A strategy that depends on a fixed jump budget or requires a jump on a marked label cannot work in general.

**Open.** The examples all have wins. Neither the existence of a win in every admissible cover nor a refutation of that assertion is established. There is no claim on any other registered target.
