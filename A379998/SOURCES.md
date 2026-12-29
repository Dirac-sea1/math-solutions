# Sources and credits

## Problem and attribution

- Pontus von Brömssen, [OEIS A379998](https://oeis.org/A379998),
  revision 9, 9 January 2025. The empirical recurrence in the Formula
  section is the target. [Pinned entry](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/seq/A379/A379998.seq)
  · [Table for rows 1–9](https://oeis.org/A379998/b379998.txt).
- Jeffrey Shallit, [OEIS A379914](https://oeis.org/A379914), revision 28,
  9 January 2025. Its definition fixes the row boundary and allows
  unequal nonempty block lengths anywhere in the word.
  [Pinned entry](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/seq/A379/A379914.seq).

The [OEIS export](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/time.txt)
is dated 29 December 2026, 08:00:21 UTC. Both entries matched the default
export when checked that day. The [proof](README.md) restates the
length-four problem in indexed notation, writes $a_n$ for the count,
and explains how the initial zeros extend the triangle. The recurrence
and initial data are credited to their OEIS sources above.
[OEIS material](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/README.md#license)
© The OEIS Foundation Inc. The adapted statement and OEIS material here
are under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

## Related work

Tom Brown, [*Approximations of additive squares in infinite words*](https://math.colgate.edu/~integers/m22/m22.pdf),
*Integers* **12** (2012), A22, Theorem 2, uses collinear prefix-sum
points for equal means. Brown also credits Shallit for an independent
proof of that theorem. Tom C. Brown and Allen R. Freedman,
[*On the averages of factors of an infinite word on a finite set of integers*](https://math.colgate.edu/~integers/u53/u53.pdf),
*Integers* **20** (2020), A53, Theorem 7, give another proof of the
infinite-word result.

Those results imply a finite maximum length on each fixed finite alphabet.
Indeed, arbitrarily long valid words would let one successively choose
letters preserving arbitrarily long extensions, giving a valid infinite
word. The enumeration here uses only the geometry of five points.

Searches on 29 December 2026 by both OEIS identifiers, the initial
length-four counts, adjacent equal-average factors and collinear prefix
sums located no prior proof of this recurrence in the sources checked.
This is a limited search and establishes no priority.

## Contribution

OpenAI Codex (model `gpt-6.3-astra`) developed the enumeration,
recurrence proof, minimality argument and Python checks. The collection
owner commissioned the work. This edition makes no claim of external
review, submission or acceptance.
