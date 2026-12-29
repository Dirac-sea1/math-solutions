# Sources and credits

## Statements and conventions

Pavol Hell, César Hernández-Cruz and Seyyed Aliasghar Hosseini, [Trees with minimum weighted Szeged index](https://doi.org/10.26493/2590-9770.1702.63d), *The Art of Discrete and Applied Mathematics* 7 (2024), #P2.09, published online 5 October 2024. The [journal PDF](https://adam-journal.eu/index.php/ADAM/article/download/1702/1546) carries a [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) notice. SHA-256 of the copy consulted on 29 December 2026 was `f130f19b087f6196f0208482eaa6aeccb3270535b6b4165c22df93f8634e559e`.

- Pages 2–4 define the index, branches and minimization among trees of fixed order. Page 6 defines a center by minimum eccentricity. Conjecture 4.4 on page 11 quantifies over all paths from a center to a leaf. In particular, either center of a bicentral tree may start the path.
- Section 2 treats either component of a cut edge as a branch rooted at its endpoint. Section 5 on page 12 places main branches at a center. Regularity requires equal child orders. Conjecture 5.1 allows only one exceptional main branch among all branches. We check the components on both sides of the relevant edges.
- Proposition 2.5, Theorem 2.6 and Corollary 2.7 supply the partition method. Our proof derives the attachment charge directly from the whole-tree edge formula. This gives the factor $s(n-s)$ used on pages 4–6, avoiding dependence on the abbreviated attachment term printed on page 3. The eight-vertex tree and its minimum are already in Table 2. We use the second center to test 4.4.

The same authors, [Minimum Weighted Szeged Index Trees](https://arxiv.org/abs/2007.10510v1), arXiv:2007.10510v1, 20 July 2020. The [PDF](https://arxiv.org/pdf/2007.10510) consulted on 29 December 2026 had SHA-256 `c9c8e95f822d145388e4905da0bc58c92fca4cdd693d68bd599daf0c61689a2a`. Page 2 distinguishes a maximum-degree vertex and takes the component away from it. Conjecture 6 on page 9 concerns only main ending branches, directly attached to the root. Its definition of regularity requires minimality and equal child orders. Conjecture 7 on page 10 tests the root-to-leaf paths. The two larger trees remove any ambiguity about which maximum-degree vertex to choose.

## Related work

Bok, Furtula, Jedličková and Škrekovski give earlier small examples in [On Extremal Graphs of Weighted Szeged Index](https://arxiv.org/abs/1901.04764). Atanasov, Furtula and Škrekovski study [maximum degree and diameter](https://doi.org/10.3390/sym12050793). Hu and Liu study [blossomed stars and upper bounds for fixed diameter](https://lxbwk.njournal.sdu.edu.cn/EN/10.6040/j.issn.1671-9352.0.2023.067).

A search on 29 December 2026 used both titles, conjecture numbers, and terms for branches, degrees and counterexamples. It included the [journal record](https://adam-journal.eu/index.php/ADAM/article/view/1702), [Crossref](https://api.crossref.org/works/10.26493/2590-9770.1702.63d), the arXiv history and OpenAlex citations to the [paper](https://api.openalex.org/works?filter=cites:W4394847455) and [preprint](https://api.openalex.org/works?filter=cites:W3044582279). No earlier resolution or revision changing these questions was identified. Search coverage is incomplete and no priority claim is made.

## Contribution

OpenAI Codex (`gpt-6.3-astra`) performed the investigation and wrote the proof, diagram and programs. Preliminary computational screening suggested testing larger orders. The exact examples, argument about centers, numerical inequalities and verification programs are presented here with credit to the partition recurrence above. The project owner authorized the work. The figure was drawn afresh with ReportLab and the paper typeset with LaTeX. No source publication, original authors' code or external data file is bundled.
