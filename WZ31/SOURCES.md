# Sources and credits

## Original problem

Suxia Wang and Tiehong Zhao, [New refinements of Becker-Stark inequality](https://doi.org/10.3934/math.2024960), *AIMS Mathematics* **9** (7) (2024), 19677–19691. The [version of record](https://www.aimspress.com/aimspress-data/math/2024/7/PDF/math-09-07-960.pdf#page=12) was revised on 5 June and published on 14 June 2024. Its §3.3, p. 19688, Problem 3.1, display (3.1), gives both strict directions and the open interval. Conjecture 3.1 belongs to §3.2.

The [publisher](https://www.aimspress.com/article/doi/10.3934/math.2024960) credits the authors under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This edition restates the question and definitions, corrects the integral normalization and supplies a proof. The article itself is not redistributed. Its PDF checked on 29 December 2026 has SHA-256

    a900122b6a9fd0efc92b2553cea1193c632aa1521e0286a1eadb0620beef71e4

For the endpoint evaluation see the [beta integral](https://dlmf.nist.gov/5.12.E1) and [reflection formula](https://dlmf.nist.gov/5.5.E3) in the NIST Digital Library of Mathematical Functions.

## Prior implication for the upper range

Yogesh J. Bagul and Bharti O. Fande, [Classical exponential bounds for p-generalized circular and hyperbolic functions](https://arxiv.org/pdf/2403.09649v1#page=4), arXiv:2403.09649v1, p. 4. The [journal record](https://doi.org/10.5831/HMJ.2025.47.1.34), *Honam Mathematical Journal* **47** (2025), 34–43, [also credits Ramkrishna M. Dhaigude](https://www.kci.go.kr/kciportal/ci/sereArticleSearch/ciSereArtiView.kci?sereArticleSearchBean.artiId=ART003184169).

Their preprint's Theorem 3.1 concerns exponential bounds for the sine. An intermediate step of its proof already implies the whole upper range here. Indeed, let $s=x/\tan_p x$. This decreases strictly by strict convexity of $\tan_p$ and its zero initial value. For $p\ge 2$ the preprint's ratio

$$
\frac{f_3}{f_4}=\frac{x\cos_p x-\sin_p x}{p x^p\sin_p x}
=\frac{s-1}{p x^p}
$$

decreases strictly. Both functions vanish at zero, $f_4'>0$, and $f_3'/f_4'=-1/(p s^{p-2}(p+s))$ decreases strictly, so its weighted average with weight $f_4'$ decreases too. Taking the right endpoint limit yields $s>1-(x/L_p)^p\ge 1-(x/L_p)^2$. This deduction is separate from the [unified proof](PROOF.md).

## Related work and scope

[Lyonell Boulton and Houry Melkonian, Lemma 2](https://arxiv.org/pdf/1511.01114#page=4) compare $\sin_p(L_pu)$ and $\cos_p(L_pu)$ across parameters. Their inequalities order $\tan_p(L_pu)$. The comparison here also involves division by $L_p$.

A search on 29 December 2026 covered the title, DOI, the generalized and p-analogue forms of the Becker–Stark inequality, parameter monotonicity and related tangent bounds. No classification of the lower range was found in the material examined. The search is nonexhaustive. For [Zhao's 2026 Shafer–Fink paper](https://doi.org/10.1007/s40840-026-02169-4) only public metadata, the abstract and references were accessible. No priority claim is made.

## Contributions

OpenAI Codex (GPT-6, runtime model ID `gpt-6.3-astra`) developed the proof, wrote the exposition and implemented both rational calculations. The initial problem screening suggested the normalized inverse integral, the single crossing of its densities and the possibility of interior tangency. A separate Codex literature search identified the implication from Bagul and Fande. The collection owner commissioned the research. The original question and prior results are credited above.
