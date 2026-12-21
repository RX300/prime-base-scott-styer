# Sources and attribution

## The question

* R. Scott and R. Styer, [Number of solutions to $a^x+b^y=c^z$](https://doi.org/10.5486/PMD.2016.7282), *Publicationes Mathematicae Debrecen* 88 (2016), 131–138. See also [Styer's description of the prime-base conjecture](https://homepage.villanova.edu/robert.styer/ReeseScott/indexReese.htm).
* M. Le and R. Styer, [On a conjecture concerning the number of solutions to $a^x+b^y=c^z$](https://doi.org/10.1017/S0004972722001186), *Bulletin of the Australian Mathematical Society* 108 (2023), 40–49. The published [page 42](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/620AF60D6BD0EB0DDFEF42AE83E4DB72/S0004972722001186a.pdf/on-a-conjecture-concerning-the-number-of-solutions-to-dollaraxbyczdollar.pdf#page=3) gives the exact conjecture and all three results used for the reduction. The preprint and journal author lists differ. We use the journal version.
* M. Le, R. Scott and R. Styer, [On a conjecture concerning the number of solutions to $a^x+b^y=c^z$, II](https://hrcak.srce.hr/file/470067), *Glasnik Matematički* 59 (2024), 299–312. See Conjecture 1.1, Proposition 4.1 on the small exponent, and §6 on the outstanding case with $y_2=1$. The exclusion in the new manuscript's Lemma 2 overlaps Proposition 4.1. We supply a proof using Jacobi symbols.

## The arithmetic inputs

OpenAI Math Release, December 2026, pinned to [25d68c071b4859f800ddbe07a3d51f37830104d2](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).

* [Arithmetic tensor geometry](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026) gives the foundational setting.
* [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026) and [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026) give the background to the spectral comparison.
* [Beal's conjecture and primes of order three](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026) states the common-prime theorem as Theorem 1.1.
* For the exact normalization of the comparison, see the [formal cyclic library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic). We use the proved spectral inequality, the local bridge and the global comparison, then adapt the degree-six argument. This avoids equating two different numerical normalizations.

## Code provenance

[Dihedral.lean](ScottStyer/Dihedral.lean) contains modified material from [DegreeSixBound.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean). The original source and the adapted code are covered by the [Apache License 2.0](notices/OpenAI-Apache-2.0.txt). The modification replaces a fullness hypothesis by an explicit loss at primes of an odd difference and includes the new term in the global sum.

The other 924 upstream Lean modules are fetched from the pinned revision for local verification. The project also uses [Lean](https://github.com/leanprover/lean4) and the work of the [mathlib community](https://doi.org/10.1145/3372885.3373824). The upstream manuscripts are preprints. None of the cited authors or institutions is represented as endorsing this note.

## Scope of the literature check

The publication search considered the journal papers, Styer's research page, arXiv, and web-indexed preprints as of 21 December 2026. No earlier complete solution of this exact prime-base statement was identified in that search. Corrections and prior references are welcome. The result does not claim to settle the broader Scott–Styer conjecture or to prove the upstream Beal theorem anew.
