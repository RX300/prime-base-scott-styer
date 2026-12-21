# Reproducing the proof

## Check the statements first

The main question is [Conjecture 1.7 on p. 42 of Le and Styer (2023)](https://doi.org/10.1017/S0004972722001186). Compare the printed paper with [Statement.lean](ScottStyer/Statement.lean) and [Reduction.lean](ScottStyer/Reduction.lean). In particular, `Bases` requires three distinct primes, `Multiple` requires different positive exponent triples, and `Six` names exactly six base triples. The conclusion includes an equivalence for the **entire** solution set at each listed triple.

| Source | Content used |
| --- | --- |
| Le–Styer Theorem 1.4 | Outside the six triples, the first solution has even left exponents and right exponent one. The second exponent on the second base is odd. |
| Le–Styer Theorem 1.5 | The first base is two. The other two bases obey the two residues modulo 12 and the implication modulo 24 in `Candidate`. |
| Le–Styer Corollary 1.6 | The second right exponent exceeds one. |
| `ScottStyer.noCandidate` | The simultaneous system above has no solution for prime bases. |
| `ScottStyer.exceptionalSolutions` | Each of the six rows is exact, including both existence and exhaustiveness. |
| `ScottStyer.primeBase` | The published structural implication implies the claimed classification. |

There is no Lean declaration asserting the 2023 results as axioms. They are represented by the explicit proposition `LeStyer2023`. The paper cites them as prior theorems. Their proofs have not been formalized here. Theorem 1.8 of that paper is unnecessary.

## Quick arithmetic check

Use Python 3.10 or later. No packages are needed for this check.

```sh
python verification/independent.py
```

Compare the output with [independent.txt](verification/independent.txt). The script checks the spectral rates by raising positive quantities to the eighth power, bounds the logarithms by a series, and recomputes all 8,646 power brackets by binary subdivision. It verifies the two cube-gap polynomials by exact finite differences on a grid large enough for their unexpanded degrees. It checks all 24 modular periods, disjointness of the corresponding tails, and the six solution sets in a larger box than needed. The script alone does not prove the infinite statement.

## Lean build

Use Git, Python and [elan](https://github.com/leanprover/elan) with Lean 4.34.1. Run from the repository root. The first run downloads source dependencies and the mathlib cache. The project is large. On a laptop, using a few Lean threads is helpful.

```sh
python tools/fetch_oai.py --cache
lake build ScottStyer
lake env lean verification/Audit.lean
lake env leanchecker -v ScottStyer
```

On Windows, a short checkout path helps. For a limited-memory build, set `LEAN_NUM_THREADS=2` in the shell. A failed cache download can be retried. The cache is optional for correctness. Running `python tools/fetch_oai.py` alone fetches and verifies upstream sources.

The fetcher downloads exactly the Lean source paths in [oai-modules.txt](tools/oai-modules.txt) from the [pinned OpenAI revision](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2). It checks the path set and a digest over the file names and LF-normalized contents. These files remain under `.deps/oai`. The pinned mathlib commit is `d13f23b723b8a846827a245b89c10fc7d3f11612`. The source for the new bound imports existing local and archimedean lemmas from the pinned revision using `import all`.

The [captured output](verification/statements-and-axioms.txt) records the run on Lean 4.34.1. The [audit](verification/Audit.lean) displays both the definitions and the axioms. Looking at axioms alone would miss the explicit premise in `primeBase`. The expected axioms are drawn from `propext`, `Classical.choice` and `Quot.sound`. The command `leanchecker -v ScottStyer` replays the project's declarations against their imports using Lean's kernel. It does not provide a second implementation of the kernel.

## Reading order

1. [Statement](ScottStyer/Statement.lean) and [Reduction](ScottStyer/Reduction.lean) specify the question and assemble the cases.
2. [Four](ScottStyer/Four.lean) treats the small exponent by Euler's criterion and Jacobi reciprocity.
3. [Cube](ScottStyer/Cube.lean) proves the general gap containing no perfect square.
4. [Dihedral](ScottStyer/Dihedral.lean) changes the local rule at odd primes dividing the difference. [PowerGap](ScottStyer/PowerGap.lean) uses it with [FiniteGap](ScottStyer/FiniteGap.lean).
5. [Exceptions](ScottStyer/Exceptions.lean) checks the exact exceptional lists.
6. [ScottStyer.lean](ScottStyer.lean) supplies the upstream spectral theorem and Beal proof, then states the conclusions.

## Rebuild the PDF

With pdfLaTeX, the New PX fonts, Source Sans, Python, ReportLab and pypdf available, run

```sh
python paper/build.py
```

The [source](paper/main.tex) contains its bibliography. The build typesets the mathematics twice to resolve references and adds headers and page numbers with ReportLab. The [PDF](output/pdf/prime-base-scott-styer.pdf) has clickable source links.
