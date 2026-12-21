# The Scott–Styer conjecture for three distinct prime bases

[Research paper (PDF)](output/pdf/prime-base-scott-styer.pdf) · [中文说明](README.zh-CN.md) · [Lean entry point](ScottStyer.lean) · [Verification](VERIFY.md)

**AI-generated research preprint, 21 December 2026.** This repository presents a proposed proof. It has not received independent peer review.

## Result

For pairwise distinct primes $a,b,c$ with $a<b$, the positive-integer equation

$$
a^x+b^y=c^z
$$

has at most one solution except for exactly the following six base triples. Each row lists the entire solution set.

| $(a,b,c)$ | $(x,y,z)$ |
| --- | --- |
| $(2,3,5)$ | $(1,1,1), (4,2,2)$ |
| $(2,3,11)$ | $(1,2,1), (3,1,1)$ |
| $(2,5,3)$ | $(1,2,3), (2,1,2)$ |
| $(2,7,3)$ | $(1,1,2), (5,2,4)$ |
| $(3,5,2)$ | $(1,1,3), (1,3,7), (3,1,5)$ |
| $(3,13,2)$ | $(1,1,4), (5,1,8)$ |

The six rows were known. The question was whether any further triple can have multiple solutions. This is [Le and Styer, Conjecture 1.7, p. 42 (2023)](https://doi.org/10.1017/S0004972722001186) and [Le, Scott and Styer, Conjecture 1.1 (2024)](https://hrcak.srce.hr/file/470067). The [general coprime-base problem](https://doi.org/10.5486/PMD.2016.7282) remains outside the result.

## Proof

The published structural reduction gives two equations for any additional triple.

$$
q=2^{2R}+p^{2d}, \qquad q^z=2^x+p^t.
$$

Here $x$ is even, $z>1$ is odd and $t$ is odd. The proof handles $x=2$ by quadratic reciprocity. For $x\ge4$, the [OpenAI Beal theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Main.lean) forces $t=1$.

* For $z=3$, the [cube gap](ScottStyer/Cube.lean) excludes every square between $(u^2+h)^3-u$ and $(u^2+h)^3$ when $u>1$, $h\ge4$ is even and $u\equiv1\pmod h$.
* For $z\ge5$, the [degree-six spectral comparison](ScottStyer/Dihedral.lean) pays at most $\frac23\log C$ for an arbitrary odd difference $C$. This arithmetic tensor geometry estimate and [8,646 exact integer brackets](ScottStyer/FiniteGap.lean) rule out $q^z=2^x+p$ whenever $p$ is positive and odd, $p^2<q$, $q\ge5$ and $x$ is even.
* The [exceptional cases](ScottStyer/Exceptions.lean) are verified separately by 24 periodic exclusions and a finite check. The argument does not need the large-prime cutoff in Le and Styer's Theorem 1.8.

## What the machine checks

Lean proves **noCandidate** and **exceptionalSolutions** without any assumption about the 2023 paper. The latter includes the assertion that there are no other solutions in the six rows. The final [theorem](ScottStyer.lean) has type `LeStyer2023 → PrimeBaseConjecture`. The premise is a transcription of the part of the published Theorems 1.4, 1.5 and Corollary 1.6 used here. That earlier result is cited in the paper and remains an explicit premise in the formalization.

The [audit](verification/Audit.lean) prints the [statements and axiom dependencies](verification/statements-and-axioms.txt). The spectral comparison and Beal theorem are supplied by the pinned, proof-bearing OpenAI Lean library. No priority claim is made against unpublished or unindexed work.

An OpenAI Codex assistant developed the arguments, formalization and manuscript. See [source credits](SOURCES.md) and [reproduction instructions](VERIFY.md).
