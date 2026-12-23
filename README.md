# Dirichlet’s theorem via progression factorials

This repository formalizes Paul Pollack’s *Just the fact(orial)s, ma’am: a simple proof of Dirichlet’s theorem on primes in progressions*. For every positive modulus $q$, it proves that there are constants $c_q>0$ and $x_q$ such that every invertible residue class $a$ satisfies

$$
\pi(x;q,a)\;\ge\;c_q\,\frac{x}{\log x}\qquad(x\ge x_q).
$$

Here `primeCount a x` counts primes up to the real number $x$. The constants work simultaneously for every reduced class, including the unique class modulo one. The development also proves that for every nonconstant integer polynomial $f$, the primes at which $f$ has a root have divergent reciprocal sum.

[Read the manuscript](paper/dirichlet.tex) · [Read the challenge](Challenge.lean) · [Read the solution](Solution.lean)

## Following the proof

| Part of the manuscript | Where to read the Lean proof |
| --- | --- |
| Lemma 2 and the explicit bounds for the ordinary prime count | [Alternating expansion of the factorial difference and the two factorial products](Pollack/ChebyshevFactorial.lean), [splitting the prime count at $\sqrt{x}$](Pollack/Chebyshev.lean) |
| Progression factorials and Lemma 3 | [Interlacing of residue classes](Pollack/Comparison.lean), [Möbius sieve](Pollack/ComparisonSieve.lean), [comparison of the sifted sums](Pollack/ComparisonMain.lean) |
| Deduction of the quantitative theorem from Proposition 1 | [Averaging with the paper’s threshold of 10φ(q)](Pollack/Averaging.lean), [truncating the products of selected primes](Pollack/Truncation.lean), [removing prime powers](Pollack/ChebyshevAP.lean), [passing to a real cutoff](Pollack/Counting.lean) |
| Lemma 4 and the deduction of Proposition 1 from Proposition 7 | [Geometric-sum proof of the root order and removal of finitely many primes](Pollack/Algebra.lean) |
| Lemmas 5 and 6 | [Coefficient heights and short representatives](Pollack/AlgebraHeight.lean), [meeting primes and the box bound](Pollack/AlgebraBox.lean) |
| Meeting modulo a prime and the number-field footnote | [Reduction to the residue fields](Pollack/ResidueFactor.lean), [the integral order](Pollack/IntegralOrder.lean), [the norm criterion](Pollack/MeetingNorm.lean) |
| The Bézout step in Lemma 5(b) | [Lifting the polynomial identity to ℤ and evaluating at θ](Pollack/BezoutLift.lean) |
| Proposition 7 | [Local factor weights](Pollack/LocalFactors.lean), [local densities](Pollack/LocalDensity.lean), [Chinese remainder count](Pollack/BoxCRT.lean), [large-prime tail](Pollack/BoxTail.lean), [polynomial-root divergence](Pollack/PolynomialPrimes.lean) |
| Nonmonic footnote | [Reduction to a monic polynomial and transfer of roots](Pollack/Nonmonic.lean). For $h=\deg f$ and $c$ the leading coefficient, the monic polynomial $g$ satisfies $g(cX)=c^{h-1}f(X)$. For each prime $p\nmid c$, multiplication by $c$ carries the roots of $f$ modulo $p$ bijectively onto the roots of $g$. |
| Divergence in all reduced classes | [Abel partial summation of the prime count against the reciprocal weight](Pollack/Reciprocals.lean) |

## Building and checking

**Comparator passed all 17 declarations** in the [sandboxed Linux run](https://github.com/twonth/dirichlet-factorials/actions/runs/49442885971) for [c50fd24](https://github.com/twonth/dirichlet-factorials/commit/c50fd240fc3396e7891a52c45c834843534943fc). Lean's default kernel accepted the five main results and twelve auxiliary results. [Latest workflow runs](https://github.com/twonth/dirichlet-factorials/actions/workflows/lean.yml).

With Elan installed, run these commands at the repository root.

```sh
lake exe cache get
lake build Solution Challenge
```

For the sandboxed comparison, run the following command on Linux with Bubblewrap available and user namespaces enabled.

```sh
lake comparator --config comparator.json
```

The five main statements fit in [Challenge.lean](Challenge.lean). The twelve statements in [AuxiliaryChallenge.lean](AuxiliaryChallenge.lean) include the alternating expansion in Lemma 2, the prime count split at $\sqrt{x}$, the lifted Bézout identity, the norm criterion, and the nonmonic reduction and its divergence conclusion. Both files use deliberate comparator placeholders. The solution supplies proofs in an independent import tree. The [comparator configuration](comparator.json) checks all seventeen declarations. The [GitHub Actions workflow](.github/workflows/lean.yml) runs the sandboxed check on pushes and pull requests.

The local Windows check with Lean 4.35.0-rc3 accepted all seventeen targets from fresh exports. Comparator checked the statements and permitted axioms, and Lean’s default kernel replayed the solution. This run used export mode with sandboxing disabled. The [formalization report](formalization.yaml) records the manuscript and export hashes and maps the paper’s arguments to named Lean declarations.

