# Dirichlet’s theorem via progression factorials

This repository formalizes Paul Pollack’s *Just the fact(orial)s, ma’am: a simple proof of Dirichlet’s theorem on primes in progressions*. For every positive modulus $q$, it proves that there are constants $c_q>0$ and $x_q$ such that every invertible residue class $a$ satisfies

$$
\pi(x;q,a)\;\ge\;c_q\,\frac{x}{\log x}\qquad(x\ge x_q).
$$

Here `primeCount a x` counts primes up to the real number $x$. The constants work simultaneously for every reduced class, including the unique class modulo one. The development also proves divergence of the reciprocal sum over primes at which a nonconstant monic integer polynomial has a root.

[Read the manuscript](paper/dirichlet.tex) · [Read the challenge](Challenge.lean) · [Read the solution](Solution.lean)

## Following the proof

| Part of the manuscript | Where to read the Lean proof |
| --- | --- |
| Lemma 2 and the explicit bounds for the ordinary prime count | [Factorial identities and dyadic bounds](Pollack/ChebyshevFactorial.lean), [Chebyshev estimates](Pollack/Chebyshev.lean) |
| Progression factorials and Lemma 3 | [Interlacing of residue classes](Pollack/Comparison.lean), [Möbius sieve](Pollack/ComparisonSieve.lean), [comparison of the sifted sums](Pollack/ComparisonMain.lean) |
| Deduction of the quantitative theorem from Proposition 1 | [Averaging with the paper’s threshold of 10φ(q)](Pollack/Averaging.lean), [truncating the products of selected primes](Pollack/Truncation.lean), [removing prime powers](Pollack/ChebyshevAP.lean), [passing to a real cutoff](Pollack/Counting.lean) |
| Lemma 4 and the deduction of Proposition 1 from Proposition 7 | [Geometric-sum proof of the root order and removal of finitely many primes](Pollack/Algebra.lean) |
| Lemmas 5 and 6 | [Coefficient heights and short representatives](Pollack/AlgebraHeight.lean), [meeting primes and the box bound](Pollack/AlgebraBox.lean) |
| Meeting modulo a prime and the number-field footnote | [Reduction to the residue fields](Pollack/ResidueFactor.lean), [the integral order](Pollack/IntegralOrder.lean), [the norm criterion](Pollack/MeetingNorm.lean) |
| The Bézout step in Lemma 5(b) | [Lifting the polynomial identity to ℤ and evaluating at θ](Pollack/BezoutLift.lean) |
| Proposition 7 | [Local factor weights](Pollack/LocalFactors.lean), [local densities](Pollack/LocalDensity.lean), [Chinese remainder count](Pollack/BoxCRT.lean), [large-prime tail](Pollack/BoxTail.lean), [polynomial-root divergence](Pollack/PolynomialPrimes.lean) |
| Divergence in all reduced classes | [Abel partial summation of the prime count against the reciprocal weight](Pollack/Reciprocals.lean) |

## Building and checking

With Elan installed, run these commands at the repository root.

```sh
lake exe cache get
lake build Solution Challenge
```

For the sandboxed comparison, run the following command on Linux with Bubblewrap available and user namespaces enabled.

```sh
lake comparator --config comparator.json
```

The five main statements fit in [Challenge.lean](Challenge.lean). The eight statements in [AuxiliaryChallenge.lean](AuxiliaryChallenge.lean) include the lifted Bézout identity, the order embedding and the norm criterion. Both files use deliberate comparator placeholders. The solution supplies proofs in an independent import tree. The [comparator configuration](comparator.json) checks all thirteen declarations. The [GitHub Actions workflow](.github/workflows/lean.yml) is configured to run the sandboxed check on pushes and pull requests.

For the revised manuscript, a local run on Windows with Lean 4.35.0-rc3 accepted all thirteen targets from fresh exports. Comparator checked the statements and permitted axioms, and Lean’s default kernel replayed the solution. This run used export mode with sandboxing disabled. The [formalization report](formalization.yaml) records the manuscript and export hashes, the correspondence with the paper, and the proof choices.

