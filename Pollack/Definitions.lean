module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Pollack

/-- Number of primes at most the real cutoff in the given residue class. -/
noncomputable def primeCount {q : ℕ} (a : ZMod q) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a).card

/-- The Chebyshev sum restricted to one residue class. -/
noncomputable def psiAP {q : ℕ} (a : ZMod q) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0

/-- Sum of restricted Chebyshev functions over products of primes in P. -/
noncomputable def siftedPsi (P : Finset ℕ) {q : ℕ} (a : ZMod q) (N : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 N).filter (· ∈ Nat.factoredNumbers P), psiAP a (N / s)

end Pollack



