module

public import Pollack.Definitions
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Algebra.Field.ZMod

public section

namespace Pollack

theorem chebyshev_bounds :
    (∀ x : ℝ, 0 < x → Chebyshev.psi x ≤ 3 * x) ∧
    (∀ x : ℝ, 8 ≤ x → x / 4 ≤ Chebyshev.psi x) := by
  sorry

theorem ordinary_prime_count {x : ℝ} (hx : 8 ≤ x) :
    x / (4 * Real.log x) ≤ Nat.primeCounting ⌊x⌋₊ ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 7 * x / Real.log x := by
  sorry

theorem factorial_identity (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ Finset.Ioc 0 N, Chebyshev.psi (N / j : ℕ) := by
  sorry

theorem progression_comparison {q : ℕ} [NeZero q] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1)
    (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) {x : ℝ} (hx : 0 ≤ x) :
    |siftedPsi P a ⌊x⌋₊ - siftedPsi P b ⌊x⌋₊| ≤ x := by
  sorry

theorem order_of_cyclotomic_root {K : Type*} [Field K] {q : ℕ} [NeZero (q : K)]
    {a : K} (ha : (Polynomial.cyclotomic q K).IsRoot a) : orderOf a = q := by
  sorry

open Polynomial

theorem integral_bezout_identity {p : ℕ} {f a : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p)))) :
    ∃ s t w : ℤ[X], 1 = a * s + f * t + (p : ℤ[X]) * w := by
  sorry

theorem order_in_rational_quotient {f : ℤ[X]} (hf : f.Monic) :
    let ι := Int.castRingHom ℚ
    let inclusion := AdjoinRoot.map ι f (f.map ι) (dvd_refl _)
    Module.Finite ℤ (AdjoinRoot f) ∧ Module.Free ℤ (AdjoinRoot f) ∧
      Function.Injective inclusion ∧ Submodule.span ℚ (Set.range inclusion) = ⊤ := by
  sorry

theorem meeting_norm_criterion {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    (∃ g : (ZMod p)[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom _) ∧
      AdjoinRoot.mk g (a.map (Int.castRingHom _)) = 0) ↔
    ∃ k : ℤ, Algebra.norm ℚ
      (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (a.map (Int.castRingHom ℚ))) =
        (p : ℚ) * (k : ℚ) := by
  sorry

end Pollack
