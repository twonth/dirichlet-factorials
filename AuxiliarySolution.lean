module

public import Pollack.Algebra
public import Pollack.Chebyshev
public import Pollack.ChebyshevFactorial
public import Pollack.ComparisonMain

public import Pollack.BezoutLift
public import Pollack.IntegralOrder
public import Pollack.MeetingNorm
public import Pollack.ResidueFactor

public section

namespace Pollack

theorem chebyshev_bounds :
    (∀ x : ℝ, 0 < x → Chebyshev.psi x ≤ 3 * x) ∧
    (∀ x : ℝ, 8 ≤ x → x / 4 ≤ Chebyshev.psi x) := by
  exact ⟨fun _ hx => psi_upper hx.le, fun _ hx => psi_lower hx⟩

theorem ordinary_prime_count {x : ℝ} (hx : 8 ≤ x) :
    x / (4 * Real.log x) ≤ Nat.primeCounting ⌊x⌋₊ ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 7 * x / Real.log x := by
  exact primeCounting_bounds hx

theorem factorial_identity (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ Finset.Ioc 0 N, Chebyshev.psi (N / j : ℕ) := by
  exact log_factorial_eq_sum_psi N

theorem progression_comparison {q : ℕ} [NeZero q] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1)
    (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) {x : ℝ} (hx : 0 ≤ x) :
    |siftedPsi P a ⌊x⌋₊ - siftedPsi P b ⌊x⌋₊| ≤ x := by
  exact (siftedPsi_compare P a b _ hP ha hb).trans (Nat.floor_le hx)

theorem order_of_cyclotomic_root {K : Type*} [Field K] {q : ℕ} [NeZero (q : K)]
    {a : K} (ha : (Polynomial.cyclotomic q K).IsRoot a) : orderOf a = q := by
  exact cyclotomic_root_order ha

open Polynomial

theorem integral_bezout_identity {p : ℕ} {f a : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p)))) :
    ∃ s t w : ℤ[X], 1 = a * s + f * t + (p : ℤ[X]) * w := by
  exact lift_coprime_polynomials h

theorem order_in_rational_quotient {f : ℤ[X]} (hf : f.Monic) :
    let ι := Int.castRingHom ℚ
    let inclusion := AdjoinRoot.map ι f (f.map ι) (dvd_refl _)
    Module.Finite ℤ (AdjoinRoot f) ∧ Module.Free ℤ (AdjoinRoot f) ∧
      Function.Injective inclusion ∧ Submodule.span ℚ (Set.range inclusion) = ⊤ := by
  exact integral_quotient_is_order hf

theorem meeting_norm_criterion {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    (∃ g : (ZMod p)[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom _) ∧
      AdjoinRoot.mk g (a.map (Int.castRingHom _)) = 0) ↔
    ∃ k : ℤ, Algebra.norm ℚ
      (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (a.map (Int.castRingHom ℚ))) =
        (p : ℚ) * (k : ℚ) := by
  exact (meeting_iff_residue_zero hf).symm.trans (meeting_iff_field_norm_multiple hf)

end Pollack
