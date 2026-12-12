module

public import Pollack.PolynomialPrimes
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

public section
open Polynomial
namespace Pollack

/-- Clearing denominators in G(T) = c^(h-1) f(T/c). -/
theorem integralNormalization_comp_leadingCoeff {f : ℤ[X]} (hf : 0 < f.natDegree) :
    f.integralNormalization.comp (C f.leadingCoeff * X) =
      C (f.leadingCoeff ^ (f.natDegree - 1)) * f := by
  simpa only [comp, map_pow, eval₂_C_X] using
    (integralNormalization_eval₂_leadingCoeff_mul hf (C : ℤ →+* ℤ[X]) X)

/-- Multiplication by the leading coefficient transports roots in both directions
at every prime that does not divide it. -/
theorem integralNormalization_rootPrime_iff {f : ℤ[X]} (hf : 0 < f.natDegree)
    {p : ℕ} (hp : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    RootPrime f.integralNormalization p ↔ RootPrime f p := by
  unfold RootPrime
  apply and_congr_right
  intro hprime
  let : Fact p.Prime := ⟨hprime⟩
  let c : ZMod p := f.leadingCoeff
  have hc : c ≠ 0 := fun h ↦ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hroot (x : ZMod p) :
      (f.integralNormalization.map (Int.castRingHom _)).IsRoot (c * x) ↔
        (f.map (Int.castRingHom _)).IsRoot x := by
    simp only [IsRoot, eval_map]
    rw [show c = (Int.castRingHom (ZMod p)) f.leadingCoeff from rfl,
      integralNormalization_eval₂_leadingCoeff_mul hf, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ hc)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨c⁻¹ * x, (hroot _).mp (by rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul])⟩
  · rintro ⟨x,hx⟩
    exact ⟨c * x, (hroot x).mpr hx⟩

/-- The reciprocal sum over primes admitting a root diverges for every
nonconstant integral polynomial, regardless of its leading coefficient. -/
theorem nonmonic_root_divergence (f : ℤ[X]) (hf : 0 < f.natDegree) :
    LargeReciprocalSums (RootPrime f) := by
  have hne := ne_zero_of_natDegree_gt hf
  have hc : f.leadingCoeff.natAbs ≠ 0 := by
    simpa only [Int.natAbs_ne_zero, leadingCoeff_ne_zero] using hne
  apply largeReciprocalSums_remove (RootPrime f.integralNormalization) _ f.leadingCoeff.natAbs.divisors
  · intro p hroot hp
    exact (integralNormalization_rootPrime_iff hf (fun hd ↦
      hp (Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd,hc⟩))).mp hroot
  · apply polynomial_root_divergence _ (monic_integralNormalization hne)
    rwa [natDegree_integralNormalization]

end Pollack
