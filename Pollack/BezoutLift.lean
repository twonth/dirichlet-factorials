module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.Coprime.Basic

public section
open Polynomial
namespace Pollack

/-- Lift both Bézout coefficients to integral polynomials. Every coefficient of
the error vanishes modulo p, so the entire error is a multiple of p. -/
theorem lift_coprime_polynomials {p : ℕ} {f a : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p)))) :
    ∃ s t w : ℤ[X], 1 = a*s + f*t + (p : ℤ[X])*w := by
  let red := Int.castRingHom (ZMod p)
  obtain ⟨t₀, s₀, hst⟩ := h
  obtain ⟨s, hs⟩ := Polynomial.map_surjective red ZMod.intCast_surjective s₀
  obtain ⟨t, ht⟩ := Polynomial.map_surjective red ZMod.intCast_surjective t₀
  let D := 1 - (a*s + f*t)
  have hD : D.map red = 0 := by
    change t₀ * f.map red + s₀ * a.map red = 1 at hst
    simp only [D, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul, hs, ht]
    rw [add_comm, mul_comm (f.map red), mul_comm (a.map red), hst, sub_self]
  have hdiv : C (p : ℤ) ∣ D := (C_dvd_iff_dvd_coeff _ _).mpr fun i => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [coeff_map, red] using congrArg (fun P : (ZMod p)[X] => P.coeff i) hD
  obtain ⟨w,hw⟩ := hdiv
  refine ⟨s,t,w,?_⟩
  rw [C_eq_natCast] at hw
  exact (sub_eq_iff_eq_add.mp hw).trans (add_comm ..)

/-- Evaluation at θ sends f to zero and sends a to α. The remaining identity
is the one used in R/(α) in the meeting-prime lemma. -/
theorem bezout_at_adjoined_root {p : ℕ} {f a : ℤ[X]}
    (h : IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p)))) :
    ∃ s w : ℤ[X], 1 = AdjoinRoot.mk f a * aeval (AdjoinRoot.root f) s +
      (p : AdjoinRoot f) * aeval (AdjoinRoot.root f) w := by
  obtain ⟨s,t,w,he⟩ := lift_coprime_polynomials h
  refine ⟨s,w,?_⟩
  simpa only [map_one, map_add, map_mul, map_natCast, AdjoinRoot.mk_self, zero_mul,
    add_zero, AdjoinRoot.aeval_eq] using congrArg (AdjoinRoot.mk f) he

end Pollack
