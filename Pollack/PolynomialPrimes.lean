module

public import Pollack.AlgebraSieve
public import Pollack.BoxCRT
public import Pollack.BoxTail
public import Pollack.LocalDensity
import Mathlib.Tactic

public section

namespace Pollack

open Polynomial Finset

private noncomputable def survivingBox (f : ℤ[X]) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Finset (Fin f.natDegree → Fin (boxSide S)) := by
  classical
  exact univ.filter fun c => ∀ p : S, (fun i => ((c i).val : ZMod p.val)) ∈
    @localGood f p ⟨hS p p.property⟩

private theorem survivingBox_card (f : ℤ[X]) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((survivingBox f S hS).card : ℝ) =
      (boxSide S : ℝ)^f.natDegree * ∏ p ∈ S, localDensity f p := by
  classical
  let G (p : S) := @localGood f p ⟨hS p p.property⟩
  have hc : (survivingBox f S hS).card = ∏ p : S, (G p).card := by
    have e := Equiv.subtypeEquivRight (fun c : Fin f.natDegree → Fin (boxSide S) =>
      show c ∈ survivingBox f S hS ↔ ∀ p : S, (fun i => ((c i).val : ZMod p.val)) ∈ G p by
        simp [survivingBox, G])
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      (Nat.card_congr e).trans (box_crt_card hS G)
  rw [hc, Nat.cast_prod, ← prod_coe_sort S (localDensity f), boxSide, Nat.cast_prod,
    ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  let : Fact p.val.Prime := ⟨hS p p.property⟩
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hS p p.property).ne_zero
  simp only [localDensity, dite_eq_left (hS p p.property), G]
  field_simp [hp]

private theorem boxPolynomial_map_of_dvd {f : ℤ[X]} (hf : f.Monic) {p H : ℕ}
    (hpH : p ∣ H) (c : Fin f.natDegree → Fin H) :
    (boxPolynomial hf c).map (Int.castRingHom (ZMod p)) =
      coeffPoly (fun i => ((c i).val : ZMod p)) := by
  have hzero : (H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpH
  have hK : (Int.castRingHom (ZMod p))
      ((2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H : ℕ) : ℤ) = 0 := by
    rw [map_natCast, Nat.cast_mul, hzero, mul_zero]
  rw [boxPolynomial, Polynomial.map_add, Polynomial.map_C, hK, map_zero, zero_add,
    Polynomial.map_sum, coeffPoly]
  apply sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial, Polynomial.map_monomial, map_natCast]

/-- Proposition 7. The primes at which any nonconstant monic integral
polynomial has a root have unbounded finite sums of reciprocals. -/
theorem polynomial_root_divergence (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    LargeReciprocalSums (RootPrime f) := by
  classical
  by_contra h
  apply (sieve_weights_diverge (localDensity f) (factorWeight f)
    (fun n => ⟨(localDensity_bounds hf hdeg n).1, (localDensity_bounds hf hdeg n).2.1⟩)
    (fun n => (localDensity_bounds hf hdeg n).2.2)
    (((8 * mulConstant (AdjoinRoot.powerBasisAux' hf) : ℕ) : ℝ)^f.natDegree) ?_ ?_)
    (summable_factorWeight hf h)
  · let : Nonempty (Fin f.natDegree) := ⟨⟨0, hdeg⟩⟩
    have hc := mulConstant_pos (AdjoinRoot.powerBasisAux' hf)
    positivity
  · intro S htwo
    let P := S.filter Nat.Prime
    have hP (p) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
    have hp2 : 2 ∈ P := mem_filter.mpr ⟨htwo, Nat.prime_two⟩
    have hH := boxSide_pos hP
    have hH2 : 2 ≤ boxSide P := Nat.le_of_dvd hH (dvd_boxSide hp2)
    let G := survivingBox f P hP
    obtain ⟨T, hT, hbound⟩ := box_tail_bound hf hdeg hH S G (by
      intro c hc
      obtain ⟨p, hp, g, hg, hd⟩ := box_meets_factor hf hdeg hH2 c
      let _ := hp
      refine ⟨p, ?_, hp, g, hg, hd⟩
      intro hs
      have hpP : p ∈ P := mem_filter.mpr ⟨hs, hp.out⟩
      have hv := (mem_filter.mp hc).2 (⟨p, hpP⟩ : P)
      have hn := (mem_filter.mp hv).2 g hg
      exact hn ((boxPolynomial_map_of_dvd hf (dvd_boxSide hpP) c) ▸ hd))
    refine ⟨T, hT, ?_⟩
    have hprod : ∏ p ∈ P, localDensity f p = ∏ p ∈ S, localDensity f p := by
      apply prod_subset (filter_subset _ _)
      intro p hp hn
      have hnp : ¬ p.Prime := fun hh => hn (mem_filter.mpr ⟨hp, hh⟩)
      simp [localDensity, hnp]
    change ((survivingBox f P hP).card : ℝ) ≤ _ at hbound
    rw [survivingBox_card, hprod] at hbound
    have heq : 4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * boxSide P) =
        boxSide P * (8 * mulConstant (AdjoinRoot.powerBasisAux' hf)) := by ring
    rw [heq, mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_assoc] at hbound
    exact (le_of_mul_le_mul_left hbound (pow_pos (by exact_mod_cast hH) _))

end Pollack



