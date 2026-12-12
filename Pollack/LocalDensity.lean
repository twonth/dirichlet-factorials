module

public import Pollack.LocalFactors

@[expose] public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Pollack

private lemma coeffPoly_lt {K : Type*} [Field K] {h : ℕ} (v : Fin h → K) :
    (coeffPoly v).degree < h :=
  mem_degreeLT.mp ((degreeLTEquiv K h).symm v).2

private lemma coeffPoly_injective {K : Type*} [Field K] {h : ℕ} :
    Function.Injective (@coeffPoly K _ h) := by
  intro u v he
  apply (degreeLTEquiv K h).symm.injective
  exact Subtype.ext he

/-- Multiples of a nonzero polynomial in the coefficient box are in bijection
with their quotients of degree less than h-deg g. -/
theorem card_dvd_coeffPoly {p h : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (hg : g ≠ 0) :
    (univ.filter (fun v : Fin h → ZMod p => g ∣ coeffPoly v)).card = p ^ (h-g.natDegree) := by
  classical
  let S := univ.filter (fun v : Fin h → ZMod p => g ∣ coeffPoly v)
  have hS (v : S) : ∃ u, coeffPoly v.1 = g * u := (mem_filter.mp v.2).2
  let Q (v : S) := Classical.choose (hS v)
  have hQ (v : S) : coeffPoly v.1 = g * Q v := Classical.choose_spec (hS v)
  have hlt (v : S) : Q v ∈ degreeLT (ZMod p) (h - g.natDegree) := by
    rw [mem_degreeLT]
    by_cases hz : Q v = 0
    · simp [hz]
    · have hi := coeffPoly_lt v.1
      rw [hQ, degree_mul, degree_eq_natDegree hg, degree_eq_natDegree hz] at hi
      rw [degree_eq_natDegree hz]
      have hi' : g.natDegree + (Q v).natDegree < h := by exact_mod_cast hi
      exact_mod_cast (show (Q v).natDegree < h - g.natDegree by omega)
  let E (v : S) := degreeLTEquiv (ZMod p) (h - g.natDegree) ⟨Q v,hlt v⟩
  have hinj : Function.Injective E := by
    intro u v he
    have hqq := congrArg Subtype.val ((degreeLTEquiv _ _).injective he)
    apply Subtype.ext
    apply coeffPoly_injective
    rw [hQ, hQ, show Q u = Q v from hqq]
  have hsurj : Function.Surjective E := by
    intro t
    let T := coeffPoly t
    have hprod : g*T ∈ degreeLT (ZMod p) h := by
      rw [mem_degreeLT]
      by_cases ht : T = 0
      · simp [ht]
      · have hdeg := coeffPoly_lt t
        change T.degree < _ at hdeg
        rw [degree_eq_natDegree ht] at hdeg
        have ht' : T.natDegree < h-g.natDegree := by exact_mod_cast hdeg
        rw [degree_mul, degree_eq_natDegree hg, degree_eq_natDegree ht]
        exact_mod_cast (show g.natDegree + T.natDegree < h by omega)
    let v := degreeLTEquiv (ZMod p) h ⟨g*T,hprod⟩
    have hv : coeffPoly v = g*T := congrArg Subtype.val
      ((degreeLTEquiv (ZMod p) h).symm_apply_apply ⟨g*T,hprod⟩)
    let v' : S := ⟨v, mem_filter.mpr ⟨mem_univ _,T,hv⟩⟩
    have hQ' : Q v' = T := mul_left_cancel₀ hg ((hQ v').symm.trans hv)
    refine ⟨v', ?_⟩
    apply (degreeLTEquiv _ _).symm.injective
    change (degreeLTEquiv _ _).symm ((degreeLTEquiv _ _) _) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext hQ'
  have hcard := Fintype.card_congr (Equiv.ofBijective E ⟨hinj,hsurj⟩)
  rw [Fintype.card_coe] at hcard
  simpa [S, ZMod.card] using hcard

theorem localDensity_bounds {f : ℤ[X]} (hf : f.Monic) (hf₁ : 0 < f.natDegree) (p : ℕ) :
    0 < localDensity f p ∧ localDensity f p ≤ 1 ∧ 1 - localDensity f p ≤ factorWeight f p := by
  classical
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    let h := f.natDegree
    let S := localFactors f p
    let good := localGood f p
    let bad (g : (ZMod p)[X]) := univ.filter (fun v : Fin h → ZMod p => g ∣ coeffPoly v)
    have hsize : Fintype.card (Fin h → ZMod p) = p ^ h := by simp [ZMod.card]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hden : 0 < (p : ℝ)^h := pow_pos hp' _
    have hone : (1 : (ZMod p)[X]) ∈ degreeLT _ h := by
      rw [mem_degreeLT, degree_one]
      exact_mod_cast hf₁
    let v₁ := degreeLTEquiv (ZMod p) h ⟨1,hone⟩
    have hv₁ : coeffPoly v₁ = 1 := congrArg Subtype.val
      ((degreeLTEquiv (ZMod p) h).symm_apply_apply ⟨1,hone⟩)
    have hpos : 0 < good.card := card_pos.mpr ⟨v₁, by
      simp only [good, localGood, mem_filter, mem_univ, true_and]
      intro g hg
      rw [hv₁]
      exact fun hd => ((mem_localFactors hf).mp hg).1.not_isUnit (isUnit_of_dvd_one hd)⟩
    have hupper : good.card ≤ p ^ h := (card_le_univ _).trans_eq hsize
    have hcover : (univ \ good) ⊆ S.biUnion bad := by
      intro v hv
      obtain ⟨_,hn⟩ := mem_sdiff.mp hv
      simp only [good, localGood, mem_filter, mem_univ, true_and, not_forall, Classical.not_not] at hn
      obtain ⟨g,hg,hd⟩ := hn
      exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
    have hcard : p ^ h ≤ good.card + ∑ g ∈ S, (bad g).card := by
      have H := (card_le_card hcover).trans card_biUnion_le
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hsize] at H
      omega
    have heach (g : (ZMod p)[X]) (hg : g ∈ S) :
        ((bad g).card : ℝ) ≤ (p : ℝ)^h * ((p : ℝ)^g.natDegree)⁻¹ := by
      obtain ⟨hirr,hm,hd⟩ := (mem_localFactors hf).mp hg
      have hgdeg : g.natDegree ≤ h := by
        simpa only [hf.natDegree_map] using natDegree_le_of_dvd hd (hf.map _).ne_zero
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp' _)]
      calc
        _ ≤ (p : ℝ) ^ (h-g.natDegree) * (p : ℝ) ^ g.natDegree := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_dvd_coeffPoly (h := h) g hirr.ne_zero).le) (by positivity)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hgdeg]
    simp only [localDensity, factorWeight, dite_eq_left hp]
    change 0 < (good.card : ℝ) / (p : ℝ)^h ∧ _ ≤ (1 : ℝ) ∧ _ ≤ _
    refine ⟨div_pos (by exact_mod_cast hpos) hden, (div_le_one hden).mpr (by exact_mod_cast hupper), ?_⟩
    have hs := sum_le_sum heach
    rw [← mul_sum] at hs
    have hcard' : (p : ℝ)^h ≤ good.card + ∑ g ∈ S, ((bad g).card : ℝ) := by exact_mod_cast hcard
    change 1 - (good.card : ℝ) / (p : ℝ)^h ≤ ∑ g ∈ S, ((p : ℝ)^g.natDegree)⁻¹
    rw [show 1 - (good.card : ℝ) / (p : ℝ)^h = ((p : ℝ)^h - good.card) / (p : ℝ)^h by
      rw [sub_div, div_self hden.ne'], div_le_iff₀ hden, mul_comm]
    linarith
  · simp [localDensity, factorWeight, hp]

end Pollack




