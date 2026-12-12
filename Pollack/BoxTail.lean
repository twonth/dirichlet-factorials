module

public import Pollack.AlgebraBox
public import Pollack.LocalFactors

public section

open Finset Polynomial
namespace Pollack

private noncomputable def badAt {f : ℤ[X]} (hf : f.Monic) (H p : ℕ) :
    Finset (Fin f.natDegree → Fin H) := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (localFactors f p).biUnion fun g =>
      univ.filter fun c => g ∣ (boxPolynomial hf c).map (Int.castRingHom (ZMod p))
  else ∅

private theorem badAt_card_le {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {H : ℕ} (hH : 0 < H) (p : ℕ) (hp : p.Prime) :
    ((badAt hf H p).card : ℝ) ≤
      ((4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H)) ^ f.natDegree : ℕ) *
        factorWeight f p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F (g : (ZMod p)[X]) := univ.filter fun c : Fin f.natDegree → Fin H =>
    g ∣ (boxPolynomial hf c).map (Int.castRingHom (ZMod p))
  let V := (4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H)) ^ f.natDegree
  have hcard : (badAt hf H p).card ≤ ∑ g ∈ localFactors f p, (F g).card := by
    simpa only [badAt, dite_eq_left hp, F] using
      (card_biUnion_le (s := localFactors f p) (t := F))
  calc
    _ ≤ ∑ g ∈ localFactors f p, ((F g).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ g ∈ localFactors f p, (V : ℝ) * ((p : ℝ) ^ g.natDegree)⁻¹ := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨_, hm, hdiv⟩ := (mem_localFactors hf).mp hg
      have h := box_factor_bound hf hd hH hp hm hdiv
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      rw [← div_eq_mul_inv, le_div_iff₀ (by exact pow_pos (by exact_mod_cast hp.pos) _)]
      exact_mod_cast h
    _ = _ := by simp only [factorWeight, dite_eq_left hp, mul_sum, V]

/-- Select one prime witness per surviving vector. There are only finitely many
selected primes, so the union bound involves an ordinary finite sum. -/
theorem box_tail_bound {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {H : ℕ} (hH : 0 < H) (S : Finset ℕ) (G : Finset (Fin f.natDegree → Fin H))
    (hcover : ∀ v ∈ G, ∃ p ∉ S, ∃ hp : Fact p.Prime, ∃ g ∈ @localFactors f p hp,
      g ∣ (boxPolynomial hf v).map (Int.castRingHom (ZMod p))) :
    ∃ T : Finset ℕ, Disjoint T S ∧ (G.card : ℝ) ≤
      ((4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H)) ^ f.natDegree : ℕ) *
        ∑ p ∈ T, factorWeight f p := by
  classical
  have hex (v : G) : ∃ p ∉ S, p.Prime ∧ v.val ∈ badAt hf H p := by
    obtain ⟨p, hout, hp, g, hg, hv⟩ := hcover v.val v.property
    refine ⟨p, hout, hp.out, ?_⟩
    simp only [badAt, dite_eq_left hp.out, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨g, hg, hv⟩
  choose r hS hr using hex
  let T := univ.image r
  have hsub : G ⊆ T.biUnion (badAt hf H) := by
    intro v hv
    exact mem_biUnion.mpr ⟨r ⟨v, hv⟩, mem_image_of_mem _ (mem_univ _), (hr ⟨v,hv⟩).2⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le (s := T) (t := badAt hf H))
  refine ⟨T, disjoint_left.mpr ?_, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact hS v
  · rw [mul_sum]
    calc _ ≤ ∑ p ∈ T, ((badAt hf H p).card : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by
        refine sum_le_sum fun p hp => badAt_card_le hf hd hH p ?_
        obtain ⟨v, _, rfl⟩ := mem_image.mp hp
        exact (hr v).1

end Pollack
