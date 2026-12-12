module

public import Pollack.AlgebraBox
public import Pollack.LocalFactors
public import Pollack.AlgebraSieve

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

/-- Double-count the pairs consisting of a surviving vector and a prime p > z
at which it meets f. Each vector contributes at least once. -/
theorem box_prime_tail_bound {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {H : ℕ} (hH : 0 < H) (z : ℕ) (G : Finset (Fin f.natDegree → Fin H))
    (hs : Summable (factorWeight f))
    (hcover : ∀ v ∈ G, ∃ p > z, ∃ hp : Fact p.Prime, ∃ g ∈ @localFactors f p hp,
      g ∣ (boxPolynomial hf v).map (Int.castRingHom (ZMod p))) :
    (G.card : ℝ) ≤
      ((4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H)) ^ f.natDegree : ℕ) *
        primeTail (factorWeight f) z := by
  classical
  let V : ℝ := ((4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H)) ^ f.natDegree : ℕ)
  let w (p : ℕ) := if z < p ∧ p.Prime then factorWeight f p else 0
  let B (p : ℕ) := if z < p ∧ p.Prime then badAt hf H p else ∅
  let hit (v : Fin f.natDegree → Fin H) (p : ℕ) : ℝ := if v ∈ B p then 1 else 0
  have hw := summable_primeTail_terms (factorWeight_nonneg f) hs z
  have hcard (p : ℕ) : ((B p).card : ℝ) ≤ V * w p := by
    by_cases hp : z < p ∧ p.Prime
    · simpa only [w, B, V, ite_eq_left hp] using badAt_card_le hf hd hH p hp.2
    · simp [B, w, hp]
  have hB : Summable (fun p => ((B p).card : ℝ)) :=
    (hw.mul_left V).of_nonneg_of_le (fun _ => by positivity) hcard
  have hhit (v) : Summable (hit v) := by
    apply hB.of_nonneg_of_le
    · intro p; dsimp [hit]; split <;> norm_num
    · intro p
      by_cases hv : v ∈ B p
      · simpa only [hit, ite_eq_left hv] using
          (show (1 : ℝ) ≤ (B p).card by exact_mod_cast one_le_card.mpr (show (B p).Nonempty from ⟨v,hv⟩))
      · simp [hit, hv]
  have hcount (v) (hv : v ∈ G) : (1 : ℝ) ≤ ∑' p, hit v p := by
    obtain ⟨p, hlarge, hp, g, hg, hgv⟩ := hcover v hv
    have hmem : v ∈ B p := by
      have hcond : z < p ∧ p.Prime := ⟨hlarge,hp.out⟩
      simp only [B, ite_eq_left hcond, badAt, dite_eq_left hp.out, mem_biUnion,
        mem_filter, mem_univ, true_and]
      exact ⟨g,hg,hgv⟩
    simpa only [hit, ite_eq_left hmem] using
      (hhit v).le_tsum p (fun k _ => by dsimp [hit]; split <;> norm_num)
  have hsum (p : ℕ) : ∑ v ∈ G, hit v p ≤ ((B p).card : ℝ) := by
    rw [show (∑ v ∈ G, hit v p) = ((G ∩ B p).card : ℝ) by simp [hit]]
    exact_mod_cast card_le_card (inter_subset_right : G ∩ B p ⊆ B p)
  calc
    (G.card : ℝ) = ∑ _v ∈ G, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ G, ∑' p, hit v p := sum_le_sum hcount
    _ = ∑' p, ∑ v ∈ G, hit v p := (Summable.tsum_finsetSum fun v _ => hhit v).symm
    _ ≤ ∑' p, V * w p := (summable_sum (s := G) fun v _ => hhit v).tsum_le_tsum
      (fun p => (hsum p).trans (hcard p)) (hw.mul_left V)
    _ = _ := tsum_mul_left

end Pollack
