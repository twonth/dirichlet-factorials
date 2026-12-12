module

public import Pollack.Algebra
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.PSeries

@[expose] public section
open Polynomial Finset UniqueFactorizationMonoid
noncomputable section
namespace Pollack

/-- The polynomial whose coefficient vector is `v` (constant coefficient first). -/
def coeffPoly {R : Type*} [Semiring R] {h : ℕ} (v : Fin h → R) : R[X] :=
  ∑ i : Fin h, monomial i (v i)

/-- Distinct monic irreducible factors of the reduction of `f`. -/
def localFactors (f : ℤ[X]) (p : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical exact (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).toFinset

theorem mem_localFactors {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} :
    g ∈ localFactors f p ↔ Irreducible g ∧ g.Monic ∧ g ∣ f.map (Int.castRingHom (ZMod p)) := by
  classical
  simp only [localFactors, Multiset.mem_toFinset]
  exact Polynomial.mem_normalizedFactors_iff (hf.map _).ne_zero

/-- Coefficient vectors which avoid every irreducible factor of `f` modulo `p`. -/
def localGood (f : ℤ[X]) (p : ℕ) [Fact p.Prime] : Finset (Fin f.natDegree → ZMod p) := by
  classical exact univ.filter fun v => ∀ g ∈ localFactors f p, ¬ g ∣ coeffPoly v

def factorWeight (f : ℤ[X]) (p : ℕ) : ℝ := by
  classical
  exact if hp : p.Prime then letI : Fact p.Prime := ⟨hp⟩
                             ∑ g ∈ localFactors f p, ((p : ℝ)^g.natDegree)⁻¹
        else 0

def localDensity (f : ℤ[X]) (p : ℕ) : ℝ := by
  classical
  exact if hp : p.Prime then letI : Fact p.Prime := ⟨hp⟩
                             (localGood f p).card / (p : ℝ)^f.natDegree
        else 1

theorem factorWeight_nonneg (f : ℤ[X]) (p : ℕ) : 0 ≤ factorWeight f p := by
  classical
  unfold factorWeight
  split
  · apply sum_nonneg; intros; positivity
  · rfl

theorem card_localFactors_le {f : ℤ[X]} (hf : f.Monic) (p : ℕ) [Fact p.Prime] :
    (localFactors f p).card ≤ f.natDegree := by
  classical
  let F := f.map (Int.castRingHom (ZMod p))
  let S := normalizedFactors F
  have hm : F.Monic := hf.map _
  have hprod : S.prod = F := (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hpos (g) (hg : g ∈ S) : 0 < g.natDegree :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hg).1.natDegree_pos
  have hsum (T : Multiset (ZMod p)[X]) (hT : ∀ g ∈ T, 0 < g.natDegree) :
      T.card ≤ (T.map Polynomial.natDegree).sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hrest := ih (fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      have hfirst := hT a (Multiset.mem_cons_self ..)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  calc
    _ ≤ S.card := Multiset.toFinset_card_le _
    _ ≤ _ := hsum S hpos
    _ = S.prod.natDegree := (natDegree_multiset_prod_of_monic _ fun g hg =>
      ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hg).2.1).symm
    _ = f.natDegree := by rw [hprod]; exact hf.natDegree_map _

private theorem root_of_linear_factor {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : (ZMod p)[X]} (hg : g ∈ localFactors f p) (h₁ : g.natDegree = 1) : RootPrime f p := by
  obtain ⟨_, hmon, hd⟩ := (mem_localFactors hf).mp hg
  refine ⟨Fact.out, -g.coeff 0, Polynomial.IsRoot.dvd ?_ hd⟩
  have he := eq_X_add_C_of_degree_eq_one (show g.degree = 1 by rw [degree_eq_natDegree hmon.ne_zero,h₁]; rfl)
  conv_lhs => rw [he]
  simp [IsRoot, hmon.leadingCoeff]

/-- If the root-prime reciprocals were summable then so would be all local sieve weights. -/
theorem summable_factorWeight {f : ℤ[X]} (hf : f.Monic) (h : ¬ LargeReciprocalSums (RootPrime f)) :
    Summable (factorWeight f) := by
  classical
  let r (p : ℕ) : ℝ := if RootPrime f p then (p : ℝ)⁻¹ else 0
  have hr (p : ℕ) : 0 ≤ r p := by dsimp [r]; split <;> positivity
  have hbounded : ∃ B : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, RootPrime f p) → ∑ p ∈ S, (p : ℝ)⁻¹ ≤ B := by
    simpa only [LargeReciprocalSums, not_forall, not_exists, not_and, not_lt] using h
  obtain ⟨B,hB⟩ := hbounded
  have hs : Summable r := summable_of_sum_le hr fun S => by
    simpa only [r, ← sum_filter] using hB (S.filter (RootPrime f)) (fun p hp => (mem_filter.mp hp).2)
  have ht := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).add hs
  apply Summable.of_nonneg_of_le (factorWeight_nonneg f) _ (ht.mul_left (f.natDegree : ℝ))
  intro p
  change factorWeight f p ≤ f.natDegree * (((p : ℝ)^2)⁻¹ + r p)
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    simp only [factorWeight, dite_eq_left hp]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    calc
      _ ≤ ∑ _g ∈ localFactors f p, (((p : ℝ)^2)⁻¹ + r p) := by
        apply sum_le_sum
        intro g hg
        by_cases h₁ : g.natDegree = 1
        · simp [h₁, r, root_of_linear_factor hf hg h₁]
        · have hpos := ((mem_localFactors hf).mp hg).1.natDegree_pos
          have hk : 2 ≤ g.natDegree := by omega
          refine le_trans ?_ (le_add_of_nonneg_right (hr p))
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 hk)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact card_localFactors_le hf p
  · simp only [factorWeight, dite_eq_right hp]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (hr p))

end Pollack

