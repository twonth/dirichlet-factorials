module

public import Pollack.Algebra
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public section
open Finset
namespace Pollack

/-- The finitary formulation of reciprocal divergence agrees with the usual
real series, with a zero term at every index outside the set. -/
theorem largeReciprocalSums_iff (P : ℕ → Prop) [DecidablePred P] :
    LargeReciprocalSums P ↔ ¬ Summable (fun n : ℕ ↦ if P n then (n : ℝ)⁻¹ else 0) := by
  classical
  let f (n : ℕ) : ℝ := if P n then (n : ℝ)⁻¹ else 0
  have hn (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  constructor
  · intro h hs
    obtain ⟨S, hS, hB⟩ := h (∑' n, f n)
    have hc := hs.sum_le_tsum S (fun n _ ↦ hn n)
    change ∑ n ∈ S, f n ≤ ∑' n, f n at hc
    have he : (∑ n ∈ S, f n) = ∑ n ∈ S, (n : ℝ)⁻¹ :=
      sum_congr rfl (fun n hn ↦ ite_eq_left (hS n hn))
    linarith
  · intro hs B
    by_contra! h
    apply hs
    apply summable_of_sum_le (c := B) hn
    intro S
    have hc := h (S.filter P) (fun n hn ↦ (mem_filter.mp hn).2)
    simpa only [sum_filter, f] using hc

/-- The elementary product inequality used on primes beyond the cutoff. -/
theorem lower_product (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n ∧ d n ≤ 1) (S : Finset ℕ) :
    1 - ∑ n ∈ S, (1 - d n) ≤ ∏ n ∈ S, d n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hs : 0 ≤ ∑ n ∈ S, (1 - d n) := sum_nonneg (fun n _ ↦ sub_nonneg.mpr (hd n).2)
    have h := mul_le_mul_of_nonneg_left ih (hd a).1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hd a).2) hs]

/-- Positive local densities stay uniformly positive after multiplication if
their deficits are summable. The finite initial set may be chosen arbitrarily
large after excluding a tail of mass one half. -/
theorem sieve_density_lower (d : ℕ → ℝ) (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hs : Summable fun n ↦ 1 - d n) :
    ∃ c : ℝ, 0 < c ∧ ∃ E : Finset ℕ, ∀ S : Finset ℕ, E ⊆ S → c ≤ ∏ n ∈ S, d n := by
  classical
  obtain ⟨E, hE⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  have hprod : 0 < ∏ n ∈ E, d n := prod_pos fun n _ ↦ (hd n).1
  refine ⟨(∏ n ∈ E, d n)/2, by positivity, E, fun S hES ↦ ?_⟩
  have ht := hE (S \ E) sdiff_disjoint
  rw [Real.norm_eq_abs] at ht
  have htail := lower_product d (fun n ↦ ⟨(hd n).1.le, (hd n).2⟩) (S \ E)
  have hhalf : (1/2 : ℝ) ≤ ∏ n ∈ S \ E, d n := by
    have := le_abs_self (∑ n ∈ S \ E, (1-d n))
    linarith
  rw [← prod_sdiff hES]
  linarith [mul_le_mul_of_nonneg_right hhalf hprod.le]

/-- Contradiction at the end of the box sieve. If every surviving fraction
is bounded by a fixed multiple of a finite sum of tail weights, the weights
cannot be summable. -/
theorem sieve_weights_diverge (d w : ℕ → ℝ) (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hw : ∀ n, 1 - d n ≤ w n) (C : ℝ) (hC : 0 < C)
    (hcover : ∀ S : Finset ℕ, 2 ∈ S → ∃ T : Finset ℕ, Disjoint T S ∧
      ∏ n ∈ S, d n ≤ C * ∑ n ∈ T, w n) : ¬ Summable w := by
  classical
  intro hs
  have hsum := hs.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (hd n).2) hw
  obtain ⟨c, hc, E, hE⟩ := sieve_density_lower d hd hsum
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp hs (c/C) (div_pos hc hC)
  obtain ⟨T, hT, hcov⟩ := hcover (insert 2 (E ∪ F)) (mem_insert_self ..)
  have hdens := hE (insert 2 (E ∪ F)) (subset_union_left.trans (subset_insert ..))
  have ht := hF T (hT.mono_right (subset_union_right.trans (subset_insert ..)))
  rw [Real.norm_eq_abs] at ht
  exact (not_lt_of_ge (hdens.trans hcov))
    (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp ((le_abs_self _).trans_lt ht))

end Pollack


