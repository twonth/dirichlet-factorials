module

public import Pollack.Algebra
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.NumberTheory.PrimeCounting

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


/-- The sum of the weights over all primes strictly greater than z. -/
@[expose] noncomputable def primeTail (w : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑' p : ℕ, if z < p ∧ p.Prime then w p else 0

theorem summable_primeTail_terms {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hs : Summable w) (z : ℕ) :
    Summable (fun p : ℕ => if z < p ∧ p.Prime then w p else 0) := by
  apply hs.of_nonneg_of_le
  · intro p; split <;> simp [hw]
  · intro p; split <;> simp [hw]

open Filter
open scoped Topology in
/-- The tails of a summable series of nonnegative prime weights tend to zero. -/
theorem primeTail_tendsto {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (hs : Summable w) :
    Tendsto (primeTail w) atTop (𝓝 0) := by
  let v (p : ℕ) := if p.Prime then w p else 0
  have heq (z : ℕ) : primeTail w z = ∑' n : ℕ, v (n + (z + 1)) := by
    let term (p : ℕ) := if z < p ∧ p.Prime then w p else 0
    have hsplit := (summable_primeTail_terms hw hs z).sum_add_tsum_nat_add (z + 1)
    have hzero : ∑ p ∈ range (z+1), term p = 0 := by
      apply sum_eq_zero
      intro p hp
      have hle := Nat.le_of_lt_succ (mem_range.mp hp)
      simp [term, not_lt.mpr hle]
    change (∑ p ∈ range (z+1), term p) + (∑' n, term (n+(z+1))) = primeTail w z at hsplit
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    apply tsum_congr
    intro n
    simp [term, v, show z < n + (z+1) by omega]
  simp_rw [funext heq]
  exact (tendsto_sum_nat_add v).comp (tendsto_add_atTop_nat 1)

/-- Once the weight beyond y is less than one half, all later density products
are at least half the initial product through y. -/
theorem prime_product_lower {d w : ℕ → ℝ} (hd : ∀ p, 0 < d p ∧ d p ≤ 1)
    (hw : ∀ p, 0 ≤ w p) (herr : ∀ p, 1 - d p ≤ w p) (hs : Summable w)
    {y z : ℕ} (hy : primeTail w y < 1/2) (hyz : y ≤ z) :
    (∏ p ∈ y.primesLE, d p) / 2 ≤ ∏ p ∈ z.primesLE, d p := by
  classical
  have hsub : y.primesLE ⊆ z.primesLE := fun _ hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hyz, Nat.prime_of_mem_primesLE hp⟩
  let S := z.primesLE \ y.primesLE
  have hdef : ∑ p ∈ S, (1 - d p) ≤ primeTail w y := by
    calc
      _ ≤ ∑ p ∈ S, (if y < p ∧ p.Prime then w p else 0) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpz, hpy⟩ := mem_sdiff.mp hp
        have hpr := Nat.prime_of_mem_primesLE hpz
        have hlt : y < p := lt_of_not_ge fun hle => hpy (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
        simpa only [hlt, hpr, and_self, ite_true] using herr p
      _ ≤ _ := (summable_primeTail_terms hw hs y).sum_le_tsum S (by
        intro p _; split <;> simp [hw])
  have hprod := lower_product d (fun p => ⟨(hd p).1.le, (hd p).2⟩) S
  have hhalf : (1/2 : ℝ) ≤ ∏ p ∈ S, d p := by linarith
  have hpos : 0 < ∏ p ∈ y.primesLE, d p := prod_pos fun p _ => (hd p).1
  rw [← prod_sdiff hsub]
  linarith [mul_le_mul_of_nonneg_right hhalf hpos.le]

end Pollack
