module

public import Pollack.Comparison
public import Pollack.ComparisonConvolution
public import Pollack.ComparisonSieve

@[expose] public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section
namespace Pollack

/-- Log factorial selected by the congruence `d*j = a` modulo `q`. -/
def scaledLog {q : ℕ} (d : ℕ) (a : ZMod q) (N : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, if (d : ZMod q) * j = a then Real.log j else 0

/-- Expanding the progression factorial by divisors gives the inner Chebyshev sums. -/
theorem unfold_logFactorialAP {q : ℕ} (a : ZMod q) (N : ℕ) :
    logFactorialAP a N = ∑ i ∈ Icc 1 N,
      ∑ j ∈ Icc 1 (N/i), if (i : ZMod q)*j = a then Λ j else 0 := by
  have h := sum_convolution_AP a N (ArithmeticFunction.zeta : ArithmeticFunction ℝ) Λ
  rw [zeta_mul_vonMangoldt] at h
  change (∑ n ∈ Icc 1 N, if (n : ZMod q) = a then ArithmeticFunction.log n else 0) = _
  rw [h]
  apply sum_congr rfl
  intro i hi
  have hi₀ : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
  simp [natCoe_apply, zeta_apply, hi₀]

/-- The progression-factorial identity after the restricted Möbius inversion. -/
theorem siftedPsi_eq_sum_log {q : ℕ} (P : Finset ℕ) (a : ZMod q) (N : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1) :
    siftedPsi P a N = ∑ d ∈ Icc 1 N, sieveMoebius P d * scaledLog d a (N/d) := by
  have h := sum_convolution_AP a N (smoothWeight P) Λ
  rw [← sieveMoebius_mul_log P (fun p hp => (hP p hp).1), sum_convolution_AP] at h
  change _ = ∑ d ∈ Icc 1 N, sieveMoebius P d * ∑ j ∈ Icc 1 (N/d),
    if (d : ZMod q) * j = a then ArithmeticFunction.log j else 0
  rw [h]
  unfold siftedPsi
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ Nat.factoredNumbers P
  · simp [hs, smoothWeight, psiAP, cast_eq_one_of_factored (fun p hp => (hP p hp).2) hs]
  · simp [hs, smoothWeight]

private lemma scaledLog_eq_of_unit {q d N : ℕ} (a : ZMod q) (u : (ZMod q)ˣ)
    (hu : (u : ZMod q) = d) : scaledLog d a N = logFactorialAP (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * a) N := by
  unfold scaledLog logFactorialAP
  refine sum_congr rfl fun j _ => ?_
  have h : (d : ZMod q)*j = a ↔ (j : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * a := by
    rw [← hu]
    constructor
    · intro h
      rw [← h, ← mul_assoc]
      simp
    · intro h
      rw [h, ← mul_assoc]
      simp
  simp only [h]

private lemma scaledLog_eq_zero {q d N : ℕ} {a : ZMod q}
    (hd : ¬ IsUnit (d : ZMod q)) (ha : IsUnit a) : scaledLog d a N = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have h : (d : ZMod q)*j ≠ a := by
    intro he
    exact hd (isUnit_of_mul_isUnit_left (he ▸ ha))
  simp [h]

/-- Lemma 3 of the manuscript, at integer cutoffs. -/
theorem siftedPsi_compare {q : ℕ} [NeZero q] (P : Finset ℕ) (a b : ZMod q) (N : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1) (ha : IsUnit a) (hb : IsUnit b) :
    |siftedPsi P a N - siftedPsi P b N| ≤ N := by
  rw [siftedPsi_eq_sum_log P a N hP, siftedPsi_eq_sum_log P b N hP, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d hd => ?_).trans
    (sum_log_quotient_le N))
  rw [← mul_sub, abs_mul]
  have hD : |scaledLog d a (N/d) - scaledLog d b (N/d)| ≤ Real.log (N/d : ℕ) := by
    by_cases hu : IsUnit (d : ZMod q)
    · obtain ⟨u,hu⟩ := hu
      rw [scaledLog_eq_of_unit a u hu, scaledLog_eq_of_unit b u hu]
      exact logFactorialAP_sub_le _ _ _
    · rw [scaledLog_eq_zero hu ha, scaledLog_eq_zero hu hb, sub_self, abs_zero]
      apply Real.log_nonneg
      exact_mod_cast Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1
  simpa using mul_le_mul (abs_sieveMoebius_le_one P d) hD (abs_nonneg _) zero_le_one

/-- The comparison for the real cutoff in the paper. -/
theorem siftedPsi_compare_real {q : ℕ} [NeZero q] (P : Finset ℕ) (a b : ZMod q)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1) (ha : IsUnit a) (hb : IsUnit b)
    {x : ℝ} (hx : 0 ≤ x) :
    |siftedPsi P a ⌊x⌋₊ - siftedPsi P b ⌊x⌋₊| ≤ x :=
  (siftedPsi_compare P a b _ hP ha hb).trans (Nat.floor_le hx)

end Pollack


