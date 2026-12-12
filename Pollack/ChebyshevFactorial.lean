module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

namespace Pollack

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

private theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Ioc 0 (N + 1) = insert (N+1) (Ioc 0 N) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      hs, sum_insert (by simp)]

/-- Equation (1) of the manuscript, with the inner cutoff written using natural division. -/
theorem log_factorial_eq_sum_psi (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ Ioc 0 N, Chebyshev.psi (N / j : ℕ) := by
  rw [log_factorial_eq_sum]
  have he := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℝ) vonMangoldt N
  rw [zeta_mul_vonMangoldt] at he
  simp only [ArithmeticFunction.log_apply] at he
  refine he.trans (sum_congr rfl fun j hj => ?_)
  simp [natCoe_apply, zeta_apply_ne (mem_Ioc.mp hj).1.ne', Chebyshev.psi]

/-- Collecting the same terms by prime power instead of by cofactor. -/
theorem log_factorial_eq_sum_floors (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  simpa only [vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    (sum_Ioc_mul_zeta_eq_sum vonMangoldt N)

private theorem log_factorial_eq_sum_range (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ range N, Chebyshev.psi (N / (j+1) : ℕ) := by
  rw [log_factorial_eq_sum_psi, ← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Subtracting twice the sum of the even-indexed terms reverses their signs. -/
private theorem alternating_eq_sub_even (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range N, (-1 : ℝ)^j * f (j+1)) =
      (∑ j ∈ range N, f (j+1)) - 2 * ∑ j ∈ range (N/2), f (2*(j+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun j => f (j+1)), ih]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, show (n+1)/2 = n/2 by obtain ⟨k,hk⟩ := he; omega]
      ring
    · obtain ⟨k, hk⟩ := ho
      rw [(show Odd n from ⟨k,hk⟩).neg_one_pow, show (n+1)/2 = n/2+1 by omega,
        sum_range_succ, show 2*(n/2+1) = n+1 by omega]
      ring

/-- The alternating expansion ψ(N) − ψ(N/2) + ψ(N/3) − ⋯. -/
theorem factorial_difference_eq_alternating (N : ℕ) :
    Real.log (N.factorial : ℝ) - 2 * Real.log ((N/2).factorial : ℝ) =
      ∑ j ∈ range N, (-1 : ℝ)^j * Chebyshev.psi (N / (j+1) : ℕ) := by
  rw [alternating_eq_sub_even (fun j => Chebyshev.psi (N/j : ℕ))]
  simp_rw [log_factorial_eq_sum_range, Nat.div_div_eq_div_mul]

private theorem alternating_step (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (n+1), (-1 : ℝ)^j * f j) =
      f 0 - ∑ j ∈ range n, (-1 : ℝ)^j * f (j+1) := by
  rw [sum_range_succ']
  simp [pow_succ, ← sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- The alternating sum of finitely many decreasing nonnegative terms is
between zero and its first term, by successively removing the first term. -/
private theorem alternating_range_bounds (n : ℕ) (f : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ f j) (hm : Antitone f) :
    0 ≤ (∑ j ∈ range n, (-1 : ℝ)^j * f j) ∧
      (∑ j ∈ range n, (-1 : ℝ)^j * f j) ≤ f 0 := by
  induction n generalizing f with
  | zero => simp [hp]
  | succ n ih =>
    have h := ih (fun j => f (j+1)) (fun j => hp _) (fun _ _ h => hm (Nat.succ_le_succ h))
    rw [alternating_step]
    constructor <;> linarith [h.1, h.2, hm (show 0 ≤ 1 by decide)]

/-- The first and second partial sums bound the alternating expansion. -/
theorem factorial_difference_bounds (N : ℕ) :
    let D := Real.log (N.factorial : ℝ) - 2 * Real.log ((N / 2).factorial : ℝ)
    Chebyshev.psi N - Chebyshev.psi (N / 2 : ℕ) ≤ D ∧ D ≤ Chebyshev.psi N := by
  dsimp only
  rw [factorial_difference_eq_alternating]
  cases N with
  | zero => simp
  | succ n =>
    let f := fun j : ℕ => Chebyshev.psi ((n+1) / (j+1) : ℕ)
    have hm : Antitone f := by
      intro i j hij
      apply Chebyshev.psi_mono
      exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr
        ((Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)).trans (Nat.div_mul_le_self _ _))
    have hp (j) : 0 ≤ f j := Chebyshev.psi_nonneg _
    have h := alternating_range_bounds n (fun j => f (j+1))
      (fun j => hp _) (fun _ _ h => hm (Nat.succ_le_succ h))
    rw [← show f 0 = Chebyshev.psi (n+1 : ℕ) by simp [f]]
    change f 0 - f 1 ≤ (∑ j ∈ range (n+1), (-1:ℝ)^j * f j) ∧
      (∑ j ∈ range (n+1), (-1:ℝ)^j * f j) ≤ f 0
    rw [alternating_step]
    constructor <;> linarith [h.1, h.2]

/-- Pairing consecutive numerator factors gives the two factorial ratios. -/
theorem factorial_pair_products (n : ℕ) :
    ((2*n).factorial : ℝ) / (n.factorial : ℝ)^2 =
      (∏ j ∈ range n, (4 - 2 / (j+1 : ℝ))) ∧
    ((2*n+1).factorial : ℝ) / (n.factorial : ℝ)^2 =
      (∏ j ∈ range n, (4 + 2 / (j+1 : ℝ))) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← ih.1, ← ih.2,
      show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    constructor <;> field_simp <;> ring

private theorem factorial_ratio_bounds (n : ℕ) :
    (2 : ℝ)^n ≤ ((2*n).factorial : ℝ) / (n.factorial : ℝ)^2 ∧
    ((2*n+1).factorial : ℝ) / (n.factorial : ℝ)^2 ≤ (6 : ℝ)^n := by
  rw [(factorial_pair_products n).1, (factorial_pair_products n).2]
  have ht (j : ℕ) : (2 : ℝ) / (j+1 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  constructor
  · calc (2 : ℝ)^n = ∏ _j ∈ range n, (2 : ℝ) := by simp
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => by linarith [ht j])
  · calc _ ≤ ∏ _j ∈ range n, (6 : ℝ) := prod_le_prod₀
           (fun j _ => by positivity) (fun j _ => by linarith [ht j])
         _ = _ := by simp

/-- The paired-factor products give n log 2 ≤ D(N) ≤ n log 6, where n = ⌊N/2⌋. -/
theorem factorial_difference_log_bounds (N : ℕ) :
    let n := N / 2
    let D := Real.log (N.factorial : ℝ) - 2 * Real.log (n.factorial : ℝ)
    n * Real.log 2 ≤ D ∧ D ≤ n * Real.log 6 := by
  dsimp only
  let n := N/2
  have hL : (2 : ℝ)^n ≤ (N.factorial : ℝ) / (n.factorial : ℝ)^2 := by
    apply (factorial_ratio_bounds n).1.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.factorial_le (show 2*n ≤ N by dsimp [n]; omega)
  have hU : (N.factorial : ℝ) / (n.factorial : ℝ)^2 ≤ (6 : ℝ)^n := by
    apply le_trans _ (factorial_ratio_bounds n).2
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.factorial_le (show N ≤ 2*n+1 by dsimp [n]; omega)
  have hL' := Real.log_le_log (by positivity) hL
  have hU' := Real.log_le_log (by positivity) hU
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hL' hU'
  exact ⟨hL', hU'⟩

/-- The upper bound from the odd factorial ratio. -/
theorem factorial_difference_upper (N : ℕ) :
    Real.log (N.factorial : ℝ) - 2 * Real.log ((N / 2).factorial : ℝ) ≤
      (N / 2 : ℕ) * Real.log 6 := (factorial_difference_log_bounds N).2

/-- Iterating the upper bound on each dyadic difference. -/
theorem psi_le_log_six_mul (N : ℕ) : Chebyshev.psi N ≤ Real.log 6 * N := by
  have hl : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    have hhalf := ih (N/2) (Nat.div_lt_self hN (by norm_num))
    have hd := (factorial_difference_bounds N).1.trans (factorial_difference_upper N)
    have hn : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    nlinarith [mul_le_mul_of_nonneg_left hn hl]

end Pollack
