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

/-- In the doubled difference of log factorials, each coefficient of Λ is zero
or one. The powers above the halfway point all receive coefficient one. -/
theorem factorial_difference_bounds (N : ℕ) :
    let D := Real.log (N.factorial : ℝ) - 2 * Real.log ((N / 2).factorial : ℝ)
    Chebyshev.psi N - Chebyshev.psi (N / 2 : ℕ) ≤ D ∧ D ≤ Chebyshev.psi N := by
  dsimp only
  let M := N / 2
  have hMN : M ≤ N := Nat.div_le_self _ _
  have extend : ∀ d ∈ Ioc 0 N, d ∉ Ioc 0 M → M / d = 0 := by
    intro d hd h
    exact Nat.div_eq_of_lt (lt_of_not_ge fun h' => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, h'⟩))
  have he : Real.log (M.factorial : ℝ) =
      ∑ d ∈ Ioc 0 N, vonMangoldt d * (M / d : ℕ) := by
    rw [log_factorial_eq_sum_floors]
    exact sum_subset (Ioc_subset_Ioc_right hMN) (fun d hd h => by simp [extend d hd h])
  have hv (d : ℕ) : ((N / d % 2 : ℕ) : ℝ) = ((N / d : ℕ) : ℝ) - 2 * ((M / d : ℕ) : ℝ) := by
    have hcomm : M / d = N / d / 2 := by simp only [M, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hcomm]
    have h : ((N / d % 2 : ℕ) : ℝ) + 2 * ((N / d / 2 : ℕ) : ℝ) = ((N / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.mod_add_div (N / d) 2
    linarith
  have hD : Real.log (N.factorial : ℝ) - 2 * Real.log (M.factorial : ℝ) =
      ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N / d % 2 : ℕ) : ℝ) := by
    rw [he, log_factorial_eq_sum_floors, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [hv d]
    ring
  have hψ : Chebyshev.psi (M : ℕ) =
      ∑ d ∈ Ioc 0 N, if d ≤ M then vonMangoldt d else 0 := by
    rw [← sum_filter]
    simp only [Chebyshev.psi, Nat.floor_natCast]
    congr 1
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  rw [show N / 2 = M from rfl, hD, hψ, Chebyshev.psi, Nat.floor_natCast, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    by_cases hm : d ≤ M
    · simp only [ite_eq_left hm, sub_self]
      exact mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    · have h1 : N / d = 1 := Nat.div_eq_of_lt_le (by simpa using (mem_Ioc.mp hd).2)
          (by dsimp [M] at hm; omega)
      simp [hm, h1]
  · apply sum_le_sum
    intro d _
    apply mul_le_of_le_one_right vonMangoldt_nonneg
    exact_mod_cast (show N / d % 2 ≤ 1 by omega)

private theorem factorial_odd_upper (n : ℕ) :
    (2 * n + 1).factorial ≤ 6 ^ n * n.factorial ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2*n+3)*(2*n+2) ≤ 6*(n+1)^2 := by nlinarith
    calc
      (2*(n+1)+1).factorial = ((2*n+3)*(2*n+2)) * (2*n+1).factorial := by
        rw [show 2 * (n+1)+1 = (2*n+1)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      _ ≤ (6*(n+1)^2) * (6 ^ n * n.factorial ^ 2) := Nat.mul_le_mul h ih
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; ring

/-- The doubled difference of log factorials is at most ⌊N/2⌋ log 6. -/
theorem factorial_difference_upper (N : ℕ) :
    Real.log (N.factorial : ℝ) - 2 * Real.log ((N / 2).factorial : ℝ) ≤
      (N / 2 : ℕ) * Real.log 6 := by
  let n := N / 2
  have h := (Nat.factorial_le (show N ≤ 2*n+1 by dsimp [n]; omega)).trans (factorial_odd_upper n)
  have hl := Real.log_le_log (show 0 < (N.factorial : ℝ) by positivity)
    (show (N.factorial : ℝ) ≤ (6 ^ n * n.factorial ^ 2 : ℕ) by exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  change _ - 2 * Real.log (n.factorial : ℝ) ≤ (n : ℝ) * _
  norm_num only [Nat.cast_ofNat] at hl
  linarith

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
