module

public import Pollack.ChebyshevFactorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central

@[expose] public section

namespace Pollack

open Finset Real
open scoped Nat.Prime

/-- Each pair of factors contributes at least two to the central binomial coefficient. -/
private theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ n.centralBinom := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : (n + 1) * (2 * 2 ^ n) ≤ (n + 1) * (n + 1).centralBinom := by
      rw [h]
      nlinarith [Nat.mul_le_mul_left (2 * (n + 1)) ih]
    simpa [pow_succ, Nat.mul_comm] using (Nat.le_of_mul_le_mul_left h' (by omega))

/-- The factorial lower bound for the second Chebyshev function (Lemma 2b). -/
theorem psi_lower {x : ℝ} (hx : 8 ≤ x) : x / 4 ≤ Chebyshev.psi x := by
  let n := ⌊x / 2⌋₊
  have hn : (n : ℝ) > x / 2 - 1 := Nat.sub_one_lt_floor _
  have hnx : ((2 * n : ℕ) : ℝ) ≤ x := by
    have := Nat.floor_le (show 0 ≤ x / 2 by linarith)
    push_cast
    dsimp [n]
    linarith
  have hfac := Nat.add_choose_mul_factorial_mul_factorial n n
  have hle : 2 ^ n * n.factorial * n.factorial ≤ (2*n).factorial := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (two_pow_le_centralBinom n))).trans_eq ?_
    simpa only [Nat.centralBinom, two_mul] using hfac
  have hdiff := (factorial_difference_bounds (2*n)).2
  rw [Nat.mul_div_cancel_left n (by decide : 0 < 2)] at hdiff
  have hlogfac := Real.log_le_log (by positivity : 0 < ((2^n * n.factorial * n.factorial : ℕ) : ℝ))
    (show ((2^n * n.factorial * n.factorial : ℕ) : ℝ) ≤ ((2*n).factorial : ℝ) by exact_mod_cast hle)
  push_cast at hlogfac
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    Real.log_pow] at hlogfac
  have hlog : (2 : ℝ) / 3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hproduct := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) by positivity)
  calc x / 4 ≤ n * log 2 := by linarith
    _ ≤ Chebyshev.psi (2 * n : ℕ) := by linarith
    _ ≤ Chebyshev.psi x := Chebyshev.psi_mono hnx

/-- A numerical logarithm bound, obtained from the tangent line at e. -/
private theorem log_le_three_quarters_sqrt {x : ℝ} (hx : 0 < x) :
    log x ≤ 3 / 4 * √x := by
  have hs := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos 1))
  rw [Real.log_div hs.ne' (Real.exp_ne_zero 1), Real.log_exp, Real.log_sqrt hx.le] at h
  have he : √x / Real.exp 1 ≤ 3 / 8 * √x := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [mul_nonneg hs.le (show 0 ≤ Real.exp 1 - 8/3 by linarith [Real.exp_one_gt_d9])]
  linarith

/-- The second Chebyshev function is bounded above by three times its argument (Lemma 2a). -/
theorem psi_upper {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 3 * x := by
  have h6 : log 6 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 2^3)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_le_log_six_mul _).trans (mul_le_mul h6 (Nat.floor_le hx) (Nat.cast_nonneg _) (by norm_num))

/-- The explicit pair of prime-counting estimates following Lemma 2. -/
theorem primeCounting_bounds {x : ℝ} (hx : 8 ≤ x) :
    x / (4 * log x) ≤ Nat.primeCounting ⌊x⌋₊ ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 7 * x / log x := by
  have h1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl := log_pos h1
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith [psi_lower hx, Chebyshev.psi_le_primeCounting_mul_log' x]
  · have hu := Chebyshev.pi_le_log4_mul_div h1
    rw [le_div_iff₀ hl]
    rw [Real.log_sqrt hx0.le] at hu
    have he : log 4 * x / (log x / 2) = 2 * log 4 * x / log x := by field_simp
    rw [he] at hu
    have hu' := mul_le_mul_of_nonneg_right hu hl.le
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hu'
    have h4 : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_right h4 hx0.le, Real.sq_sqrt hx0.le,
      mul_le_mul_of_nonneg_left (log_le_three_quarters_sqrt hx0) (Real.sqrt_nonneg x)]

end Pollack
