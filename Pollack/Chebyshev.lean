module

public import Pollack.ChebyshevFactorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace Pollack

open Finset Real
open scoped Nat.Prime

/-- The factorial lower bound for the second Chebyshev function (Lemma 2b). -/
theorem psi_lower {x : ℝ} (hx : 8 ≤ x) : x / 4 ≤ Chebyshev.psi x := by
  let N := ⌊x⌋₊
  let n := N/2
  have hfloor : ⌊x/2⌋₊ = n := Nat.floor_div_ofNat x 2
  have hn : x / 2 - 1 < (n : ℝ) := hfloor ▸ Nat.sub_one_lt_floor (x/2)
  have hlog : (2 : ℝ) / 3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  calc x / 4 ≤ n * log 2 := by
         linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]
       _ ≤ Chebyshev.psi N :=
         (factorial_difference_log_bounds N).1.trans (factorial_difference_bounds N).2
       _ = Chebyshev.psi x := (Chebyshev.psi_eq_psi_coe_floor x).symm

/-- The second Chebyshev function is bounded above by three times its argument (Lemma 2a). -/
theorem psi_upper {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 3 * x := by
  have h6 : log 6 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 2^3)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_le_log_six_mul _).trans (mul_le_mul h6 (Nat.floor_le hx) (Nat.cast_nonneg _) (by norm_num))

/-- Each prime above √x contributes at least (log x)/2 to ψ(x). -/
theorem primeCounting_le_sqrt_add_psi {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ √x + 2 * Chebyshev.psi x / log x := by
  classical
  let primes := Nat.primesLE ⌊x⌋₊
  let small := primes.filter (fun p : ℕ => (p : ℝ) ≤ √x)
  let large := primes.filter (fun p : ℕ => ¬ (p : ℝ) ≤ √x)
  have hcount : small.card + large.card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_filter_add_card_filter_not ..
  have hsmall : (small.card : ℝ) ≤ √x := by
    apply le_trans _ (Nat.floor_le (Real.sqrt_nonneg x))
    exact_mod_cast (calc
      small.card ≤ (Icc 1 ⌊√x⌋₊).card := card_le_card fun p hp =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,
          Nat.le_floor (mem_filter.mp hp).2⟩
      _ = ⌊√x⌋₊ := by simp)
  have hlarge : (large.card : ℝ) * (log x / 2) ≤ Chebyshev.psi x := calc
    _ = ∑ p ∈ large, log x / 2 := by simp
    _ ≤ ∑ p ∈ large, log p := by
      apply sum_le_sum
      intro p hp
      rw [← Real.log_sqrt (by linarith : 0 ≤ x)]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (le_of_lt (lt_of_not_ge (mem_filter.mp hp).2))
    _ ≤ ∑ p ∈ primes, log p := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ Chebyshev.psi x := (Chebyshev.theta_eq_sum_primesLE x) ▸ Chebyshev.theta_le_psi x
  have hl := Real.log_pos hx
  rw [← hcount, Nat.cast_add]
  apply add_le_add hsmall
  exact (le_div_iff₀ hl).mpr (by linarith)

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
  · apply (primeCounting_le_sqrt_add_psi h1).trans
    have hs := Real.sqrt_pos.mpr hx0
    have ht := Real.log_le_sub_one_of_pos (half_pos hs)
    rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx0.le] at ht
    have hlog : log x ≤ √x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    nlinarith [mul_le_mul_of_nonneg_left hlog hs.le, Real.sq_sqrt hx0.le, psi_upper hx0.le]

end Pollack
