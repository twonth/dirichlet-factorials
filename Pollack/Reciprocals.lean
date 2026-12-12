module

public import Pollack.PolynomialDefinitions
public import Pollack.Definitions
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

public section
open Finset Filter MeasureTheory
noncomputable section
namespace Pollack

private def primeIndicator {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = a then 1 else 0

private lemma sum_primeIndicator {q : ℕ} (a : ZMod q) (t : ℝ) :
    ∑ n ∈ Icc 0 ⌊t⌋₊, primeIndicator a n = primeCount a t := by
  simp only [primeIndicator, primeCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2

private lemma inv_sq_integrable {y x : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc y x) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht₀ : t ≠ 0 := (hy.trans_le ht.1).ne'
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ ht₀)).continuousWithinAt

/-- Abel partial summation of the indicator of a prime residue class against 1/t. -/
theorem prime_reciprocals_abel {q : ℕ} (a : ZMod q) {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (p : ℝ)⁻¹) =
      x⁻¹ * primeCount a x - y⁻¹ * primeCount a y +
        ∫ t in y..x, (t^2)⁻¹ * primeCount a t := by
  have h := sum_mul_eq_sub_sub_integral_mul (primeIndicator a) (f := fun t : ℝ => t⁻¹) hy.le hyx
    (fun t ht => (hasDerivAt_inv (hy.trans_le ht.1).ne').differentiableAt)
    (by rw [deriv_inv']; exact (inv_sq_integrable hy).neg)
  simp only [sum_primeIndicator, deriv_inv, neg_mul, integral_neg, sub_neg_eq_add] at h
  rw [intervalIntegral.integral_of_le hyx, ← h, sum_filter]
  apply sum_congr rfl
  intro n _
  simp [primeIndicator, mul_ite]

/-- The quantitative lower bound makes the Abel integral grow at least as
c times the difference of the iterated logarithms of its endpoints. -/
theorem reciprocal_divergence_of_primeCount_lower {q : ℕ} {a : ZMod q} {c x₀ : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, x₀ ≤ x → c * (x / Real.log x) ≤ primeCount a x) :
    LargeReciprocalSums (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) := by
  classical
  intro B
  let y := max x₀ 2
  have hy : 1 < y := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right ..)
  have hy₀ : 0 < y := lt_trans zero_lt_one hy
  let boundary := y⁻¹ * primeCount a y
  have hgrow := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop
    (Real.log (Real.log y) + (B + boundary) / c)
  obtain ⟨x, hyx, hx⟩ := ((eventually_ge_atTop y).and hgrow).exists
  change Real.log (Real.log y) + (B + boundary) / c < Real.log (Real.log x) at hx
  have hgoal : B + boundary < c * (Real.log (Real.log x) - Real.log (Real.log y)) := by
    have hd : (B+boundary)/c < Real.log (Real.log x) - Real.log (Real.log y) := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hd
  have hsmall : IntervalIntegrable (fun t : ℝ => c * (t⁻¹ / Real.log t)) volume y x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht₁ := hy.trans_le ht.1
    have ht₀ := (zero_lt_one.trans ht₁).ne'
    have hlog := (Real.log_pos ht₁).ne'
    fun_prop
  have hlarge : IntervalIntegrable (fun t : ℝ => (t^2)⁻¹ * primeCount a t) volume y x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx]
    have he : (fun t : ℝ => (t^2)⁻¹ * (primeCount a t : ℝ)) =
        fun t : ℝ => (t^2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, primeIndicator a n := by
      funext t
      rw [sum_primeIndicator]
    rw [he]
    exact integrableOn_mul_sum_Icc (primeIndicator a) hy₀.le (inv_sq_integrable hy₀)
  have hl := intervalIntegral.integral_mono_on hyx hsmall hlarge (fun t ht => by
    have ht₀ := hy₀.trans_le ht.1
    have hlog := Real.log_pos (hy.trans_le ht.1)
    calc
      c * (t⁻¹ / Real.log t) = (t^2)⁻¹ * (c * (t / Real.log t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h t ((le_max_left x₀ 2).trans ht.1)) (by positivity))
  rw [intervalIntegral.integral_const_mul, integral_inv_div_log hy (hy.trans_le hyx)] at hl
  refine ⟨(Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
    fun p hp => (mem_filter.mp hp).2, ?_⟩
  rw [prime_reciprocals_abel a hy₀ hyx]
  have hpos : 0 ≤ x⁻¹ * (primeCount a x : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (hy₀.le.trans hyx)) (Nat.cast_nonneg _)
  dsimp only [boundary] at hgoal
  linarith

end Pollack

