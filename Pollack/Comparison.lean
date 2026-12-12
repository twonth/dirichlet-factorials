module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Pollack

/-- Logarithm of the progression factorial up to and including `N`. -/
def logFactorialAP {q : ℕ} (a : ZMod q) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if (n : ZMod q) = a then Real.log n else 0

/-- Summing the logarithms agrees with taking the logarithm of the actual product. -/
theorem logFactorialAP_eq_log_prod {q : ℕ} (a : ZMod q) (N : ℕ) :
    logFactorialAP a N = Real.log ((∏ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = a), n : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod, sum_filter]
  · rfl
  · intro n hn
    have h₁ := (mem_Icc.mp (mem_filter.mp hn).1).1
    exact_mod_cast (show n ≠ 0 by omega)

private lemma logFactorialAP_succ {q N : ℕ} (a : ZMod q) :
    logFactorialAP a (N+1) = logFactorialAP a N +
      (if ((N+1 : ℕ) : ZMod q) = a then Real.log (N+1 : ℕ) else 0) := by
  unfold logFactorialAP
  rw [show Icc 1 (N+1) = insert (N+1) (Icc 1 N) by ext n; simp; omega,
    sum_insert (by simp), add_comm]

private lemma residue_succ {q : ℕ} [NeZero q] (N : ℕ) :
    (N+1) % q = if N % q + 1 = q then 0 else N % q + 1 := by
  have h := Nat.mod_lt N (NeZero.pos q)
  rw [← Nat.mod_add_mod]
  split
  next hq => rw [hq, Nat.mod_self]
  next hq => exact Nat.mod_eq_of_lt (by omega)

private lemma interlacing {q : ℕ} [NeZero q] {a b : ZMod q} (hab : a.val < b.val) (N : ℕ) :
    let D := logFactorialAP a N - logFactorialAP b N
    if a.val ≤ N % q ∧ N % q < b.val then 0 ≤ D ∧ D ≤ Real.log N
    else -Real.log N ≤ D ∧ D ≤ 0 := by
  induction N with
  | zero => simp [logFactorialAP]
  | succ N ih =>
    dsimp only at ih ⊢
    have hmono : Real.log N ≤ Real.log (N+1 : ℕ) := by
      rcases N with _ | n
      · simp
      · apply Real.log_le_log <;> push_cast <;> first | positivity | linarith
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have hr := Nat.mod_lt N (NeZero.pos q)
    have hnext := residue_succ (q := q) N
    have hcast (z : ZMod q) : ((N+1 : ℕ) : ZMod q) = z ↔ (N+1) % q = z.val := by
      rw [← ZMod.val_natCast, (ZMod.val_injective q).eq_iff]
    rw [logFactorialAP_succ, logFactorialAP_succ]
    simp only [hcast]
    split_ifs at ih hnext ⊢ <;> (try omega) <;> (try constructor <;> linarith [ih.1, ih.2])

/-- Interleaving two residue classes bounds the difference by the last logarithm. -/
theorem logFactorialAP_sub_le {q : ℕ} [NeZero q] (a b : ZMod q) (N : ℕ) :
    |logFactorialAP a N - logFactorialAP b N| ≤ Real.log N := by
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    cases N with
    | zero => simp
    | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
  rcases lt_trichotomy a.val b.val with h | h | h
  · have hD := interlacing h N
    split_ifs at hD <;> rw [abs_le] <;> constructor <;> linarith [hD.1, hD.2]
  · rw [(ZMod.val_injective q) h]; simp [hlog]
  · have hD := interlacing h N
    split_ifs at hD <;> rw [abs_le] <;> constructor <;> linarith [hD.1, hD.2]

/-- The sum of logarithms in Lemma 3 is the logarithm of a single term of
the exponential series, with the real cutoff x in its numerator. -/
theorem sum_log_real_quotient {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, Real.log (x / d)) =
        Real.log (x ^ ⌊x⌋₊ / (⌊x⌋₊.factorial : ℝ)) ∧
      Real.log (x ^ ⌊x⌋₊ / (⌊x⌋₊.factorial : ℝ)) ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp
  let N := ⌊x⌋₊
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  change (∑ d ∈ Icc 1 N, Real.log (x / d)) = Real.log (x ^ N / (N.factorial : ℝ)) ∧ _
  constructor
  · rw [Real.log_div (pow_pos hx N).ne' hf.ne', Real.log_pow]
    calc
      _ = ∑ d ∈ Icc 1 N, (Real.log x - Real.log d) := by
        apply sum_congr rfl
        intro d hd
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
        exact Real.log_div hx.ne' hdpos.ne'
      _ = _ := by
        change (∑ d ∈ Ioc 0 N, (Real.log x - Real.log d)) = _
        rw [sum_sub_distrib, sum_const]
        congr 1
        · simp
        · rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Real.log_prod]
          · rfl
          · intro d hd
            have h₁ := (mem_Ico.mp hd).1
            exact_mod_cast (show d ≠ 0 by omega)
  · exact (Real.log_le_log (div_pos (pow_pos hx N) hf)
      (Real.pow_div_factorial_le_exp x hx.le N)).trans_eq (Real.log_exp x)

/-- An integer cutoff in a progression factorial gives the bound log(x/d). -/
theorem log_nat_quotient_le {N d : ℕ} {x : ℝ} (hNx : (N : ℝ) ≤ x) (hd : d ∈ Icc 1 N) :
    Real.log (N / d : ℕ) ≤ Real.log (x / d) := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd₁
  apply Real.log_le_log
  · exact_mod_cast Nat.div_pos hd₂ hd₁
  · apply (le_div_iff₀ hdpos).mpr
    exact (show ((N / d : ℕ) : ℝ) * d ≤ N by exact_mod_cast Nat.div_mul_le_self N d).trans hNx

/-- The integer-cutoff specialization of the factorial estimate. -/
theorem sum_log_quotient_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, Real.log (N / d : ℕ) ≤ N := by
  have h := sum_log_real_quotient (x := (N : ℝ)) (by positivity)
  rw [Nat.floor_natCast] at h
  exact (((sum_le_sum fun d hd => log_nat_quotient_le (le_refl (N : ℝ)) hd).trans_eq h.1).trans h.2)

end Pollack
