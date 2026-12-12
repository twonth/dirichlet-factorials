module

public import Pollack.Definitions
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

public section

namespace Pollack

open Finset

theorem psiAP_nonneg {q : ℕ} (a : ZMod q) (N : ℕ) : 0 ≤ psiAP a N := by
  unfold psiAP
  exact sum_nonneg fun n _ => by split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem psiAP_mono {q : ℕ} (a : ZMod q) : Monotone (psiAP a) := by
  intro m n h
  unfold psiAP
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    fun i _ _ => by split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

/-- Finite Euler products make the reciprocals of P-factored integers summable. -/
theorem factored_reciprocals_summable (P : Finset ℕ) :
    Summable (fun s : Nat.factoredNumbers P => ((s : ℕ) : ℝ)⁻¹) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have h {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric h P).2.summable

private theorem factored_tail (P : Finset ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ T : Finset ℕ, (∀ s ∈ T, M < s ∧ s ∈ Nat.factoredNumbers P) →
      ∑ s ∈ T, (s : ℝ)⁻¹ ≤ 1 / 6 := by
  classical
  let f : ℕ → ℝ := (Nat.factoredNumbers P).indicator (fun s : ℕ => (s : ℝ)⁻¹)
  have hf : Summable f := (summable_subtype_iff_indicator).mp (factored_reciprocals_summable P)
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hf (1 / 6) (by norm_num)
  refine ⟨S.sup id + 1, by omega, fun T hT => ?_⟩
  have hd : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro s hs hss
    have h₁ : s ≤ S.sup id := le_sup (f := id) hss
    have h₂ := (hT s hs).1
    omega
  have he : ∑ s ∈ T, f s = ∑ s ∈ T, (s : ℝ)⁻¹ :=
    sum_congr rfl fun s hs => Set.indicator_of_mem (hT s hs).2 _
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, he] using (hS T hd).le)

/-- Splitting at M bounds the finitely many small dilates by ψₐ(N), and the
remaining dilates by their reciprocal tail. The cutoff works for every class. -/
theorem siftedPsi_truncate (P : Finset ℕ) {q : ℕ}
    (upper : ∀ (a : ZMod q) (n : ℕ), psiAP a n ≤ 3 * n) :
    ∃ M : ℕ, 0 < M ∧ ∀ (a : ZMod q) (N : ℕ),
      siftedPsi P a N ≤ M * psiAP a N + N / 2 := by
  classical
  obtain ⟨M, hM, htail⟩ := factored_tail P
  refine ⟨M, hM, fun a N => ?_⟩
  let D := (Icc 1 N).filter (· ∈ Nat.factoredNumbers P)
  let T := D.filter (fun s => ¬ s ≤ M)
  have hT (s) (hs : s ∈ T) : M < s ∧ s ∈ Nat.factoredNumbers P :=
    ⟨lt_of_not_ge (mem_filter.mp hs).2, (mem_filter.mp (mem_filter.mp hs).1).2⟩
  have head : (∑ s ∈ D.filter (· ≤ M), psiAP a (N / s)) ≤ M * psiAP a N := by
    calc
      _ ≤ ∑ s ∈ D.filter (· ≤ M), psiAP a N :=
        sum_le_sum fun s _ => psiAP_mono a (Nat.div_le_self N s)
      _ ≤ ∑ _s ∈ Icc 1 M, psiAP a N := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => psiAP_nonneg ..)
        intro s hs
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).1).1).1,
          (mem_filter.mp hs).2⟩
      _ = _ := by simp [Nat.card_Icc]
  have tail : (∑ s ∈ T, psiAP a (N / s)) ≤ (N : ℝ) / 2 := by
    calc
      _ ≤ ∑ s ∈ T, (3 * (N : ℝ)) * (s : ℝ)⁻¹ := by
        apply sum_le_sum
        intro s hs
        have hs' : 0 < (s : ℝ) := by exact_mod_cast (hM.trans (hT s hs).1)
        have hdiv : ((N / s : ℕ) : ℝ) ≤ N / (s : ℝ) :=
          (le_div_iff₀ hs').mpr (by exact_mod_cast Nat.div_mul_le_self N s)
        calc
          _ ≤ 3 * ((N / s : ℕ) : ℝ) := upper a _
          _ ≤ 3 * ((N : ℝ) / s) := by gcongr
          _ = _ := by ring
      _ = (3 * (N : ℝ)) * ∑ s ∈ T, (s : ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ (3 * (N : ℝ)) * (1 / 6) := by gcongr; exact htail T hT
      _ = _ := by ring
  exact (sum_filter_add_sum_filter_not D (· ≤ M) _).symm.le.trans (add_le_add head tail)

end Pollack
