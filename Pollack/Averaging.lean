module

public import Pollack.Truncation
public import Pollack.ChebyshevAP
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

public section

namespace Pollack

open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable def reduced (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical exact univ.filter IsUnit

private theorem mem_reduced {q : ℕ} [NeZero q] {a : ZMod q} :
    a ∈ reduced q ↔ IsUnit a := by classical simp [reduced]

private theorem card_reduced (q : ℕ) [NeZero q] : (reduced q).card = q.totient := by
  classical
  let e : ↥(reduced q) ≃ (ZMod q)ˣ := {
    toFun := fun a => (mem_reduced.mp a.property).unit
    invFun := fun u => ⟨(u : ZMod q), mem_reduced.mpr u.isUnit⟩
    left_inv := fun a => Subtype.ext (mem_reduced.mp a.property).unit_spec
    right_inv := fun u => Units.ext u.isUnit.unit_spec }
  simpa using (Fintype.card_congr e).trans (ZMod.card_units_eq_totient q)

/-- At the real cutoff y the sum over reduced classes misses just the powers
of primes dividing q. Each such prime costs at most log y. -/
private theorem reduced_mass {q : ℕ} [NeZero q] :
    ∀ᶠ y : ℝ in atTop, y / 5 ≤ ∑ a ∈ reduced q, psiAP a ⌊y⌋₊ := by
  classical
  let w : ℝ := q.primeFactors.card
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (20 * (w + 1)) by positivity)
  filter_upwards [hsmall, eventually_ge_atTop 8] with y hsmall hy
  have hy0 : 0 ≤ y := by linarith
  have hN : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hmass : (∑ a ∈ reduced q, psiAP a ⌊y⌋₊) +
      (∑ n ∈ Icc 1 ⌊y⌋₊, if ¬ n.Coprime q then vonMangoldt n else 0) = Chebyshev.psi y := by
    simp only [psiAP]
    rw [sum_comm, ← sum_add_distrib]
    change _ = ∑ n ∈ Icc 1 ⌊y⌋₊, vonMangoldt n
    apply sum_congr rfl
    intro n _
    classical
    simp only [sum_ite_eq, mem_reduced, ZMod.isUnit_iff_coprime]
    split_ifs <;> simp_all
  have hc := noncoprime_mangoldt_le (q := q) (NeZero.pos q) hN
  have hlow := psi_lower hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog, abs_of_nonneg hy0] at hsmall
  have h := (le_div_iff₀ (by positivity : 0 < 20 * (w + 1))).mp
    (show Real.log y ≤ y / (20 * (w + 1)) by simpa [div_eq_mul_inv, mul_comm] using hsmall)
  change _ ≤ w * Real.log ⌊y⌋₊ at hc
  have hcost := hc.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le hy0)) hw)
  linarith

private theorem psiAP_upper {q : ℕ} (a : ZMod q) (N : ℕ) :
    psiAP a N ≤ 3 * N := by
  apply le_trans _ (psi_upper (x := (N : ℝ)) (by positivity))
  change (∑ n ∈ Icc 1 N, _) ≤ ∑ n ∈ Icc 1 ⌊(N : ℝ)⌋₊, vonMangoldt n
  rw [Nat.floor_natCast]
  exact sum_le_sum fun _ _ => by split <;> simp [vonMangoldt_nonneg]

/-- The elementary passage from divergence in the class of one and comparison of
the sifted sums to a uniform lower bound for the restricted Chebyshev functions. -/
theorem psiAP_lower_of_comparison {q : ℕ} [NeZero q]
    (diverges : ∀ B : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1) ∧ B < ∑ p ∈ P, (p : ℝ)⁻¹)
    (compare : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ZMod q) = 1) →
      ∀ a b : ZMod q, IsUnit a → IsUnit b → ∀ N : ℕ,
        |siftedPsi P a N - siftedPsi P b N| ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ a : ZMod q, IsUnit a → c * N ≤ psiAP a N := by
  classical
  let R := reduced q
  obtain ⟨P, hP, hlarge⟩ := diverges (10 * (q.totient : ℝ))
  rw [← card_reduced q] at hlarge
  change 10 * (R.card : ℝ) < _ at hlarge
  obtain ⟨M, hM, trunc⟩ := siftedPsi_truncate P (@psiAP_upper q)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (reduced_mass (q := q))
  obtain ⟨L, hL⟩ := exists_nat_ge Y
  filter_upwards [eventually_ge_atTop ((L + 1) * (P.sup id + 1)),
    eventually_ge_atTop 1] with N hN hNpos
  have cut (p) (hp : p ∈ P) : L + 1 ≤ N / p := by
    have hle : p ≤ P.sup id := le_sup (f := id) hp
    exact (Nat.le_div_iff_mul_le (hP p hp).1.pos).mpr
      ((Nat.mul_le_mul_left _ (by omega : p ≤ P.sup id + 1)).trans hN)
  have part (p) (hp : p ∈ P) :
      ((N : ℝ) / 5) * (p : ℝ)⁻¹ ≤ ∑ b ∈ R, psiAP b (N / p) := by
    have hLp : L * p ≤ N := (Nat.le_div_iff_mul_le (hP p hp).1.pos).mp
      (Nat.le_trans (Nat.le_succ _) (cut p hp))
    have hy : Y ≤ (N : ℝ) / p := hL.trans
      ((le_div_iff₀ (by exact_mod_cast (hP p hp).1.pos)).mpr (by exact_mod_cast hLp))
    have hm := hY ((N : ℝ) / p) hy
    rw [Nat.floor_div_eq_div] at hm
    calc _ = ((N : ℝ) / p) / 5 := by ring
         _ ≤ _ := hm
  have subsetP : P ⊆ (Icc 1 N).filter (· ∈ Nat.factoredNumbers P) := by
    intro p hp
    have hprime := (hP p hp).1
    have hpN := (Nat.le_div_iff_mul_le hprime.pos).mp
      (show 1 ≤ N / p by have := cut p hp; omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, by simpa using hpN⟩,
      Nat.mem_factoredNumbers_of_primeFactors_subset hprime.ne_zero (by simpa [hprime] using hp)⟩
  have avg : (2 * (N : ℝ)) * R.card < ∑ b ∈ R, siftedPsi P b N := calc
    _ < ((N : ℝ) / 5) * ∑ p ∈ P, (p : ℝ)⁻¹ := by
      have h := mul_lt_mul_of_pos_left hlarge (show 0 < (N : ℝ) / 5 by positivity)
      linarith
    _ ≤ ∑ p ∈ P, ∑ b ∈ R, psiAP b (N / p) := by
      rw [mul_sum]; exact sum_le_sum part
    _ ≤ ∑ b ∈ R, siftedPsi P b N := by
      rw [sum_comm]
      exact sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg subsetP
        fun s _ _ => psiAP_nonneg b (N / s)
  intro a ha
  have hE : (N : ℝ) < siftedPsi P a N := by
    by_contra! hh
    apply avg.not_ge
    calc
      _ ≤ ∑ _b ∈ R, (2 * (N : ℝ)) := by
        apply sum_le_sum
        intro b hb
        have h := (abs_le.mp (compare P hP b a (mem_reduced.mp hb) ha N)).2
        linarith
      _ = _ := by simp [mul_comm]
  have ht := trunc a N
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * (M : ℝ))]
  linarith

end Pollack


