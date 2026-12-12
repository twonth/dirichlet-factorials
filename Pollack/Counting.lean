module

public import Pollack.ChebyshevAP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace Pollack

open Filter Real

/-- Modulo one the sole residue class contains every prime. -/
theorem primeCount_mod_one (a : ZMod 1) (x : ℝ) :
    primeCount a x = Nat.primeCounting ⌊x⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  unfold primeCount
  congr 1
  ext p
  simp [Subsingleton.elim (p : ZMod 1) a]

/-- A uniform linear lower bound for the weighted count implies the claimed prime count. -/
theorem primeCount_lower_of_psiAP_lower {q : ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ZMod q, IsUnit a →
      c * N ≤ psiAP a N) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ a : ZMod q, IsUnit a →
      c * (x / Real.log x) ≤ primeCount a x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨c / 4, by positivity, eventually_atTop.1 ?_⟩
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def
    (show 0 < c / 4 by positivity)
  filter_upwards [hlog, eventually_ge_atTop (max 2 (N₀ : ℝ))] with x hs hx
  intro a ha
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  let N := ⌊x⌋₊
  have hN₀' : N₀ ≤ N := (Nat.le_floor_iff hx0).2 ((le_max_right _ _).trans hx)
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hnle : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hnmin : x / 2 ≤ N := by
    have := Nat.sub_one_lt_floor x
    dsimp [N]
    linarith
  have hcount : primeCount a (N : ℝ) = primeCount a x := by simp [primeCount, N]
  have hu := psiAP_le_primeCount a hN
  rw [hcount] at hu
  have hu' : psiAP a N ≤ (primeCount a x + √x) * Real.log x := by
    refine hu.trans (mul_le_mul ?_ ?_ (Real.log_natCast_nonneg _) (by positivity))
    · exact add_le_add le_rfl (Real.sqrt_le_sqrt hnle)
    · exact Real.log_le_log (by exact_mod_cast hN) hnle
  simp only [Real.norm_eq_abs, abs_of_nonneg hl.le, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have herr : √x * Real.log x ≤ c / 4 * x := by
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x), Real.sq_sqrt hx0,
      congrArg (fun y => (c / 4) * y) (Real.sq_sqrt hx0)]
  rw [← mul_div_assoc, div_le_iff₀ hl]
  nlinarith [hN₀ N hN₀' a ha, mul_le_mul_of_nonneg_left hnmin hc.le]

/-- An eventual lower bound by a positive multiple of x/log x forces infinitely many primes. -/
theorem infinite_of_primeCount_lower {q : ℕ} {a : ZMod q} {c x₀ : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, x₀ ≤ x → c * (x / Real.log x) ≤ primeCount a x) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p : ZMod q) = a} := by
  classical
  intro hfin
  set S := hfin.toFinset
  have hcard (x : ℝ) : primeCount a x ≤ S.card := by
    apply Finset.card_le_card
    intro p hp
    exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  have hlim := Real.isLittleO_log_id_atTop.def
    (show 0 < c / (S.card + 1 : ℝ) by positivity)
  obtain ⟨x, hx₀, hxpos, hxlog⟩ := ((eventually_ge_atTop x₀).and
    ((eventually_gt_atTop (1 : ℝ)).and hlim)).exists
  have hl := Real.log_pos hxpos
  have hx0 : 0 < x := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hl.le, id_eq, abs_of_nonneg hx0.le] at hxlog
  have hu := (h x hx₀).trans (show (primeCount a x : ℝ) ≤ S.card by exact_mod_cast hcard x)
  rw [← mul_div_assoc, div_le_iff₀ hl] at hu
  have hpos : 0 < (S.card : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hxlog
  nlinarith

end Pollack
