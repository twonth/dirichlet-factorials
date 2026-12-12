module

public import Pollack.Definitions
public import Pollack.Chebyshev

@[expose] public section

namespace Pollack

open Finset Real
open ArithmeticFunction hiding log
open scoped Nat.Prime

/-- The powers of any one prime up to N contribute at most log N.
Group the powers among the divisors of the largest such power. -/
private theorem restricted_mangoldt_le {N : ℕ} (hN : 0 < N)
    (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (cover : ∀ p k : ℕ, p.Prime → 0 < k → p ^ k ≤ N → P (p ^ k) → p ∈ S) :
    (∑ n ∈ Icc 1 N, if P n then vonMangoldt n else 0) ≤ S.card * Real.log N := by
  classical
  let power (p : ℕ) := p ^ p.log N
  have nonzero (p : ℕ) (hp : p ∈ S) : power p ≠ 0 :=
    pow_ne_zero _ (hS p hp).ne_zero
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ S, if n ∣ power p then vonMangoldt n else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hP : P n
      · rw [ite_eq_left hP]
        by_cases hv : vonMangoldt n = 0
        · simp [hv]
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
        have hkN := (mem_Icc.mp hn).2
        have hdiv : p ^ k ∣ power p :=
          pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hkN)
        simpa [hdiv] using single_le_sum (f := fun r => if p ^ k ∣ power r then
          vonMangoldt (p ^ k) else 0) (fun p _ => by split <;> positivity)
          (cover p k hp hk hkN hP)
      · rw [ite_eq_right hP]
        exact sum_nonneg fun _ _ => by split <;> positivity
    _ = ∑ p ∈ S, ∑ n ∈ (Icc 1 N).filter (· ∣ power p), vonMangoldt n := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ S, Real.log (power p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← vonMangoldt_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, nonzero p hp⟩
      · simp
    _ ≤ ∑ p ∈ S, Real.log N := by
      refine sum_le_sum fun p hp => Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (nonzero p hp)) ?_
      exact_mod_cast Nat.pow_log_le_self p hN.ne'
    _ = _ := by simp

/-- The discarded powers of the prime factors of the modulus contribute at most ω(q) log N. -/
theorem noncoprime_mangoldt_le {q N : ℕ} (hq : 0 < q) (hN : 0 < N) :
    (∑ n ∈ Icc 1 N, if ¬ n.Coprime q then vonMangoldt n else 0) ≤
      q.primeFactors.card * Real.log N := by
  apply restricted_mangoldt_le hN _ q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro p k hp hk _ hbad
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hq.ne'⟩
  by_contra h
  exact hbad ((hp.coprime_iff_not_dvd.mpr h).pow_left _)

/-- The base of a proper prime power counted by ψ is at most √N. -/
theorem psiAP_le_primeCount {q N : ℕ} (a : ZMod q) (hN : 0 < N) :
    psiAP a N ≤ (primeCount a N + √(N : ℝ)) * Real.log N := by
  classical
  let A := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)
  let B := (Icc 1 (Nat.sqrt N)).filter Nat.Prime
  have hA : A.card = primeCount a N := by simp [A, primeCount]
  have hB : (B.card : ℝ) ≤ √(N : ℝ) := by
    have hc : B.card ≤ Nat.sqrt N := by
      simpa using card_filter_le (s := Icc 1 (Nat.sqrt N)) (p := Nat.Prime)
    apply (show (B.card : ℝ) ≤ (Nat.sqrt N : ℕ) by exact_mod_cast hc).trans
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hcover (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hpk : p ^ k ≤ N)
      (hres : ((p ^ k : ℕ) : ZMod q) = a) : p ∈ A ∪ B := by
    by_cases h : k = 1
    · subst k
      simp only [pow_one] at hpk hres
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpk⟩, hp, hres⟩)
    · have hk2 : 2 ≤ k := by omega
      have hs : p * p ≤ N := by
        rw [← sq]
        exact (Nat.pow_le_pow_right hp.pos hk2).trans hpk
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, Nat.le_sqrt.mpr hs⟩, hp⟩)
  refine (restricted_mangoldt_le hN (fun n => (n : ZMod q) = a) (A ∪ B) ?_ hcover).trans ?_
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).2.1
    · exact (mem_filter.mp h).2
  · apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    calc ((A ∪ B).card : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := by exact_mod_cast card_union_le A B
      _ ≤ _ := by rw [Nat.cast_add, hA]; linarith

end Pollack
