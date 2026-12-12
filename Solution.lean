module

public import AuxiliarySolution
public import Pollack.PolynomialPrimes
public import Pollack.Reciprocals
public import Pollack.Counting
public import Pollack.Averaging

public section

namespace Pollack

/-- The constant and cutoff work for every reduced class modulo q. -/
theorem dirichlet (q : ℕ) (hq : 0 < q) :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ a : ZMod q, IsUnit a →
      c * (x / Real.log x) ≤ primeCount a x := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases h₁ : q = 1
  · subst q
    refine ⟨1 / 4, by norm_num, 8, fun x hx a _ => ?_⟩
    rw [primeCount_mod_one, show (1 / 4 : ℝ) * (x / Real.log x) = x / (4 * Real.log x) by ring]
    exact (primeCounting_bounds hx).1
  apply primeCount_lower_of_psiAP_lower
  apply psiAP_lower_of_comparison (oneClass_of_polynomial hq polynomial_root_divergence)
  intro P hP a b ha hb N
  exact siftedPsi_compare P a b N hP ha hb

theorem infinitely_many_primes (q : ℕ) (hq : 0 < q) (a : ZMod q) (ha : IsUnit a) :
    {p : ℕ | p.Prime ∧ (p : ZMod q) = a}.Infinite := by
  obtain ⟨c, hc, x₀, h⟩ := dirichlet q hq
  exact infinite_of_primeCount_lower hc (fun x hx => h x hx a ha)

theorem reciprocal_primes_one (q : ℕ) (hq : 0 < q) :
    LargeReciprocalSums (fun p : ℕ => p.Prime ∧ (p : ZMod q) = 1) := by
  exact oneClass_of_polynomial hq polynomial_root_divergence

theorem polynomial_root_primes (f : Polynomial ℤ) (hf : f.Monic) (hd : 0 < f.natDegree) :
    LargeReciprocalSums (RootPrime f) := by
  exact polynomial_root_divergence f hf hd

theorem reciprocal_primes (q : ℕ) (hq : 0 < q) (a : ZMod q) (ha : IsUnit a) :
    LargeReciprocalSums (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) := by
  obtain ⟨c, hc, x₀, h⟩ := dirichlet q hq
  exact reciprocal_divergence_of_primeCount_lower hc (fun x hx => h x hx a ha)

end Pollack


