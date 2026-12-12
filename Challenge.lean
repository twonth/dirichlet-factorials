module

public import AuxiliaryChallenge
public import Pollack.PolynomialDefinitions

public section

namespace Pollack

/-- The constant and cutoff work for every reduced class modulo q. -/
theorem dirichlet (q : ℕ) (hq : 0 < q) :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ a : ZMod q, IsUnit a →
      c * (x / Real.log x) ≤ primeCount a x := by
  sorry

theorem infinitely_many_primes (q : ℕ) (hq : 0 < q) (a : ZMod q) (ha : IsUnit a) :
    {p : ℕ | p.Prime ∧ (p : ZMod q) = a}.Infinite := by
  sorry

theorem reciprocal_primes_one (q : ℕ) (hq : 0 < q) :
    LargeReciprocalSums (fun p : ℕ => p.Prime ∧ (p : ZMod q) = 1) := by
  sorry

theorem polynomial_root_primes (f : Polynomial ℤ) (hf : f.Monic) (hd : 0 < f.natDegree) :
    LargeReciprocalSums (RootPrime f) := by
  sorry

theorem reciprocal_primes (q : ℕ) (hq : 0 < q) (a : ZMod q) (ha : IsUnit a) :
    LargeReciprocalSums (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) := by
  sorry

end Pollack

