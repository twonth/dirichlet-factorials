module

public import Pollack.PolynomialDefinitions
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

open Polynomial Finset
namespace Pollack

/-- If q = d k and d is a proper divisor, the geometric sum in X^d
vanishes at a complex primitive q-th root. Its minimal polynomial therefore
divides the sum over the integers. -/
private theorem cyclotomic_dvd_geometric_sum {q d k : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hlt : d < q) (hk : q = d * k) :
    cyclotomic q ℤ ∣ ∑ j ∈ range k, (X ^ d : ℤ[X]) ^ j := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  rw [cyclotomic_eq_minpoly hζ hq]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hq)
  simp only [map_sum, map_pow, aeval_X]
  have hmul := geom_sum_mul (ζ ^ d) k
  rw [← pow_mul, ← hk, hζ.pow_eq_one, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd.ne' hlt))

private theorem cyclotomic_root_pow {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : (cyclotomic q K).IsRoot a) : a ^ q = 1 := by
  have h := ha.dvd (cyclotomic.dvd_X_pow_sub_one q K)
  simpa [IsRoot, sub_eq_zero] using h

/-- The multiplicative order of a cyclotomic root away from the characteristic. -/
theorem cyclotomic_root_order {K : Type*} [Field K] {q : ℕ} [NeZero (q : K)]
    {a : K} (ha : (cyclotomic q K).IsRoot a) : orderOf a = q := by
  have hq : 0 < q := NeZero.pos_of_neZero_natCast K
  have hdvd := orderOf_dvd_of_pow_eq_one (cyclotomic_root_pow ha)
  by_contra hne
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq hdvd) hne
  obtain ⟨k, hk⟩ := hdvd
  have hd : 0 < orderOf a := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hq
  have hsum := Polynomial.map_dvd (Int.castRingHom K) (cyclotomic_dvd_geometric_sum hq hd hlt hk)
  have hdiv : cyclotomic q K ∣ ∑ j ∈ range k, (X ^ orderOf a : K[X]) ^ j := by
    simpa only [map_cyclotomic, Polynomial.map_sum, Polynomial.map_pow, map_X] using hsum
  have hroot := ha.dvd hdiv
  have hk0 : (k : K) = 0 := by
    simpa [IsRoot, Polynomial.eval_finsetSum, pow_orderOf_eq_one] using hroot
  exact NeZero.ne (q : K) (by rw [hk, Nat.cast_mul, hk0, mul_zero])

/-- A root of the cyclotomic polynomial modulo a prime away from the modulus
forces that prime to be one modulo the modulus. -/
theorem cyclotomic_root_prime {q p : ℕ} (hq : 0 < q) (hpq : ¬ p ∣ q)
    (hp : RootPrime (cyclotomic q ℤ) p) : (p : ZMod q) = 1 := by
  obtain ⟨hprime, a, ha⟩ := hp
  let : Fact p.Prime := ⟨hprime⟩
  let : NeZero (q : ZMod p) := ⟨fun h ↦ hpq ((ZMod.natCast_eq_zero_iff q p).mp h)⟩
  rw [map_cyclotomic] at ha
  have ha0 : a ≠ 0 := by
    intro h
    simpa [h, hq.ne'] using cyclotomic_root_pow ha
  have hd : q ∣ p - 1 := (cyclotomic_root_order ha) ▸ ZMod.orderOf_dvd_card_sub_one ha0
  have he : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hprime.one_le).2 hd).symm
  exact_mod_cast (ZMod.natCast_eq_natCast_iff p 1 q).2 he

/-- Discarding finitely many indices with total reciprocal mass bounded by
their sum preserves divergence. -/
theorem largeReciprocalSums_remove (P Q : ℕ → Prop) (E : Finset ℕ)
    (hPQ : ∀ p, P p → p ∉ E → Q p)
    (hP : LargeReciprocalSums P) : LargeReciprocalSums Q := by
  classical
  intro B
  obtain ⟨S, hS, hB⟩ := hP (B + ∑ p ∈ E, (p : ℝ)⁻¹)
  refine ⟨S \ E, fun p hp ↦ hPQ p (hS p (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2, ?_⟩
  have hpart : ∑ p ∈ S ∩ E, (p : ℝ)⁻¹ ≤ ∑ p ∈ E, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ by positivity)
  have hsum := sum_sdiff (f := fun p : ℕ ↦ (p : ℝ)⁻¹) (s₁ := S ∩ E) (s₂ := S) inter_subset_left
  have hset : S \ (S ∩ E) = S \ E := by ext; simp
  rw [hset] at hsum
  linarith

/-- The reciprocal divergence in the class of one follows from polynomial divergence by taking the cyclotomic polynomial. -/
theorem oneClass_of_polynomial {q : ℕ} (hq : 0 < q)
    (hpoly : ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → LargeReciprocalSums (RootPrime f)) :
    LargeReciprocalSums (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = 1) := by
  apply largeReciprocalSums_remove (RootPrime (cyclotomic q ℤ)) _ q.divisors
  · intro p hp h
    exact ⟨hp.1, cyclotomic_root_prime hq (fun hd ↦ h (Nat.mem_divisors.mpr ⟨hd, hq.ne'⟩)) hp⟩
  · apply hpoly _ (cyclotomic.monic _ _)
    simpa only [natDegree_cyclotomic] using Nat.totient_pos.mpr hq

end Pollack
