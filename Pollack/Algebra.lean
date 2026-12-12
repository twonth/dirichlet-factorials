module

public import Pollack.PolynomialDefinitions
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

open Polynomial Finset
namespace Pollack

/-- The geometric sum in X^d vanishes at ζ when q = d k and d is a proper
divisor of q. The integral minimal polynomial of ζ therefore divides it. -/
private theorem minpoly_dvd_geometric_sum {ζ : ℂ} {q d k : ℕ} (hζ : IsPrimitiveRoot ζ q)
    (hq : 0 < q) (hd : 0 < d) (hlt : d < q) (hk : q = d * k) :
    minpoly ℤ ζ ∣ ∑ j ∈ range k, (X ^ d : ℤ[X]) ^ j := by
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hq)
  simp only [map_sum, map_pow, aeval_X]
  have hmul := geom_sum_mul (ζ ^ d) k
  rw [← pow_mul, ← hk, hζ.pow_eq_one, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd.ne' hlt))

/-- The proof only needs the minimal polynomial of a complex primitive root.
In the target field, each term of the geometric sum is one. -/
private theorem minpoly_root_order {ζ : ℂ} {q : ℕ} (hζ : IsPrimitiveRoot ζ q)
    {K : Type*} [Field K] [NeZero (q : K)] {a : K}
    (ha : ((minpoly ℤ ζ).map (Int.castRingHom K)).IsRoot a) : orderOf a = q := by
  have hq : 0 < q := NeZero.pos_of_neZero_natCast K
  have hdiv : minpoly ℤ ζ ∣ (X ^ q - 1 : ℤ[X]) :=
    minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hq) (by simp [hζ.pow_eq_one])
  have hpow := ha.dvd (Polynomial.map_dvd (Int.castRingHom K) hdiv)
  have hdvd := orderOf_dvd_of_pow_eq_one (show a ^ q = 1 by simpa [IsRoot, sub_eq_zero] using hpow)
  by_contra hne
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq hdvd) hne
  obtain ⟨k, hk⟩ := hdvd
  have hd : 0 < orderOf a := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hq
  have hsum := Polynomial.map_dvd (Int.castRingHom K) (minpoly_dvd_geometric_sum hζ hq hd hlt hk)
  have hroot := ha.dvd hsum
  have hk0 : (k : K) = 0 := by
    simpa [IsRoot, Polynomial.map_sum, Polynomial.eval_finsetSum, pow_orderOf_eq_one] using hroot
  exact NeZero.ne (q : K) (by rw [hk, Nat.cast_mul, hk0, mul_zero])

/-- The multiplicative order of a cyclotomic root away from the characteristic. -/
theorem cyclotomic_root_order {K : Type*} [Field K] {q : ℕ} [NeZero (q : K)]
    {a : K} (ha : (cyclotomic q K).IsRoot a) : orderOf a = q := by
  have hq : 0 < q := NeZero.pos_of_neZero_natCast K
  have hζ := Complex.isPrimitiveRoot_exp q hq.ne'
  apply minpoly_root_order hζ
  simpa only [← cyclotomic_eq_minpoly hζ hq, map_cyclotomic] using ha

private theorem prime_congruent_of_order {q p : ℕ} (hq : 0 < q) (hp : p.Prime)
    [Fact p.Prime] {a : ZMod p} (horder : orderOf a = q) : (p : ZMod q) = 1 := by
  have hpow : a ^ q = 1 := horder ▸ pow_orderOf_eq_one a
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, hq.ne'] at hpow
  have hd : q ∣ p - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one ha0
  have he : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp.one_le).2 hd).symm
  exact_mod_cast (ZMod.natCast_eq_natCast_iff p 1 q).2 he

/-- A root of the cyclotomic polynomial modulo a prime away from the modulus
forces that prime to be one modulo the modulus. -/
theorem cyclotomic_root_prime {q p : ℕ} (hq : 0 < q) (hpq : ¬ p ∣ q)
    (hp : RootPrime (cyclotomic q ℤ) p) : (p : ZMod q) = 1 := by
  obtain ⟨hprime, a, ha⟩ := hp
  let : Fact p.Prime := ⟨hprime⟩
  let : NeZero (q : ZMod p) := ⟨fun h ↦ hpq ((ZMod.natCast_eq_zero_iff q p).mp h)⟩
  rw [map_cyclotomic] at ha
  exact prime_congruent_of_order hq hprime (cyclotomic_root_order ha)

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

/-- The reciprocal divergence in the class of one follows from polynomial divergence by taking the minimal polynomial of a complex primitive root. -/
theorem oneClass_of_polynomial {q : ℕ} (hq : 0 < q)
    (hpoly : ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → LargeReciprocalSums (RootPrime f)) :
    LargeReciprocalSums (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = 1) := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hint := hζ.isIntegral hq
  apply largeReciprocalSums_remove (RootPrime (minpoly ℤ ζ)) _ q.divisors
  · rintro p ⟨hprime,a,ha⟩ hp
    let : Fact p.Prime := ⟨hprime⟩
    let : NeZero (q : ZMod p) := ⟨fun h ↦ hp (Nat.mem_divisors.mpr
      ⟨(ZMod.natCast_eq_zero_iff q p).mp h,hq.ne'⟩)⟩
    exact ⟨hprime, prime_congruent_of_order hq hprime (minpoly_root_order hζ ha)⟩
  · exact hpoly _ (minpoly.monic hint) (minpoly.natDegree_pos hint)

end Pollack
