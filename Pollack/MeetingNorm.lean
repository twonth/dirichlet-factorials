module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

public section
open Polynomial
namespace Pollack

/-- In the power basis, column j of multiplication by a is the remainder of
a times X^j on division by the monic defining polynomial. -/
private theorem multiplication_entry {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (a : R[X]) (i j : Fin f.natDegree) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.mk f a) i j =
      ((a * X ^ (j : ℕ)) %ₘ f).coeff (i : ℕ) := by
  have hb : (AdjoinRoot.powerBasisAux' hf) j = AdjoinRoot.root f ^ (j : ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

/-- Coefficient reduction or scalar extension commutes with the norm in a
monic polynomial quotient. -/
theorem norm_mk_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) (a : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk f a)) =
      Algebra.norm S (AdjoinRoot.mk (f.map φ) (a.map φ)) := by
  classical
  let e : Fin f.natDegree ≃ Fin (f.map φ).natDegree := finCongr (hf.natDegree_map φ).symm
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasisAux' hf),
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasisAux' (hf.map φ)), RingHom.map_det]
  rw [← Matrix.det_submatrix_equiv_self e
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' (hf.map φ)) (AdjoinRoot.mk _ (a.map φ)))]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
    multiplication_entry, ← coeff_map, map_modByMonic φ hf, Polynomial.map_mul,
    Polynomial.map_pow, map_X]
  rfl

private theorem isUnit_mk_iff {R : Type*} [CommRing R] (f a : R[X]) :
    IsUnit (AdjoinRoot.mk f a) ↔ IsCoprime f a := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ : AdjoinRoot.mk f a ∣ 1 := h.dvd
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective z
    have hdiv : f ∣ 1 - a*v := AdjoinRoot.mk_eq_mk.mp (by simpa using hz)
    obtain ⟨w, hw⟩ := hdiv
    refine ⟨w, v, ?_⟩
    linear_combination -hw
  · rintro ⟨u, v, h⟩
    have he := congrArg (AdjoinRoot.mk f) h
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at he
    exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk f v, by rw [mul_comm]; exact he.symm⟩

private theorem norm_zero_iff_nonunit {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] (x : A) : Algebra.norm K x = 0 ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    exact (hu.map (Algebra.norm K)).ne_zero hx
  · contrapose!
    intro hn
    let L := Algebra.lmul K A x
    have hk : LinearMap.ker L = ⊥ := by
      by_contra hk
      exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    obtain ⟨y, hy⟩ := L.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk) 1
    exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩

/-- The prime divides the integral norm exactly when the two reductions
have a common irreducible factor. -/
theorem meeting_iff_norm_dvd {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    ¬ IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p))) ↔
      (p : ℤ) ∣ Algebra.norm ℤ (AdjoinRoot.mk f a) := by
  let φ := Int.castRingHom (ZMod p)
  let : Module.Finite (ZMod p) (AdjoinRoot (f.map φ)) := (hf.map φ).finite_adjoinRoot
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ¬ IsCoprime (f.map φ) (a.map φ) ↔ φ (Algebra.norm ℤ (AdjoinRoot.mk f a)) = 0
  rw [norm_mk_map φ hf, norm_zero_iff_nonunit, isUnit_mk_iff]

/-- The integer norm is the norm of the same element in the rational
polynomial quotient. For irreducible f this is the number field norm. -/
theorem rational_norm_eq_integer_norm {f a : ℤ[X]} (hf : f.Monic) :
    Algebra.norm ℚ (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (a.map (Int.castRingHom ℚ))) =
      (Algebra.norm ℤ (AdjoinRoot.mk f a) : ℚ) :=
  (norm_mk_map (Int.castRingHom ℚ) hf a).symm

/-- The norm criterion in the manuscript's footnote. Divisibility means an
integer multiple, even though the rational norm takes values in ℚ. -/
theorem meeting_iff_field_norm_multiple {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    ¬ IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p))) ↔
      ∃ k : ℤ, Algebra.norm ℚ
        (AdjoinRoot.mk (f.map (Int.castRingHom ℚ)) (a.map (Int.castRingHom ℚ))) =
          (p : ℚ) * (k : ℚ) := by
  rw [meeting_iff_norm_dvd hf, rational_norm_eq_integer_norm hf]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by exact_mod_cast hk⟩

end Pollack
