module

public import Mathlib.RingTheory.AdjoinRoot

public section

open Polynomial
namespace Pollack

/-- The integral polynomial quotient is finite free over ℤ and embeds as a
spanning subring of the rational quotient. When f is irreducible over ℚ,
these are the defining properties of an order in the resulting number field. -/
theorem integral_quotient_is_order {f : ℤ[X]} (hf : f.Monic) :
    let ι := Int.castRingHom ℚ
    let inclusion := AdjoinRoot.map ι f (f.map ι) (dvd_refl _)
    Module.Finite ℤ (AdjoinRoot f) ∧ Module.Free ℤ (AdjoinRoot f) ∧
      Function.Injective inclusion ∧ Submodule.span ℚ (Set.range inclusion) = ⊤ := by
  let ι := Int.castRingHom ℚ
  let inclusion := AdjoinRoot.map ι f (f.map ι) (dvd_refl _)
  refine ⟨hf.finite_adjoinRoot, Module.Free.of_basis (AdjoinRoot.powerBasisAux' hf), ?_, ?_⟩
  · apply (injective_iff_map_eq_zero inclusion).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    have hm : inclusion.comp (AdjoinRoot.mk f) =
        (AdjoinRoot.mk (f.map ι)).comp (mapRingHom ι) := by
      ext <;> simp [inclusion, AdjoinRoot.mk_X]
    have he : AdjoinRoot.mk (f.map ι) (a.map ι) = 0 :=
      (DFunLike.congr_fun hm a).symm.trans hx
    exact AdjoinRoot.mk_eq_zero.mpr ((map_dvd_map ι Int.cast_injective hf).mp
      (AdjoinRoot.mk_eq_zero.mp he))
  · let b := AdjoinRoot.powerBasis' (hf.map ι)
    apply top_unique
    rw [← b.basis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨AdjoinRoot.root f ^ (i : ℕ), ?_⟩
    rw [b.basis_eq_pow]
    simp [b, ι]

end Pollack
