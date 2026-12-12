module

public import Pollack.LocalFactors
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PrincipalIdealDomain

public section
open Polynomial UniqueFactorizationMonoid
namespace Pollack

/-- The image of a(θ) in the quotient by g vanishes exactly when g divides
the reduction of a. For irreducible g this quotient is the residue field k_g. -/
theorem zero_in_factor_iff_dvd {p : ℕ} {f a : ℤ[X]} {g : (ZMod p)[X]}
    (hd : g ∣ f.map (Int.castRingHom (ZMod p))) :
    AdjoinRoot.map (Int.castRingHom _) f g hd (AdjoinRoot.mk f a) = 0 ↔
      g ∣ a.map (Int.castRingHom (ZMod p)) := by
  have he : (AdjoinRoot.map (Int.castRingHom _) f g hd).comp (AdjoinRoot.mk f) =
      (AdjoinRoot.mk g).comp (mapRingHom (Int.castRingHom _)) := by
    ext <;> simp [AdjoinRoot.mk_X]
  change ((AdjoinRoot.map _ f g hd).comp (AdjoinRoot.mk f)) a = 0 ↔ _
  rw [he]
  exact AdjoinRoot.mk_eq_zero

/-- Meeting modulo p is equivalent to vanishing in at least one residue field
k_g, indexed by the distinct monic irreducible factors of the reduction of f. -/
theorem meeting_iff_zero_in_factor {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    ¬ IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p))) ↔
      ∃ (g : (ZMod p)[X]) (hg : g ∈ localFactors f p),
        AdjoinRoot.map (Int.castRingHom _) f g ((mem_localFactors hf).mp hg).2.2
          (AdjoinRoot.mk f a) = 0 := by
  classical
  constructor
  · intro hbad
    by_contra! hn
    have hmon := hf.map (Int.castRingHom (ZMod p))
    apply hbad
    apply isCoprime_of_irreducible_dvd (fun h ↦ hmon.ne_zero h.1)
    intro z hz hzf hza
    obtain ⟨g, hg, hz'⟩ := exists_mem_normalizedFactors_of_dvd hmon.ne_zero hz hzf
    have hg' : g ∈ localFactors f p := Multiset.mem_toFinset.mpr hg
    exact hn g hg' ((zero_in_factor_iff_dvd _).mpr (hz'.symm.dvd.trans hza))
  · rintro ⟨g,hg,hzero⟩ hcp
    obtain ⟨hirr, _, hgf⟩ := (mem_localFactors hf).mp hg
    exact hirr.not_isUnit (hcp.isUnit_of_dvd' hgf ((zero_in_factor_iff_dvd hgf).mp hzero))

/-- The same field criterion with the irreducible factor written out explicitly. -/
theorem meeting_iff_residue_zero {f a : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime] :
    ¬ IsCoprime (f.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p))) ↔
      ∃ g : (ZMod p)[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom _) ∧
        AdjoinRoot.mk g (a.map (Int.castRingHom _)) = 0 := by
  rw [meeting_iff_zero_in_factor hf]
  constructor
  · rintro ⟨g,hg,hzero⟩
    obtain ⟨hi, hm, hd⟩ := (mem_localFactors hf).mp hg
    exact ⟨g,hm,hi,hd,AdjoinRoot.mk_eq_zero.mpr ((zero_in_factor_iff_dvd hd).mp hzero)⟩
  · rintro ⟨g,hm,hi,hd,hzero⟩
    exact ⟨g,(mem_localFactors hf).mpr ⟨hi,hm,hd⟩,
      (zero_in_factor_iff_dvd hd).mpr (AdjoinRoot.mk_eq_zero.mp hzero)⟩

end Pollack
