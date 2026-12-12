module

public import Pollack.AlgebraHeight
public import Pollack.BezoutLift
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section
open Module Finset Polynomial
namespace Pollack

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [CommRing R]
variable (b : Basis ι ℤ R)

/-- A coefficient vector in the translated integral box. -/
@[expose] noncomputable def boxElement {H : ℕ} (c : ι → Fin H) : R :=
  ↑(2 * mulConstant b * H) + b.equivFun.symm (fun i ↦ (c i : ℤ))

private theorem box_coords_lt {H : ℕ} (c : ι → Fin H) :
    height b (b.equivFun.symm fun i ↦ (c i : ℤ)) < H := by
  obtain ⟨i, hi⟩ := height_attained b (b.equivFun.symm fun i ↦ (c i : ℤ))
  rw [hi, LinearEquiv.apply_symm_apply, Int.natAbs_natCast]
  exact (c i).isLt

omit [Nonempty ι] in
private theorem coords_diff {H : ℕ} (c d : ι → Fin H) (i : ι) :
    b.equivFun (boxElement b c - boxElement b d) i = (c i : ℤ) - (d i : ℤ) := by
  simp only [boxElement, add_sub_add_left_eq_sub, map_sub, Pi.sub_apply,
    LinearEquiv.apply_symm_apply]

/-- Box vectors represent distinct residue classes modulo any box element. -/
theorem box_injective_mod {H : ℕ} (a : ι → Fin H) :
    Function.Injective (fun c : ι → Fin H ↦ Ideal.Quotient.mk
      (Ideal.span {boxElement b a}) (boxElement b c)) := by
  intro c d hcd
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hcd)
  have hw0 : w = 0 := by
    by_contra hn
    have h := height_multiple b (box_coords_lt b a) w
    change mulConstant b * H * height b w ≤ height b (boxElement b a * w) at h
    rw [← hw] at h
    obtain ⟨i, hi⟩ := height_attained b (boxElement b c - boxElement b d)
    rw [hi, coords_diff] at h
    have h₁ := (c i).isLt
    have h₂ := (d i).isLt
    have hcabs : ((c i : ℤ) - (d i : ℤ)).natAbs < H := by omega
    have hp := height_pos b hn
    have hC : 1 ≤ mulConstant b := mulConstant_pos b
    have hlarge : H ≤ mulConstant b * H * height b w := by
      simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right H hC) (show 1 ≤ height b w from hp)
    omega
  have hzero : boxElement b c - boxElement b d = 0 := by simpa [hw0] using hw
  funext i
  apply Fin.ext
  have hv := congrArg (fun x ↦ b.equivFun x i) hzero
  rw [coords_diff, map_zero, Pi.zero_apply] at hv
  omega

/-- Lemma on large primes. For any surjection onto a finite residue ring,
the number of box elements that vanish there times the size of the ring
is bounded by the same constant times the volume of the box. -/
theorem box_fiber_bound {H : ℕ} (hH : 0 < H) {k : Type*} [CommRing k] [Finite k]
    (ρ : R →+* k) (hs : Function.Surjective ρ) :
    Nat.card {c : ι → Fin H // ρ (boxElement b c) = 0} * Nat.card k ≤
      (4 * (2 * mulConstant b * H)) ^ Fintype.card ι := by
  classical
  let Z := {c : ι → Fin H // ρ (boxElement b c) = 0}
  by_cases hZ : Nonempty Z
  · let a : Z := Classical.choice hZ
    let A := boxElement b a.val
    let I := Ideal.span ({A} : Set R)
    let q := Ideal.Quotient.mk I
    obtain ⟨hfin, hsize⟩ := quotient_size b hH (box_coords_lt b a.val)
    let : Finite (R ⧸ I) := hfin
    have hIA : I ≤ RingHom.ker ρ := (Ideal.span_singleton_le_iff_mem _).mpr a.property
    let φ := Ideal.Quotient.lift I ρ (fun _ hi ↦ hIA hi)
    have hf : Function.Surjective φ := Ideal.Quotient.lift_surjective_of_surjective _ _ hs
    let emb (z : Z) : φ.toAddMonoidHom.ker := ⟨q (boxElement b z.val), z.property⟩
    have hinj : Function.Injective emb := by
      intro x y h
      exact Subtype.ext ((box_injective_mod b a.val) (congrArg Subtype.val h))
    have hc := Nat.card_le_card_of_injective emb hinj
    calc
      _ ≤ Nat.card φ.toAddMonoidHom.ker * Nat.card k := Nat.mul_le_mul_right _ hc
      _ = Nat.card (R ⧸ I) := AddSubgroup.card_ker_mul_card_of_surjective hf
      _ ≤ _ := hsize
  · have : IsEmpty Z := not_nonempty_iff.mp hZ
    change Nat.card Z * _ ≤ _
    simp

/-- Some prime becomes a nonunit in a finite, nonzero ring. If a prime divisor
of the characteristic (m) were invertible, (m/p) would already annihilate
one, contrary to minimality of the characteristic. -/
private theorem exists_nonunit_prime (Q : Type*) [CommRing Q] [Finite Q] [Nontrivial Q] :
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : Q) := by
  obtain ⟨p, hp, n, hn⟩ := Nat.exists_prime_and_dvd (CharP.ringChar_ne_one (R := Q))
  refine ⟨p, hp, fun hu ↦ ?_⟩
  have hnpos : 0 < n := by
    have hm := CharP.ringChar_ne_zero_of_finite Q
    by_contra! h
    simp [show n = 0 by omega] at hn
    exact hm hn
  have he : (p : Q) * (n : Q) = (p : Q) * 0 := by
    rw [mul_zero, ← Nat.cast_mul, ← hn, ringChar.Nat.cast_ringChar]
  have hle := Nat.le_of_dvd hnpos (ringChar.dvd (hu.mul_right_inj.mp he))
  nlinarith [Nat.mul_le_mul_right n hp.two_le]

/-- Choose a prime divisor of the characteristic of the finite quotient by α.
The lifted Bézout identity would make that prime a unit in the quotient. -/
theorem exists_meeting_prime {f g : ℤ[X]} (hfinite : Finite
    (AdjoinRoot f ⧸ Ideal.span {AdjoinRoot.mk f g}))
    (hunit : ¬ IsUnit (AdjoinRoot.mk f g)) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsCoprime
      (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) := by
  classical
  let I := Ideal.span ({AdjoinRoot.mk f g} : Set (AdjoinRoot f))
  let Q := AdjoinRoot f ⧸ I
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (fun h ↦ hunit (Ideal.span_singleton_eq_top.mp h))
  obtain ⟨p, hp, hu⟩ := exists_nonunit_prime Q
  refine ⟨p, hp, fun h ↦ ?_⟩
  obtain ⟨s,w,he⟩ := bezout_at_adjoined_root h
  have hzero : Ideal.Quotient.mk I (AdjoinRoot.mk f g) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply hu
  apply isUnit_iff_dvd_one.mpr
  refine ⟨Ideal.Quotient.mk I (aeval (AdjoinRoot.root f) w), ?_⟩
  simpa only [map_one, map_add, map_mul, map_natCast, hzero, zero_mul, zero_add]
    using congrArg (Ideal.Quotient.mk I) he


/-- A polynomial representative of an element of the translated box. -/
@[expose] noncomputable def boxPolynomial {f : ℤ[X]} (hf : f.Monic) {H : ℕ}
    (c : Fin f.natDegree → Fin H) : ℤ[X] :=
  C ((2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H : ℕ) : ℤ) +
    ∑ i, C (c i : ℤ) * X ^ (i : ℕ)

theorem mk_boxPolynomial {f : ℤ[X]} (hf : f.Monic) {H : ℕ}
    (c : Fin f.natDegree → Fin H) :
    AdjoinRoot.mk f (boxPolynomial hf c) = boxElement (AdjoinRoot.powerBasisAux' hf) c := by
  have hb (i : Fin f.natDegree) : (AdjoinRoot.powerBasisAux' hf) i =
      AdjoinRoot.root f ^ (i : ℕ) := (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  simp [boxPolynomial, boxElement, Basis.equivFun_symm_apply, hb, zsmul_eq_mul]
  rw [map_ofNat (AdjoinRoot.mk f) 2]

/-- Every translated box polynomial meets the defining polynomial at some prime. -/
theorem box_meets {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) {H : ℕ}
    (hH : 2 ≤ H) (c : Fin f.natDegree → Fin H) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsCoprime (f.map (Int.castRingHom (ZMod p)))
      ((boxPolynomial hf c).map (Int.castRingHom (ZMod p))) := by
  let : Nonempty (Fin f.natDegree) := ⟨⟨0, hdeg⟩⟩
  let : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).2
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  let b := AdjoinRoot.powerBasisAux' hf
  have hu := box_coords_lt b c
  apply exists_meeting_prime
  · rw [mk_boxPolynomial]
    exact (quotient_size b (by omega) hu).1
  · rw [mk_boxPolynomial]
    -- In the power basis, 1 is θ⁰ and has height 1 < H.
    let i : Fin f.natDegree := ⟨0, hdeg⟩
    have hb : b i = 1 := ((AdjoinRoot.powerBasis' hf).basis_eq_pow i).trans (pow_zero _)
    have hshort : height b (1 : AdjoinRoot f) < H := by rwa [← hb, height_basis]
    exact fun h => box_not_dvd_of_small_height b hu one_ne_zero hshort h.dvd

private theorem reduction_mk {p : ℕ} {f : ℤ[X]} {g : (ZMod p)[X]}
    (hg : g ∣ f.map (Int.castRingHom _)) (v : ℤ[X]) :
    AdjoinRoot.map (Int.castRingHom _) f g hg (AdjoinRoot.mk f v) =
      AdjoinRoot.mk g (v.map (Int.castRingHom _)) := by
  have he : (AdjoinRoot.map (Int.castRingHom _) f g hg).comp (AdjoinRoot.mk f) =
      (AdjoinRoot.mk g).comp (mapRingHom (Int.castRingHom _)) := by
    ext <;> simp [AdjoinRoot.mk_X]
  exact DFunLike.congr_fun he v

/-- The box lemma for a monic factor (g) of the reduced polynomial. The
integer form of the estimate avoids division and applies to every prime. -/
theorem box_factor_bound {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) {H : ℕ}
    (hH : 0 < H) {p : ℕ} (hp : p.Prime) {g : (ZMod p)[X]} (hg : g.Monic)
    (hdiv : g ∣ f.map (Int.castRingHom _)) :
    Nat.card {c : Fin f.natDegree → Fin H // g ∣ (boxPolynomial hf c).map (Int.castRingHom _)} *
        p ^ g.natDegree ≤ (4 * (2 * mulConstant (AdjoinRoot.powerBasisAux' hf) * H))^f.natDegree := by
  classical
  let b := AdjoinRoot.powerBasisAux' hf
  let ρ := AdjoinRoot.map (Int.castRingHom _) f g hdiv
  let : Nonempty (Fin f.natDegree) := ⟨⟨0, hdeg⟩⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let e := (AdjoinRoot.powerBasisAux' hg).equivFun
  let : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ e.toEquiv.symm
  have hcard : Nat.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  have hsurj : Function.Surjective ρ := by
    intro x
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨u, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective v
    exact ⟨_, reduction_mk hdiv u⟩
  have hiff (c : Fin f.natDegree → Fin H) : ρ (boxElement b c) = 0 ↔
      g ∣ (boxPolynomial hf c).map (Int.castRingHom _) := by
    change AdjoinRoot.map _ _ _ _ (boxElement (AdjoinRoot.powerBasisAux' hf) c) = 0 ↔ _
    rw [← mk_boxPolynomial, reduction_mk, AdjoinRoot.mk_eq_zero]
  have hc := box_fiber_bound b hH ρ hsurj
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), hcard, Fintype.card_fin] at hc
  exact hc

/-- A meeting prime supplies an irreducible factor dividing both reductions. -/
theorem box_meets_factor {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {H : ℕ} (hH : 2 ≤ H) (c : Fin f.natDegree → Fin H) :
    ∃ (p : ℕ) (hp : Fact p.Prime), letI := hp;
      ∃ g ∈ (UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p)))).toFinset,
        g ∣ (boxPolynomial hf c).map (Int.castRingHom (ZMod p)) := by
  classical
  obtain ⟨p, hp, hbad⟩ := box_meets hf hdeg hH c
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ‹Fact p.Prime›, ?_⟩
  by_contra! hn
  have hmon := hf.map (Int.castRingHom (ZMod p))
  apply hbad
  apply isCoprime_of_irreducible_dvd (fun h ↦ hmon.ne_zero h.1)
  intro z hz hzf hzg
  obtain ⟨g, hg, hzg'⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
    hmon.ne_zero hz hzf
  exact hn g (Multiset.mem_toFinset.mpr hg) (hzg'.symm.dvd.trans hzg)

end Pollack







