module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

open Finset
namespace Pollack
open Module

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [CommRing R]
variable (b : Basis ι ℤ R)

/-- Maximum absolute value of the coordinates in an integral basis. -/
@[expose] noncomputable def height (x : R) : ℕ := univ.sup fun i ↦ (b.equivFun x i).natAbs

omit [Nonempty ι] in
private theorem coord_le (x : R) (i : ι) : (b.equivFun x i).natAbs ≤ height b x :=
  le_sup (f := fun i ↦ (b.equivFun x i).natAbs) (mem_univ i)

theorem height_attained (x : R) : ∃ i, height b x = (b.equivFun x i).natAbs := by
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i ↦ (b.equivFun x i).natAbs)
  exact ⟨i, hi⟩

private theorem ht_add (x y : R) : height b (x+y) ≤ height b x + height b y := by
  obtain ⟨i, hi⟩ := height_attained b (x+y)
  rw [hi, map_add, Pi.add_apply]
  exact (Int.natAbs_add_le _ _).trans (add_le_add (coord_le b x i) (coord_le b y i))

private theorem ht_sub (x y : R) : height b (x-y) ≤ height b x + height b y := by
  obtain ⟨i, hi⟩ := height_attained b (x-y)
  rw [hi, map_sub, Pi.sub_apply]
  exact (Int.natAbs_sub_le _ _).trans (add_le_add (coord_le b x i) (coord_le b y i))

private theorem ht_smul (k : ℤ) (x : R) : height b (k • x) = k.natAbs * height b x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := height_attained b (k • x)
    rw [hi, map_smul, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (coord_le b x i)
  · obtain ⟨i, hi⟩ := height_attained b x
    have h := coord_le b (k • x) i
    simpa only [hi, map_smul, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] using h

private theorem ht_sum {α} (s : Finset α) (v : α → R) :
    height b (∑ i ∈ s, v i) ≤ ∑ i ∈ s, height b (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ht_add b _ _).trans (Nat.add_le_add_left ih _)

/-- The sum of the heights of all products of two basis elements. -/
@[expose] noncomputable def mulConstant : ℕ := ∑ i, ∑ j, height b (b i * b j)

/-- For the integral power basis this is precisely the manuscript's constant C(f). -/
theorem mulConstant_powerBasis {f : Polynomial ℤ} (hf : f.Monic) :
    let b := AdjoinRoot.powerBasisAux' hf
    mulConstant b = ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
      height b (AdjoinRoot.root f ^ ((i : ℕ) + (j : ℕ))) := by
  dsimp only
  have hb (i : Fin f.natDegree) : AdjoinRoot.powerBasisAux' hf i = AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  simp only [mulConstant, hb, pow_add]

/-- Height grows at most bilinearly under multiplication. -/
theorem height_mul (x y : R) : height b (x * y) ≤ mulConstant b * height b x * height b y := by
  have he : x * y = ∑ i, ∑ j, b.equivFun x i • b.equivFun y j • (b i * b j) := by
    conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
    rw [sum_comm]
    simp only [smul_smul, mul_comm]
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, height b (b.equivFun x i • b.equivFun y j • (b i * b j)) :=
      (ht_sum b _ _).trans (sum_le_sum fun i _ ↦ ht_sum b _ _)
    _ ≤ ∑ i, ∑ j, (height b x * height b y) * height b (b i * b j) := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      rw [ht_smul, ht_smul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (coord_le b x i) (coord_le b y j))
    _ = _ := by simp only [← mul_sum, mulConstant]; ring

omit [Nonempty ι] in
theorem height_pos {x : R} (hx : x ≠ 0) : 0 < height b x := by
  by_contra! h
  apply hx
  apply b.equivFun.injective
  ext i
  have hi := coord_le b x i
  have hzero : (b.equivFun x i).natAbs = 0 := by omega
  simpa only [map_zero, Pi.zero_apply] using Int.natAbs_eq_zero.mp hzero

/-- The sum defining C is positive whenever the basis is nonempty. -/
theorem mulConstant_pos : 0 < mulConstant b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra! h
  have hn := height_pos b (b.ne_zero i)
  have hm := height_mul b 1 (b i)
  simp only [one_mul, Nat.eq_zero_of_le_zero h, zero_mul] at hm
  omega

/-- Divide every coefficient by the same positive integer, rounding toward zero. -/
theorem divide_coordinates (K : ℕ) (hK : 0 < K) (x : R) :
    ∃ u v : R, x = (K : ℤ) • u + v ∧ K * height b u ≤ height b x ∧ height b v < K := by
  let u := b.equivFun.symm fun i ↦ (b.equivFun x i).tdiv K
  let v := b.equivFun.symm fun i ↦ (b.equivFun x i).tmod K
  have hu (i) : b.equivFun u i = (b.equivFun x i).tdiv K := by
    simp only [u, LinearEquiv.apply_symm_apply]
  have hv (i) : b.equivFun v i = (b.equivFun x i).tmod K := by
    simp only [v, LinearEquiv.apply_symm_apply]
  refine ⟨u, v, b.equivFun.injective (funext fun i ↦ ?_), ?_, ?_⟩
  · simp only [map_add, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul, hu, hv]
    rw [add_comm, Int.tmod_add_mul_tdiv]
  · obtain ⟨i, hi⟩ := height_attained b u
    rw [hi, hu, Int.natAbs_tdiv, Int.natAbs_natCast, Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (coord_le b x i)
  · obtain ⟨i, hi⟩ := height_attained b v
    rw [hi, hv, Int.natAbs_tmod, Int.natAbs_natCast]
    exact Nat.mod_lt _ hK

/-- Lemma 5(a). Every class modulo the translated box element has a short representative. -/
theorem short_representative {H : ℕ} (hH : 0 < H) {u : R} (hu : height b u < H) (x : R) :
    let K := 2 * mulConstant b * H
    let A : R := K + u
    ∃ y : R, A ∣ x - y ∧ height b y < 2 * K := by
  classical
  dsimp only
  let K := 2 * mulConstant b * H
  let A : R := K + u
  change ∃ y : R, A ∣ x - y ∧ height b y < 2 * K
  have hC := mulConstant_pos b
  have hK : 0 < K := by dsimp [K]; positivity
  let F := {y : R // A ∣ x-y}
  let : Nonempty F := ⟨⟨x, by simp⟩⟩
  let z := Function.argmin (fun y : F ↦ height b y.val)
  obtain ⟨w, v, hwv, hw, hv⟩ := divide_coordinates b K hK z.val
  have he : z.val - (v - u*w) = A*w := by
    calc
      _ = ((K : ℤ) • w + v) - (v - u*w) := congrArg (fun t ↦ t - (v - u*w)) hwv
      _ = _ := by simp only [A, zsmul_eq_mul, Int.cast_natCast]; ring
  have hd : A ∣ x - (v - u*w) := by
    rw [show x - (v-u*w) = (x-z.val) + (z.val-(v-u*w)) by ring, he]
    exact dvd_add z.property (dvd_mul_right _ _)
  have hmin : height b z.val ≤ height b (v-u*w) :=
    le_of_not_gt (Function.not_lt_argmin (fun y : F ↦ height b y.val) ⟨_, hd⟩)
  have hmul := height_mul b u w
  have hub : mulConstant b * height b u * height b w ≤ mulConstant b * H * height b w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu.le)
  have hh := ht_sub b v (u*w)
  have hhalf : 2 * (mulConstant b * H * height b w) ≤ height b z.val := by
    simpa only [K, Nat.mul_assoc] using hw
  exact ⟨z.val, z.property, by omega⟩

/-- Nonzero multiples of the box element cannot have small height. -/
theorem height_multiple {H : ℕ} {u : R} (hu : height b u < H) (w : R) :
    mulConstant b * H * height b w ≤ height b ((↑(2 * mulConstant b * H) + u) * w) := by
  let K := 2 * mulConstant b * H
  let A : R := ↑K + u
  have he : A*w-u*w = (K : ℤ) • w := by simp [A, add_mul, zsmul_eq_mul]
  have hh := ht_sub b (A*w) (u*w)
  rw [he, ht_smul, Int.natAbs_natCast] at hh
  have hu' : mulConstant b * height b u * height b w ≤ mulConstant b * H * height b w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu.le)
  have hmul := height_mul b u w
  change mulConstant b * H * height b w ≤ height b (A*w)
  rw [show K * height b w = 2 * (mulConstant b * H * height b w) by dsimp [K]; ring] at hh
  omega

omit [Nonempty ι] in
/-- A basis vector has a single nonzero coordinate, equal to one. -/
theorem height_basis (i : ι) : height b (b i) = 1 := by
  classical
  apply le_antisymm
  · exact Finset.sup_le fun j _ => by rw [b.equivFun_self]; split <;> decide
  · simpa [b.equivFun_self] using coord_le b (b i) i

/-- Every nonzero multiple of a box element has height at least H. -/
theorem box_not_dvd_of_small_height {H : ℕ} {u x : R} (hu : height b u < H)
    (hx : x ≠ 0) (hsmall : height b x < H) :
    ¬ ((↑(2 * mulConstant b * H) : R) + u) ∣ x := by
  let A : R := ↑(2 * mulConstant b * H) + u
  rintro ⟨w, hw⟩
  have hw0 : w ≠ 0 := fun h ↦ hx (by simpa [h] using hw)
  have h := height_multiple b hu w
  change mulConstant b * H * height b w ≤ height b (A * w) at h
  rw [← hw] at h
  have hH : H ≤ mulConstant b * H * height b w := by
    simpa only [one_mul, mul_one] using
      Nat.mul_le_mul (Nat.mul_le_mul_right H (show 1 ≤ mulConstant b from mulConstant_pos b))
        (show 1 ≤ height b w from height_pos b hw0)
  exact (hH.trans h).not_gt hsmall

/-- In any integral basis, a box element cannot divide a basis vector of height one. -/
theorem box_not_unit [Nontrivial R] {H : ℕ} (hH : 2 ≤ H) {u : R} (hu : height b u < H) :
    ¬ IsUnit ((↑(2 * mulConstant b * H) : R) + u) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact fun h => box_not_dvd_of_small_height b hu (b.ne_zero i) (by rwa [height_basis]) h.dvd

/-- The cardinality estimate behind the box sieve. Short representatives yield
a surjection from (4K) choices in each coordinate. -/
theorem quotient_size {H : ℕ} (hH : 0 < H) {u : R} (hu : height b u < H) :
    let K := 2 * mulConstant b * H
    let A : R := K + u
    let Q := R ⧸ Ideal.span {A}
    Finite Q ∧ Nat.card Q ≤ (4*K)^(Fintype.card ι) := by
  classical
  let K := 2 * mulConstant b * H
  let A : R := K + u
  let I := Ideal.span ({A} : Set R)
  let F (c : ι → Fin (4*K)) := Ideal.Quotient.mk I
    (b.equivFun.symm fun i ↦ (c i : ℤ) - 2 * (K : ℤ))
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy, hy'⟩ := short_representative b hH hu r
    have hc (i : ι) : (b.equivFun y i).natAbs < 2 * K := (coord_le b y i).trans_lt hy'
    have hbounds (i : ι) : 0 ≤ b.equivFun y i + 2 * (K : ℤ) ∧
        b.equivFun y i + 2 * (K : ℤ) < 4 * (K : ℤ) := by
      have := hc i
      have := Int.le_natAbs (a := b.equivFun y i)
      have hneg := Int.le_natAbs (a := -b.equivFun y i)
      rw [Int.natAbs_neg] at hneg
      omega
    let c (i : ι) : Fin (4*K) := ⟨(b.equivFun y i + 2 * (K : ℤ)).toNat, by
      have := hbounds i; omega⟩
    have he (i : ι) : (c i : ℤ) - 2 * (K : ℤ) = b.equivFun y i := by
      simp only [c, Int.toNat_of_nonneg (hbounds i).1]; omega
    refine ⟨c, ?_⟩
    simp only [F, he, LinearEquiv.symm_apply_apply]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)).symm
  refine ⟨Finite.of_surjective F hsurj, ?_⟩
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_surjective F hsurj

end Pollack







