module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace Pollack

open Finset

/-- A complete set of coefficient representatives modulo the product of the
selected primes has this side length in each coordinate. -/
def boxSide (S : Finset ℕ) : ℕ := ∏ p : S, (p : ℕ)

theorem dvd_boxSide {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : p ∣ boxSide S :=
  dvd_prod_of_mem (fun i : S => (i : ℕ)) (mem_univ ⟨p, hp⟩)

theorem boxSide_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < boxSide S :=
  prod_pos fun p _ => (hS p p.property).pos

private noncomputable def residues {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Fin (boxSide S) ≃ ((p : S) → ZMod p.val) := by
  let H := boxSide S
  letI : NeZero H := ⟨(boxSide_pos hS).ne'⟩
  let e : Fin H ≃ ZMod H :=
    { toFun := fun j => (j.val : ZMod H)
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun x => by simp }
  exact e.trans (ZMod.prodEquivPi (fun p : S => p.val) (by
    intro p r hpr
    exact (hS p p.property).coprime_iff_not_dvd.mpr fun hd =>
      hpr (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hS p p.property) (hS r r.property)).mp hd)))).toEquiv

private theorem residues_apply {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (c : Fin (boxSide S)) (p : S) : residues hS c p = (c.val : ZMod p.val) := by
  have hpair : Pairwise (fun p r : S => Nat.Coprime p.val r.val) := by
    intro p r hpr
    exact (hS p p.property).coprime_iff_not_dvd.mpr fun hd =>
      hpr (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hS p p.property) (hS r r.property)).mp hd))
  exact congrFun (map_natCast (ZMod.prodEquivPi (fun r : S => r.val) hpair) c.val) p

/-- Chinese remainder count for arbitrary local conditions on the h coefficients.
The right side counts the independent choices of a good vector modulo each p. -/
theorem box_crt_card {h : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (G : (p : S) → Finset (Fin h → ZMod p.val)) :
    Nat.card {c : Fin h → Fin (boxSide S) //
      ∀ p : S, (fun i => ((c i).val : ZMod p.val)) ∈ G p} = ∏ p : S, (G p).card := by
  classical
  let e : (Fin h → Fin (boxSide S)) ≃ ((p : S) → Fin h → ZMod p.val) :=
    (Equiv.piCongrRight fun _ => residues hS).trans (Equiv.piComm _)
  have he (c : Fin h → Fin (boxSide S)) (p : S) :
      e c p = fun i => ((c i).val : ZMod p.val) := by
    funext i
    exact residues_apply hS (c i) p
  let iso := e.subtypeEquiv (q := fun a => ∀ p, a p ∈ G p)
    (p := fun c => ∀ p : S, (fun i => ((c i).val : ZMod p.val)) ∈ G p) (by
      intro c; simp only [he])
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi] using
    Nat.card_congr (iso.trans Equiv.subtypePiEquivPi)

end Pollack




