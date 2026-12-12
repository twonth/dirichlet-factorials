module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

public section
open Polynomial Finset
namespace Pollack

/-- A prime at which the reduction of the integer polynomial has a root. -/
@[expose] def RootPrime (f : ℤ[X]) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a : ZMod p, (f.map (Int.castRingHom _)).IsRoot a

/-- The positive reciprocal series on a set diverges precisely when its finite
partial sums are unbounded. -/
@[expose] def LargeReciprocalSums (P : ℕ → Prop) : Prop :=
  ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, P p) ∧ B < ∑ p ∈ S, (p : ℝ)⁻¹

end Pollack

