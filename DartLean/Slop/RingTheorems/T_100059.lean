module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100059` — a semiprimitive NI ring is reduced

Proof: in an NI ring the nilpotents form a two-sided ideal `N`, which is nil, hence contained in
the Jacobson radical (Lam, *A First Course in Noncommutative Rings*, Lemma (4.11)): for `a`
nilpotent and any `y`, `y a` is nilpotent so `1 + y a` is a unit.  `J(R) = 0` forces `N = 0`.
-/

variable {R : Type u} [Ring R]

/-- An NI ring (nilpotents form an ideal) with zero Jacobson radical is reduced. -/
@[dart_ring_theorem]
theorem T_100059 : P_33 R ∧ P_6 R → P_10 R := by
  rintro ⟨⟨-, hleft, -⟩, hJ⟩
  refine ⟨fun a ha => ?_⟩
  have hmem : a ∈ Ring.jacobson R :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y =>
      (hleft a y ha).isUnit_one_add
  have hJ' : Ring.jacobson R = ⊥ := hJ
  rw [hJ'] at hmem
  exact (Submodule.mem_bot R).mp hmem

end DartLean
