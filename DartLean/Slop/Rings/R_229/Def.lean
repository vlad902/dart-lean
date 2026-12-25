module

public import DartLean.Slop.Rings.R_221.Dorroh
public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Rat

@[expose] public section

/-! # DART `RING_000229`: the Dorroh extension of `⊕ ℚ` by `R_221`

DART's description: *"The Dorroh extension of `⊕_{i=0}^∞ ℚ` by `R_221`"*, `R_221` being the
periodic integer sequences, which act on `⊕ ℚ` coordinatewise.

`R_229.seqEquiv` identifies the ring with the rational sequences which are
eventually periodic with integral values. -/

namespace DartLean

/-- DART `RING_000229`: the Dorroh extension `D(R_221, ⊕ ℚ)`. -/
@[implicit_reducible]
def R_229 := Unitization R_221 (ℕ →₀ ℚ)

noncomputable instance : CommRing R_229 := inferInstanceAs (CommRing (Unitization R_221 (ℕ →₀ ℚ)))

instance : Nontrivial R_229 := inferInstanceAs (Nontrivial (Unitization R_221 (ℕ →₀ ℚ)))

/-- `R_229` is the ring of rational sequences which are eventually periodic with integral values,
via `(r, v) ↦ r + v`. -/
noncomputable def R_229.seqEquiv : R_229 ≃+* EvPeriodic (Int.castRingHom ℚ).range :=
  R_221.dorrohEquiv ℚ

@[simp] theorem R_229.seqEquiv_apply (x : R_229) (i : ℕ) :
    (R_229.seqEquiv x).val i = (x.fst.val i : ℚ) + x.snd i := rfl

attribute [dart_ring] R_229

end DartLean
