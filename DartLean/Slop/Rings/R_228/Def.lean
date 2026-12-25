module

public import DartLean.Slop.Rings.R_221.Dorroh
public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Rat

@[expose] public section

/-! # DART `RING_000228`: the Dorroh extension of `⊕ ℤ` by `R_221`

DART's description: *"The Dorroh extension of `⊕_{i=0}^∞ ℤ` by `R_221`"*, `R_221` being the
periodic integer sequences, which act on `⊕ ℤ` coordinatewise.

`R_228.seqEquiv` identifies the ring with the eventually periodic integer
sequences, DART's name for it. -/

namespace DartLean

/-- DART `RING_000228`: the Dorroh extension `D(R_221, ⊕ ℤ)`. -/
@[implicit_reducible]
def R_228 := Unitization R_221 (ℕ →₀ ℤ)

noncomputable instance : CommRing R_228 := inferInstanceAs (CommRing (Unitization R_221 (ℕ →₀ ℤ)))

instance : Nontrivial R_228 := inferInstanceAs (Nontrivial (Unitization R_221 (ℕ →₀ ℤ)))

/-- `R_228` is the ring of eventually periodic integer sequences, via `(r, v) ↦ r + v`. -/
noncomputable def R_228.seqEquiv : R_228 ≃+* EvPeriodic (⊤ : Subring ℤ) :=
  (R_221.dorrohEquiv ℤ).trans (RingEquiv.subringCongr (congrArg EvPeriodic
    ((Int.castRingHom ℤ).range_eq_top.mpr fun z => ⟨z, rfl⟩)))

@[simp] theorem R_228.seqEquiv_apply (x : R_228) (i : ℕ) :
    (R_228.seqEquiv x).val i = x.fst.val i + x.snd i := rfl

attribute [dart_ring] R_228

end DartLean
