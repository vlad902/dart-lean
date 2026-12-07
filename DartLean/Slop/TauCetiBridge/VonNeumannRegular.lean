module

public import DartLean.Slop.RingProperties.P_14.Def
public import TauCeti.RingTheory.VonNeumannRegular

@[expose] public section

/-! # Bridges between `P_14` and TauCeti's von Neumann regularity

`TauCeti.IsVonNeumannRegularRing R` is the class `∀ a, ∃ b, a * b * a = a`, while
`DartLean.IsVonNeumannRegular` (and hence `P_14`) writes the same equation as
`a = a * b * a`. The two are equivalent with the equation orientation reversed, which is why
the proofs below use `eq_comm`/`Eq.symm` rather than `Iff.rfl`. -/

universe u

namespace DartLean

/-- `P_14` unfolds to the explicit formula. -/
theorem P_14_iff_isVonNeumannRegular (R : Type u) [Ring R] :
    P_14 R ↔ ∀ x : R, ∃ y : R, x = x * y * x := Iff.rfl

/-- `P_14` is TauCeti's von Neumann regularity, with the equation orientation reversed. -/
theorem P_14_iff_tauCeti (R : Type u) [Ring R] :
    P_14 R ↔ TauCeti.IsVonNeumannRegularRing R := by
  constructor
  · intro h
    refine ⟨fun a => ?_⟩
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, hb.symm⟩
  · intro h x
    obtain ⟨b, hb⟩ := h.exists_mul_mul_eq_self x
    exact ⟨b, hb.symm⟩

/-- `DartLean.IsVonNeumannRegular` is TauCeti's von Neumann regularity. -/
theorem isVonNeumannRegular_iff_tc (R : Type u) [Ring R] :
    IsVonNeumannRegular R ↔ TauCeti.IsVonNeumannRegularRing R :=
  P_14_iff_tauCeti R

end DartLean
