module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Regular.VonNeumannRegular

/-! # Von Neumann regular and semisimple rings are fully semiprime

P_16 (fully semiprime): `P_16_of_vonNeumannRegular`, `P_16_of_isSemisimpleRing`.
-/

@[expose] public section

universe u

namespace DartLean

/-- **A von Neumann regular ring is fully semiprime (`PROP_000016`).**  If `a * r * a ∈ I` for
every `r`, take `r = y` with `a = a * y * a`; then `a` itself lies in `I`.  No properness or
two-sidedness of `I` is used. -/
theorem P_16_of_vonNeumannRegular {R : Type u} [Ring R] (h : IsVonNeumannRegular R) : P_16 R := by
  dsimp [P_16]
  intro I _
  change P_11 (R ⧸ TwoSidedIdeal.asIdeal I)
  rw [semiprime_quotient_iff]
  intro a ha
  obtain ⟨y, hy⟩ := h a
  have hmem := ha y
  rwa [← hy] at hmem

/-- **A semisimple ring is fully semiprime (`PROP_000005 ⟹ PROP_000016`).** -/
theorem P_16_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] : P_16 R :=
  P_16_of_vonNeumannRegular (isVonNeumannRegular_of_isSemisimpleRing R)

end DartLean
