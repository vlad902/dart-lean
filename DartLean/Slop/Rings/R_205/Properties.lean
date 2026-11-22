module

public import DartLean.Slop.Rings.R_205.Def
public import DartLean.Slop.Rings.R_205.FreeFieldIso
public import DartLean.Slop.FreeAlgebra.FreeFieldInvolution
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.PI.PIFreeAlgebraField
public import DartLean.Slop.PI.KaplanskyFull

@[expose] public section

/-! # `R_205`: ring-property facts

Proofs of `P_m` facts about `R_205` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000002` for `RING_000205`: `L = E(t; α, δ)` is a division ring (the division ring of
fractions of the Ore domain `E[t; α, δ]`). -/
@[dart_ring_property]
theorem P_2_R_205 (prm : R_205.Param) : P_2 (R_205 prm) :=
  ⟨inferInstance, fun _ ha => ha.isUnit⟩

end

section

/-- `PROP_000051` for `RING_000205`: `L` is not a PI ring, in every characteristic: it contains
Cohn's free algebra `F⟨a, b₀, b₁, …⟩` (`R_205.toL_injective`), which is not PI
(`P51.not_P_51_freeAlgebra`), and PI passes to subrings. -/
@[dart_ring_property]
theorem not_P_51_R_205 (prm : R_205.Param) : ¬ P_51 (R_205 prm) := fun h =>
  P51.not_P_51_freeAlgebra (K := prm.F) (X := Option ℕ)
    (DartLean.PICentralSimple.P_51_of_injective (R_205.toL prm.F) (R_205.toL_injective prm.F) h)

end

section

/-- `PROP_000163` for `RING_000205`: Cohn's `L = E(t; α, δ)` is involutive.  `L` is the free
field `𝔘(F⟨a, b₀, b₁, …⟩)` (`R_205.equivU`), and word reversal on the free algebra extends to an
involution of its universal field of fractions (`FreeField.nonempty_starRing_of_anti`). -/
@[dart_ring_property]
theorem P_163_R_205 (prm : R_205.Param) : P_163 (R_205 prm) := by
  have hU : Nonempty (StarRing (R_205.U prm.F)) :=
    FreeField.nonempty_starRing_of_anti (R_205.isUniversal_U prm.F) (R_205.revA prm.F)
      (R_205.unop_revA_unop_revA prm.F)
  exact P_163.well_defined (R_205.equivU prm.F).symm hU

end

end DartLean
