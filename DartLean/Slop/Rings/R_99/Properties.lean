module

public import DartLean.Slop.Rings.R_99.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Rings.R_99.Dimension

@[expose] public section

/-! # `R_99`: ring-property facts

Proofs of `P_m` facts about `R_99` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000099`.** -/
@[dart_ring_property]
theorem P_1_R_99 (prm : R_99.Param) : P_1 (R_99 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- In a Bézout domain every finitely generated ideal is projective (it is principal, hence free
of rank `≤ 1`). -/
theorem R_99_fg_ideal_projective (prm : R_99.Param.{u}) :
    ∀ I : Ideal (R_99 prm), I.FG → Module.Projective (R_99 prm) I := by
  have : IsBezout (R_99 prm) := isBezout_of_preValuationRing
  intro I hI
  have : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
  obtain ⟨a, ha⟩ := (Submodule.isPrincipal_iff _).mp ‹I.IsPrincipal›
  by_cases h0 : a = 0
  · subst h0
    have : I = ⊥ := by rw [ha]; exact Submodule.span_singleton_eq_bot.mpr rfl
    subst this
    infer_instance
  · have : Module.Free (R_99 prm) I := by
      subst ha
      exact Module.Free.of_equiv (LinearEquiv.toSpanNonzeroSingleton (R_99 prm) (R_99 prm) a h0)
    infer_instance

/-- **`PROP_000132` (universally catenary) holds for `RING_000099`**: a valuation domain of finite
Krull dimension `n` is a Prüfer domain, hence universally catenary
(`UCPrufer.isUniversallyCatenaryRing_of_prufer`). -/
@[dart_ring_property]
theorem P_132_R_99 (prm : R_99.Param.{u}) : P_132 (R_99 prm) := by
  refine ⟨inferInstance, UCPrufer.isUniversallyCatenaryRing_of_prufer
    (R_99_fg_ideal_projective prm) ?_⟩
  rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_99_krullDim_eq _))]
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)

end

end DartLean
