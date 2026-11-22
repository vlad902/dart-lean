module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_178.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_63.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import DartLean.Slop.Distributive.PreValuationDistributive

@[expose] public section

/-! # `R_178`: ring-property facts

Proofs of `P_m` facts about `R_178` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ringKrullDim R_178 = 0`. `R_178` is local with `𝔪 ^ 2 = 0` (`R_178_sq_eq_zero_of_not_isUnit`),
so nilpotent and nonunit coincide, which is one of the equivalent characterisations of
"local of Krull dimension `0`" (`Ring.krullDimLE_zero_and_isLocalRing_tfae`); together with
nontriviality this pins the dimension at exactly `0`. -/
theorem R_178_ringKrullDim_eq : ringKrullDim R_178 = 0 := by
  have := R_178_nontrivial
  have key : ∀ x : R_178, IsNilpotent x ↔ ¬ IsUnit x := by
    intro x
    constructor
    · exact fun h => h.not_isUnit
    · exact fun h => ⟨2, by rw [pow_two]; exact R_178_sq_eq_zero_of_not_isUnit x h⟩
  have h := ((Ring.krullDimLE_zero_and_isLocalRing_tfae R_178).out 3 1 rfl rfl).mp key
  exact (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp h.1


end


section

@[dart_ring_property]
theorem P_1_R_178 : P_1 R_178 := by
  dsimp [P_1]
  infer_instance

end

section

/-! `R_178` is Artinian (`PROP_000063`), on both sides (it is commutative).

Hopkins–Levitzki (`IsNoetherianRing.isArtinianRing_of_krullDimLE_zero`) reduces this to
`IsNoetherianRing R_178` plus `Ring.KrullDimLE 0 R_178`:

* Noetherian: `R_178 = 𝕎(F₂((t))^alg) / (4)` is a quotient of a discrete valuation ring, since the
  base field is algebraically closed, hence perfect (`R_178_isNoetherianRing` in `Def.lean`). This
  is the step that was blocked while the ring was (wrongly) formalized over the imperfect field
  `F₂((t))`, where the maximal ideal is genuinely non-finitely-generated as stated — it would have
  required `[F₂((t)) : F₂((t))²] < ∞`.
* Krull dimension `0`: `𝔪 ² = 0` and `R_178` is local, proved in `Def.lean` as
  `R_178_krullDim_eq`; this half never used perfectness.

DART records both `has_on_left`/`has_on_right = true`; `R_178` is commutative, so the right side
follows from the left via `P_63.well_defined (RingEquiv.toOpposite R_178)`. -/

/-- **`RING_000178` is left Artinian** (`PROP_000063`). -/
@[dart_ring_property]
theorem P_63_left_R_178 : P_63.left R_178 := by
  dsimp [P_63, RingProperty.left]
  have hN : IsNoetherianRing R_178 := R_178_isNoetherianRing
  have hK : Ring.KrullDimLE 0 R_178 :=
    Ring.krullDimLE_iff.mpr R_178_ringKrullDim_eq.le
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- **`RING_000178` is right Artinian** (`PROP_000063`). -/
@[dart_ring_property]
theorem P_63_right_R_178 : P_63.right R_178 :=
  P_63.well_defined (RingEquiv.toOpposite R_178) P_63_left_R_178

end

section

/-! ### `RING_000178 = 𝕎₂(F₂((t))^alg)` is uniserial (`PROP_000076`)

DART records `PROP_000076` true on both sides.  `R_178 = 𝕎(F₂((t))^alg)/(4)` is the quotient of a
discrete valuation ring — the base field is algebraically closed, hence perfect — so its ideals
are totally ordered (`R_178_preValuationRing`, in `Def.lean`). -/

/-- **`RING_000178` is left uniserial** (`PROP_000076`). -/
@[dart_ring_property]
theorem P_76_left_R_178 : P_76.left R_178 :=
  have := R_178_preValuationRing
  P_76_left_of_preValuationRing R_178

/-- **`RING_000178` is right uniserial** (`PROP_000076`). -/
@[dart_ring_property]
theorem P_76_right_R_178 : P_76.right R_178 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_76_left_R_178

end

section

@[dart_ring_property]
theorem not_P_149_R_178 : ¬ P_149 R_178 := by
  dsimp [P_149]
  intro h
  have := Cardinal.mk_le_aleph0_iff.mpr h
  exact absurd (R_178_card_ge.trans this) (not_le.mpr Cardinal.aleph0_lt_continuum)

end

end DartLean
