module

public import DartLean.Slop.NCAdicCompletion.Engines

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-- A division ring is simple (`DivisionRing.isSimpleRing`), so this is a free instance of
`SimpleRing.ringEquivQuotientOfNeTop`. -/
@[dart_metaproperty]
theorem MP_4_P_2 : MP_4 P_2 := by
  dsimp [MP_4, P_2]
  intro R _ I hI h
  let _ := h.toDivisionRing
  let _ := DivisionRing.isSimpleRing R
  exact P_2.well_defined (SimpleRing.ringEquivQuotientOfNeTop I hI) h

/-- Fullness forces `e ≠ 0` (else `TwoSidedIdeal.span {e} = ⊥ ≠ ⊤`), and a division ring's only
idempotents are `0`/`1` (`IsIdempotentElem.iff_eq_zero_or_one`), so `e = 1` and the corner is `R`
itself (`Corner.oneEquiv`). -/
@[dart_metaproperty]
theorem MP_8_P_2 : MP_8 P_2 := by
  dsimp [MP_8, P_2]
  intro R _ e idem hfull h
  let _ := h.toDivisionRing
  have he : e = 1 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp idem with h0 | h0
    · exfalso
      subst h0
      have hle : TwoSidedIdeal.span {(0 : R)} ≤ ⊥ :=
        TwoSidedIdeal.span_le.mpr (by simp)
      have htop : (1 : R) ∈ (⊤ : TwoSidedIdeal R) := TwoSidedIdeal.mem_top R
      have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hle (hfull ▸ htop)
      exact one_ne_zero ((TwoSidedIdeal.mem_bot R).mp h1)
    · exact h0
  subst he
  exact P_2.well_defined Corner.oneEquiv.symm h

@[dart_metaproperty]
theorem MP_10_P_2 : MP_10 P_2 := by
  dsimp [MP_10, P_2]
  intro R _ h
  let _ := h.toDivisionRing
  refine ⟨inferInstance, fun a ha ↦ ?_⟩
  have ha' : (a : R) ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
  apply isUnit_of_dvd_one
  exact ⟨⟨(a : R)⁻¹, Set.inv_mem_center a.property⟩, Subtype.ext (by simp [mul_inv_cancel₀ ha'])⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000002`).

`MP_9` only ever tests a property on **commutative** rings, and a commutative division ring is a
field, so this is the degenerate-but-true case: `Nontrivial (Localization S)` forces `0 ∉ S`, every
element of `S` is then already a unit of the field `R`, and `IsLocalization.atUnits` identifies
`Localization S` with `R` itself.  Nothing is inverted that was not invertible already.
(`MP_9_of_isField` cannot be cited directly here — it asks for `P → IsField` for *all* rings, which
is false for `P_2` on noncommutative division rings — so the field is extracted inside the proof.)
Bourbaki, *Commutative Algebra* II §2 no. 1. -/
@[dart_metaproperty]
theorem MP_9_P_2 : MP_9 P_2 := by
  dsimp [MP_9, P_2, RingProperty.left]
  intro R _ S _ h
  have hnt := h.nontrivial
  have hfield : IsField R := by
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨u, hu⟩ := h.forall_isUnit a ha
    exact ⟨(↑u⁻¹ : R), by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  exact P_2.well_defined
    (IsLocalization.atUnits R S (S := Localization S)
      (le_isUnit_submonoid_of_isField hfield S)).toRingEquiv h

/-! ### `MP_13` (adic completion) is **TRUE** for `P_2` -/

/-- **`MP_13` is TRUE for `P_2` (division ring).**  DART-unrecorded.  A division ring is von
Neumann regular, so every two-sided ideal is idempotent and the completion is `R ⧸ I`
(`MP_13_of_MP_4_of_vnr`), again a division ring (`MP_4_P_2`). -/
@[dart_metaproperty]
theorem MP_13_P_2 : MP_13 P_2 :=
  DartLean.MP_13_of_MP_4_of_vnr MP_4_P_2 fun {A} _ hA x => by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨u, rfl⟩ := hA.forall_isUnit x hx
      exact ⟨↑u⁻¹, by simp⟩

end DartLean
