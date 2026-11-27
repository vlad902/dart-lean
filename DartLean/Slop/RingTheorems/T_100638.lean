module

public import DartLean.Slop.RingTheorems.T_100643
public import DartLean.Slop.RingTheorems.T_100651
public import DartLean.Slop.RingTheorems.T_100543
public import DartLean.Slop.RingTheorems.T_217

@[expose] public section

universe u

namespace DartLean

/-! # `T_100638` — top simple Artinian ∧ FPF (both sides) ⟹ simple-injective (both sides)

**Citation.**  None: this project's own proof.

**Proof** (`T_100638_left`, left simple-injectivity; the right half is the same at `Rᵐᵒᵖ`).
* If the left socle is `0`, no map from a left ideal has simple image: left simple-injectivity is
  vacuous.
* Otherwise `T_100651` (one block ∧ nonzero left socle ⟹ left Kasch), `T_100643_right` (right
  FPF ∧ left Kasch ⟹ right self-injective), Utumi (`T_217`: right self-injective ∧ semilocal ⟹ semiperfect) and `T_100543` (semiperfect ∧ FPF (both) ⟹ simple-injective (both)).
-/

variable {R : Type u} [Ring R]

/-- **T_100638, left half** (side codes `0:30 ∧ 1:79 ⟹ 2:107`). -/
theorem T_100638_left : P_30 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R := by
  rintro ⟨h30, hl, hr⟩
  by_cases hs : Ring.socle R = ⊥
  · intro T f hsimple
    exfalso
    have hle : LinearMap.range f ≤ Ring.socle R := TauCeti.le_socle hsimple
    rw [hs, le_bot_iff] at hle
    have : IsSimpleModule R (⊥ : Submodule R R) := hle ▸ hsimple
    exact (isSimpleModule_iff_isAtom.mp this).1 rfl
  · have hSIr : P_80.right R := T_100643_right ⟨hr, T_100651 ⟨h30, hs⟩⟩
    have h25 : P_25 R := T_217 ⟨hSIr, h30.2⟩
    exact T_100543_left ⟨h25, hl, hr⟩

/-- **T_100638** (side codes `0:30 ∧ 1:79 ⟹ 1:107`): *top simple Artinian ∧ FPF (both sides) ⟹
simple-injective (both sides).* -/
@[dart_ring_theorem]
theorem T_100638 :
    P_30 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R ∧ P_107.right R :=
  fun ⟨h30, hl, hr⟩ => ⟨T_100638_left ⟨h30, hl, hr⟩,
    T_100638_left (R := Rᵐᵒᵖ) ⟨P_30.symmetric h30, hr, P_79.well_defined (RingEquiv.opOp R) hl⟩⟩

end DartLean
