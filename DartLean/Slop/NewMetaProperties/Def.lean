module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Socle.SemiArtinianSquareZero

@[expose] public section

universe u

namespace DartLean

/-! # Project-local metaproperties `MP_100001`–`MP_100003`

These are not DaRT metaproperties; they are numbered from `100001` like this repository's own
`T_`/`R_`/`RR_` additions. All three concern binary products `A × B`:

* `MP_100001`: the property passes to direct factors (`A × B` has it ⟹ `A` has it);
* `MP_100002`: one direct factor suffices (`A` has it ⟹ `A × B` has it);
* `MP_100003`: two factors lacking it give a product lacking it (`A × B` has it ⟹
  `A` or `B` has it).

Each holds for the left-handed property, like every `MP_k`; the `.right` lemmas transport it via
`(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. The facts for individual properties are in the sibling files
`MP_100001.lean`, `MP_100002.lean`, `MP_100003.lean`. They are deliberately untagged: DaRT has no
counterpart to compare them against.
-/

/-- **MP_100001** (not a DaRT metaproperty): if A × B has the
property, so does A. -/
def MP_100001 : RingMetaProperty where
  metaPred P := ∀ {A B : Type u} [Ring A] [Ring B], P.left (A × B) → P.left A
  well_defined h h' := fun hl ↦ h.mp <| h' <| h.mpr hl

/-- **MP_100002** (not a DaRT metaproperty): if A has the
property, so does A × B. -/
def MP_100002 : RingMetaProperty where
  metaPred P := ∀ {A B : Type u} [Ring A] [Ring B], P.left A → P.left (A × B)
  well_defined h h' := fun hl ↦ h.mp <| h' <| h.mpr hl

/-- The right-handed form of `MP_100001`: via `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`, `P.right` passes to
direct factors whenever `P.left` does. -/
theorem MP_100001.right {P : RingProperty.{u}} (h : MP_100001 P) {A B : Type u} [Ring A] [Ring B]
    (hP : P.right (A × B)) : P.right A :=
  h (B := Bᵐᵒᵖ) (P.well_defined (SemiArtinianSqZero.prodOpEquiv A B) hP)

/-- The right-handed form of `MP_100002`, via `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. -/
theorem MP_100002.right {P : RingProperty.{u}} (h : MP_100002 P) {A B : Type u} [Ring A] [Ring B]
    (hP : P.right A) : P.right (A × B) :=
  P.well_defined (SemiArtinianSqZero.prodOpEquiv A B).symm (h (B := Bᵐᵒᵖ) hP)

/-- **MP_100003** (not a DaRT metaproperty): if A × B has the
property, so does A or B, i.e. two factors lacking it give a product lacking it. -/
def MP_100003 : RingMetaProperty where
  metaPred P := ∀ {A B : Type u} [Ring A] [Ring B], P.left (A × B) → P.left A ∨ P.left B
  well_defined h h' := fun hl ↦ (h' <| h.mpr hl).imp h.mp h.mp

/-- The right-handed form of `MP_100003`, via `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. -/
theorem MP_100003.right {P : RingProperty.{u}} (h : MP_100003 P) {A B : Type u} [Ring A] [Ring B]
    (hP : P.right (A × B)) : P.right A ∨ P.right B :=
  h (P.well_defined (SemiArtinianSqZero.prodOpEquiv A B) hP)

end DartLean
