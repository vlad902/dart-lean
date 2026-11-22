module

public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Duo.DuoINLocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100774` — Bezout (R) ∧ Ore domain (L) ∧ duo (R) ⟹ FPF (R)

**Strengthening.**  The informal row had *Bezout domain* (R) (`PROP_68`); since *Ore domain* (L)
(`PROP_69`) already includes "domain", plain *Bezout* (R) (`PROP_67`) suffices.

**Source.**  Faith–Page, *FPF Ring Theory* (LMS Lecture Notes 88, 1984), Theorem 4.7 ("if"
direction): a right bounded ring that is Goldie on both sides and in which every nonzero f.g.
right ideal is a generator is right FPF.  Here: an Ore domain on both sides is Goldie on both
sides (right Ore follows from right duo: `b a ∈ R a ⊆ a R`); right duo makes every nonzero right
ideal two-sided, hence right bounded; and in a right Bezout domain a nonzero f.g. right ideal is
`d R ≅ R`, a generator.

**Formal proof** (left-handed, `DuoBezoutFPF.P_79_left_of_bounded`): a f.g. faithful module has a
generator with zero annihilator (boundedness), linear algebra over the left-fraction division ring
`D` gives a `D`-functional killing the relations but not that generator, right Ore clears its
denominators to a nonzero `R`-linear `M → R`, and its f.g. image is `R b ≅ R` (left Bezout).
Without the Ore (L) hypothesis the row clashes with `RING_000111ᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100774** (`2:67 ∧ 3:69 ∧ 2:84 ⟹ 2:79`): *left Bezout ∧ right Ore domain ∧ left
duo ⟹ left FPF.* -/
theorem T_100774_left : P_67.left R ∧ P_69.right R ∧ P_84.left R → P_79.left R := by
  rintro ⟨h67, ⟨hdom, hore⟩, h84⟩
  have : IsDomain R := (RingEquiv.opOp R).toMulEquiv.isDomain_iff.mpr inferInstance
  have : IsBezout R := h67
  have hD := DartLean.DuoIN.duoL h84
  obtain ⟨inst⟩ : Nonempty (OreLocalization.OreSet (nonZeroDivisors R)) :=
    OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => by
      obtain ⟨c, hc⟩ := hD s r
      exact ⟨c, s, hc⟩
  exact DuoBezoutFPF.P_79_left_of_bounded (DuoBezoutFPF.rightOre_elem hore)
    fun a ha => ⟨a, ha, hD a⟩

/-- **T_100774** (`3:67 ∧ 2:69 ∧ 3:84 ⟹ 3:79`): *right Bezout ∧ left Ore domain ∧ right duo ⟹
right FPF.* -/
@[dart_ring_theorem]
theorem T_100774 : P_67.right R ∧ P_69.left R ∧ P_84.right R → P_79.right R :=
  fun ⟨h67, h69, h84⟩ => T_100774_left (R := Rᵐᵒᵖ) ⟨h67, RingProperty.right_op_of_left R h69, h84⟩

end DartLean
