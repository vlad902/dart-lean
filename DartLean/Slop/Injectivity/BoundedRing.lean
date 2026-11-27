module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.RingProperties.P_9.Def
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # Left and right bounded rings

Following H. Tsutsui (and Goodearl–Warfield, *An Introduction to Noncommutative Noetherian
Rings*, Ch. 9), a ring `R` is **left bounded** if it is prime and every essential left ideal
contains a nonzero two-sided ideal; **right bounded** is the mirror statement for right ideals.

* "prime" is `P_9` (elementwise: `a R b = 0 → a = 0 ∨ b = 0`);
* "essential" is `DartLean.IsEssential` (`DartLean/Slop/Injectivity/Essential.lean`): `L` meets
  every nonzero left ideal nontrivially, stated for `Submodule R R = Ideal R`, the lattice of
  *left* ideals;
* "contains a nonzero two-sided ideal" is `∃ T : TwoSidedIdeal R, T ≠ ⊥ ∧ T.asIdeal ≤ L`.

Right boundedness is defined through the opposite ring (right ideals of `R` are left ideals of
`Rᵐᵒᵖ`, two-sided ideals of `R` are those of `Rᵐᵒᵖ`), and `isRightBounded_op_iff` identifies
`IsRightBounded Rᵐᵒᵖ` with `IsLeftBounded R`.
-/

namespace DartLean

universe u

/-- `R` is **left bounded**: prime, and every essential left ideal contains a nonzero two-sided
ideal. -/
def IsLeftBounded (R : Type u) [Ring R] : Prop :=
  P_9 R ∧ ∀ L : Ideal R, IsEssential L → ∃ T : TwoSidedIdeal R, T ≠ ⊥ ∧ T.asIdeal ≤ L

/-- `R` is **right bounded**: prime, and every essential right ideal contains a nonzero two-sided
ideal; i.e. `Rᵐᵒᵖ` is left bounded. -/
def IsRightBounded (R : Type u) [Ring R] : Prop := IsLeftBounded Rᵐᵒᵖ

/-- Left boundedness transports along ring isomorphisms. -/
theorem IsLeftBounded.of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (h : IsLeftBounded R) : IsLeftBounded S := by
  refine ⟨P_9.well_defined e h.1, fun L hL => ?_⟩
  obtain ⟨T, hT0, hTL⟩ := h.2 _ (hL.orderIso e.idealComapOrderIso)
  refine ⟨e.mapTwoSidedIdeal T, fun h0 => hT0 ?_, fun x hx => ?_⟩
  · rw [← e.mapTwoSidedIdeal.map_bot] at h0
    exact e.mapTwoSidedIdeal.injective h0
  · rw [TwoSidedIdeal.mem_asIdeal, RingEquiv.mapTwoSidedIdeal_apply,
      TwoSidedIdeal.mem_comap] at hx
    have := hTL ((TwoSidedIdeal.mem_asIdeal).2 hx)
    rw [RingEquiv.idealComapOrderIso_apply, Ideal.mem_comap, RingEquiv.apply_symm_apply] at this
    exact this

theorem isLeftBounded_congr {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    IsLeftBounded R ↔ IsLeftBounded S :=
  ⟨IsLeftBounded.of_ringEquiv e, IsLeftBounded.of_ringEquiv e.symm⟩

/-- `Rᵐᵒᵖ` is right bounded iff `R` is left bounded. -/
theorem isRightBounded_op_iff (R : Type u) [Ring R] : IsRightBounded Rᵐᵒᵖ ↔ IsLeftBounded R :=
  (isLeftBounded_congr (RingEquiv.opOp R)).symm

/-- A ring that is prime and in which every *nonzero* left ideal contains a nonzero two-sided
ideal (a "strongly left bounded" prime ring) is left bounded. -/
theorem IsLeftBounded.of_forall_ne_bot {R : Type u} [Ring R] [Nontrivial R] (hp : P_9 R)
    (h : ∀ L : Ideal R, L ≠ ⊥ → ∃ T : TwoSidedIdeal R, T ≠ ⊥ ∧ T.asIdeal ≤ L) :
    IsLeftBounded R := by
  refine ⟨hp, fun L hL => h L fun h0 => ?_⟩
  exact hL ⊤ top_ne_bot (by rw [h0, bot_inf_eq])

end DartLean
