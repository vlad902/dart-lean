module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingTheorems.T_95
public import DartLean.Slop.RingTheorems.T_175
public import DartLean.Slop.RingTheorems.T_205
public import DartLean.Slop.RingTheorems.T_255

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000251`: "ring is local AND ring is semiprimary ===> ring is Kasch on the left and
right".

`P_23` (local) and `P_20` (semiprimary) are `SymmetricRingProperty`s (DART side code `0`); `P_81`
(Kasch) is a plain `RingProperty` and the conclusion carries DART side code `1` ("on the left and
right"), which this repo spells `P_81.left R ∧ P_81.right R`.

**Chain.** `T_95` turns a local ring into a "top simple Artinian" ring (`R ⧸ J(R)` is simple
Artinian, `P_30`); `T_205` drops the Artinian conjunct to get "top simple" (`P_29`); `T_175`
repackages `P_20 R ∧ P_29 R` (semiprimary + top simple) as `P_28 R` ("primary", Lam's definition);
and `T_255` (a primary ring is Kasch on both sides) finishes.
-/
@[dart_ring_theorem]
theorem T_251 : P_23 R ∧ P_20 R → P_81.left R ∧ P_81.right R := fun ⟨h23, h20⟩ =>
  T_255 (T_175.mpr ⟨h20, T_205 (T_95 h23)⟩)

end DartLean
