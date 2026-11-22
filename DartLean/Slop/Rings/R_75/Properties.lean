module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_75.Def
public import DartLean.RingProperties.P_64.Def
public import Mathlib.Algebra.EuclideanDomain.Int
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_75`: ring-property facts

Proofs of `P_m` facts about `R_75` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! `ℍ[ℤ]` is module-finite over `ℤ` (`Quaternion.instModuleFinite`, generic in Mathlib) and `ℤ`
is Noetherian, so `ℍ[ℤ]` is a Noetherian ring by `IsNoetherianRing.of_finite`. `ℤ` is central in
`ℍ[ℤ]`, so `ℍ[ℤ]ᵐᵒᵖ` is module-finite over `ℤ` too (same underlying `ℤ`-module), giving the right
side the same way — no commutativity of `ℍ[ℤ]` itself needed, unlike the `RingEquiv.toOpposite`
trick used elsewhere in this file group. -/

/-- **`RING_000075` is left Noetherian** (`PROP_000064`). -/
@[dart_ring_property]
theorem P_64_left_R_75 : P_64.left R_75 := by
  dsimp [P_64, R_75, RingProperty.left]
  exact IsNoetherianRing.of_finite ℤ (Quaternion ℤ)

/-- **`RING_000075` is right Noetherian** (`PROP_000064`). -/
@[dart_ring_property]
theorem P_64_right_R_75 : P_64.right R_75 := by
  dsimp [P_64, R_75, RingProperty.right]
  exact IsNoetherianRing.of_finite ℤ (Quaternion ℤ)ᵐᵒᵖ

end

section

@[dart_ring_property]
theorem P_163_R_75 : P_163 R_75 := by
  dsimp [P_163, R_75]
  exact ⟨inferInstance⟩

end

/-- **`PROP_000008` (domain) for `RING_000075`**. -/
@[dart_ring_property]
theorem P_8_R_75 : P_8 R_75 :=
  (inferInstance : IsDomain R_75)

end DartLean
