module

public import DartLean.Slop.Rings.R_32.Def
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.RingProperties.P_64.Def

@[expose] public section

/-! # `R_32`: ring-property facts

Proofs of `P_m` facts about `R_32` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_32 : P_1 R_32 := by
  dsimp [P_1, R_32]
  infer_instance

end

section

/-- `RING_000032` (`ℤ[x]/(x² - 1)`) does not have stable range 1 (`PROP_000027`): evaluation at
`x = 1` is a surjection onto `ℤ`, which lacks it (witness `5, 26, -5` as in `not_P_27_R_1`). -/
@[dart_ring_property]
theorem not_P_27_R_32 : ¬ P_27 R_32 := by
  have key : ∀ s : ℤ, ¬ IsUnit ((5 : ℤ) + s * 26) := by
    intro s hs
    rw [Int.isUnit_iff] at hs
    omega
  refine StableRangeRefute.not_isStableRange1_of_hom (R_32_evalAt 1 (by norm_num))
    (5 : R_32) (26 : R_32) (-5 : R_32) (by norm_num) ?_
  intro s
  rw [map_ofNat, map_ofNat]
  exact key s

end

section

/-- **`PROP_000064` ("Noetherian") holds for `RING_000032` on the left.**  `R_32` is a quotient of
`ℤ[X]`, itself Noetherian (Hilbert basis theorem, over the Noetherian base ring `ℤ`, which is
Noetherian as a PID), and quotients of Noetherian rings are Noetherian. -/
@[dart_ring_property]
theorem P_64_left_R_32 : P_64.left R_32 := by
  dsimp [P_64, R_32, RingProperty.left]
  have h : IsNoetherianRing R_32 := by dsimp [R_32]; infer_instance
  exact h

/-- **`PROP_000064` ("Noetherian") holds for `RING_000032` on the right**, transported from the
left via `well_defined` along `RingEquiv.toOpposite`. -/
@[dart_ring_property]
theorem P_64_right_R_32 : P_64.right R_32 := by
  dsimp [P_64, R_32, RingProperty.right]
  have h : IsNoetherianRing R_32 := by dsimp [R_32]; infer_instance
  exact P_64.well_defined (RingEquiv.toOpposite R_32) h

end

section

/-- `ℤ[x]/(x² − 1)` is universally Japanese: DART's reason is "quotient of a universally Japanese
ring".  It is a finitely generated `ℤ`-algebra, and `ℤ` is excellent (Stacks 07QS), so it is a
G-ring which is J-2 (Stacks 07PV / 07QU); every finite-type algebra over such a ring which is a
domain is N-2 (Stacks 07QV). -/
instance R_32_finiteType : Algebra.FiniteType ℤ R_32 := by
  unfold R_32
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (Polynomial ℤ))
    inferInstance

@[dart_ring_property]
theorem P_139_R_32 : P_139 R_32 :=
  P_139_of_finiteType_int R_32 R_32_finiteType

end

end DartLean
