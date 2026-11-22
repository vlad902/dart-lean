module

public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingTheorems.T_242
public import DartLean.Slop.RingTheorems.T_243
public import DartLean.Slop.RingTheorems.T_412
public import DartLean.Slop.RingTheorems.T_413

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000336`: *"ring is commutative AND ring is rad-nil AND ring is semiregular
`===>` ring is Jacobson."*

All four properties (`P_1`, `P_128`, `P_50`, `P_125`) are `SymmetricRingProperty`s carrying DART
side code `0`, so no sidedness is involved.

**Chain.** From `P_1` (commutative) and `P_128` (rad-nil, `J(R) = Nil(R)`), `T_413`
(`LOG_000413`) gives `P_22` (nil radical, `J(R) ⊆ Nil(R)`). Feeding `P_1`, that `P_22`, and the
hypothesis `P_50` (semiregular) into the backward direction of `T_243` (`LOG_000243`,
`P_46 ∧ P_1 ↔ P_1 ∧ P_22 ∧ P_50`) yields `P_46` (π-regular). `T_242` (`LOG_000242`,
`P_46 ∧ P_1 → P_45`) then upgrades this to `P_45` (strongly π-regular), and finally `T_412`
(`LOG_000412`, `P_1 ∧ P_45 → P_125`) turns commutative + strongly π-regular into `P_125`
(Jacobson). -/
@[dart_ring_theorem]
theorem T_336 : P_1 R ∧ P_128 R ∧ P_50 R → P_125 R := by
  rintro ⟨hcomm, hradnil, hsemireg⟩
  have h22 : P_22 R := T_413 ⟨hcomm, hradnil⟩
  have h46 : P_46 R := (T_243.mpr ⟨hcomm, h22, hsemireg⟩).1
  have h45 : P_45 R := T_242 ⟨h46, hcomm⟩
  exact T_412 ⟨hcomm, h45⟩

end DartLean
