module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_64
public import DartLean.Slop.RingTheorems.T_582

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000589`: "ring is subdirectly irreducible AND ring is reduced ===> ring is domain".

All three properties (`P_178`, `P_10`, `P_8`) are `SymmetricRingProperty`s, so no sidedness
enters.

**Chain.** `P_178 R` (subdirectly irreducible) supplies a nonzero monolith `I`, which in
particular forces `Nontrivial R` (if `R` were a subsingleton, every element of `I` would equal
`0`, forcing `I = ⊥` and contradicting `I ≠ ⊥`) — this is needed only to invoke `T_64`, and is not
an extra hypothesis: it is derived from `P_178 R` itself, not assumed. `T_42` splits `P_10 R`
(reduced) into 2-primal (`P_34 R`) and elementwise-semiprime (`P_11 R`); `T_582` (subdirectly
irreducible + semiprime ⟹ prime) turns `P_178 R ∧ P_11 R` into `P_9 R`; and `T_64`
(domain ↔ 2-primal ∧ prime, given `Nontrivial R`) repackages `P_34 R ∧ P_9 R` as `P_8 R`. -/
@[dart_ring_theorem]
theorem T_589 : P_178 R ∧ P_10 R → P_8 R := by
  rintro ⟨hsi, hred⟩
  obtain ⟨I, hI, hmin⟩ := hsi
  have hnt : Nontrivial R := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    rw [TwoSidedIdeal.mem_bot]
    exact Subsingleton.elim x 0
  have := hnt
  obtain ⟨h34, h11⟩ := T_42.mp hred
  have h9 : P_9 R := T_582 ⟨⟨I, hI, hmin⟩, h11⟩
  exact T_64.mpr ⟨h34, h9⟩

end DartLean
