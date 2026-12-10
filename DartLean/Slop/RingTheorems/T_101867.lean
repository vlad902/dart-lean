module

public import DartLean.Slop.BaerCleanHelpers

@[expose] public section

namespace DartLean

/-! # `T_101867` — Baer ∧ nilpotent radical ∧ top regular ⟹ clean

**Statement.** *"ring is Baer AND ring is nilpotent radical AND ring is top regular ===> ring is
clean"* (`T_101867/LOG.yaml`).

**Proof.** This project's own. Induction on the nilpotency index of `J = J(R)`
(`BaerClean.isClean_of_baer_nilpotent` in `DartLean/Slop/BaerCleanHelpers.lean`). If `J = 0`-th
power is `0`, `R` is trivial. If
`J^(n+1) = 0`, the left annihilator of `J` is `Re` for an idempotent `e` (Baer); it is a two-sided
ideal, so `eR(1-e) = 0` and `R` is block triangular for `e, 1-e`. The corner `eRe` has
`J(eRe) = eJe = 0`, so with regular top it is von Neumann regular and Baer, hence clean by
`T_101866`'s argument; the corner `(1-e)R(1-e)` is Baer and top regular with
`J((1-e)R(1-e))^n ⊆ (1-e)(J^n)(1-e) ⊆ (1-e)Re(1-e) = 0`, hence clean by induction. A
block-triangular element with clean diagonal corners is clean. ∎
-/

/-- **`T_101867`**: a Baer ring with nilpotent Jacobson radical and von Neumann regular top is
clean. -/
@[dart_ring_theorem]
theorem T_101867 {R : Type*} [Ring R] : P_7 R ∧ P_21 R ∧ P_31 R → P_52 R := by
  rintro ⟨h7, h21, h31⟩ a
  exact BaerClean.isClean_of_baer_nilpotent h7 h21 h31 a

end DartLean
