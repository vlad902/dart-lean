module

public import DartLean.Slop.Annihilators.TopSimpleNonsingular
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100831` — top simple ∧ left nonsingular ∧ nonzero left socle ⟺ simple Artinian

Stated as an iff; the converse is the easy direction (a simple Artinian ring is semisimple: `J = 0`,
nonsingular, socle `= R`).

**Proof.**  Elementary; no literature source is known.  Let `0 ≠ y` lie in a minimal left
ideal `L`.  `l(y)` is not essential, so `R c ∩ l(y) = 0` for some `c ≠ 0`; then `c y ≠ 0`,
`y = s c y`, and `e = s c` is a nonzero idempotent with `e y = y`.  A nonzero `k ∈ R e` has
`k y ≠ 0`, so `y = u k y` and `e - u k ∈ R c ∩ l(y) = 0`: `R e` is a minimal left ideal, so `e`
lies in the left socle `S`.  An idempotent in `J(R)` is `0`, so `e ∉ J(R)`, and as `R ⧸ J(R)` is
simple, `1 = ∑ sᵢ e tᵢ` (lift and invert a unit `≡ 1 mod J`).  `S` is two-sided, so `1 ∈ S` and
`R` is semisimple; then `J(R) = 0` and `R ≅ R ⧸ J(R)` is simple Artinian.  (No projectivity
argument is needed.)  The Lean proof is `TopSimpleNonsingular.P_4_iff`.
-/

variable {R : Type u} [Ring R]

/-- **T_100831** (matching `T_100831/LOG.yaml`, side codes `0:29 ∧ 2:73 ∧ 2:100 ⟺ 0:4`): *a ring is
top simple, left nonsingular with nonzero left socle iff it is simple Artinian.* -/
@[dart_ring_theorem]
theorem T_100831 : P_29 R ∧ P_73.left R ∧ P_100.left R ↔ P_4 R :=
  TopSimpleNonsingular.P_4_iff

/-- **T_100831, mirror** (`0:29 ∧ 3:73 ∧ 3:100 ⟺ 0:4`), applied to `Rᵐᵒᵖ`. -/
theorem T_100831_right : P_29 R ∧ P_73.right R ∧ P_100.right R ↔ P_4 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_29, SymmetricRingProperty.symmetric_iff' R P_4]
  exact T_100831 (R := Rᵐᵒᵖ)

end DartLean
