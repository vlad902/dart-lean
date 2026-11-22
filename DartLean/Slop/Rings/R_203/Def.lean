module

public import DartLean.Slop.Rings.R_202.Def

@[expose] public section

namespace DartLean

/-! # DART `RING_000203`: the non-IC matrix ring `M₃(R_202)`

Source: D. Khurana and T. Y. Lam, *Rings with internal cancellation*, J. Algebra **284** (2005),
Example 5.9(2) (`CITE_000661`).  `R_202 = ℝ[x, y, z]/(x² + y² + z² − 1)` is commutative, hence
IC (`PROP_000158`); `M₃(R_202) ≅ End(R_202³)` is **not** IC, because the tangent module of the
real 2-sphere is stably free but not free: `T ⊕ R_202 ≅ R_202³ ≅ R_202² ⊕ R_202` with
`T ≇ R_202²`.  So IC is not a Morita invariant.

DART's directly-input facts for this ring are exactly `PROP_000001` (commutative, **false**) and
`PROP_000158` (IC ring, **false**); everything else it records is derived.  The recorded subsets
(Jacobson radical, both singular ideals and both socles all `{0}`) are likewise all derived
entries ("ring is semiprimitive" / "nonsingular" / "not nonzero socle"), inherited from `R_202`,
and are not restated here. -/

/-- DART `RING_000203`: `M₃(R_202)`, `R_202 = ℝ[x, y, z]/(x² + y² + z² − 1)`. -/
@[implicit_reducible]
noncomputable def R_203 := Matrix (Fin 3) (Fin 3) R_202

noncomputable instance : Ring R_203 :=
  inferInstanceAs (Ring (Matrix (Fin 3) (Fin 3) R_202))

instance : Nontrivial R_203 :=
  inferInstanceAs (Nontrivial (Matrix (Fin 3) (Fin 3) R_202))

/-- The matrix unit `e₀₁`. -/
noncomputable def R_203_e01 : R_203 := Matrix.single 0 1 1

/-- The diagonal idempotent `e₀₀`. -/
noncomputable def R_203_e00 : R_203 := Matrix.single 0 0 1

theorem R_203_not_forall_mul_comm : ¬ ∀ p q : R_203, p * q = q * p := by
  intro h
  have h01 : (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) R_202) * Matrix.single 0 1 1
      = Matrix.single 0 1 1 * Matrix.single 0 0 1 := h R_203_e00 R_203_e01
  have := congrFun (congrFun h01 0) 1
  simp [Matrix.mul_apply, Matrix.single] at this

attribute [dart_ring] R_203

end DartLean
