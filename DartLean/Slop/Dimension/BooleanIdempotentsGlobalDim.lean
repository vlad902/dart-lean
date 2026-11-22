module

public import DartLean.Slop.Dimension.BooleanIdempotentsNotHereditary
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.RingTheorems.T_272
public import DartLean.RingProperties.P_63.Def

/-! # A `Set ℕ`-indexed Boolean family of idempotents forces `gl.dim ≥ 2` on both sides

This is the ZFC case `n = 1` of B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A (p. 644) in the setting of Prop. 5 there: a family
`e : Set ℕ → R` with `e (S ∩ T) = e S * e T`, `e ∅ = 0` and `e {i} ≠ 0` (the "characteristic
function" idempotents `e(L)` of Prop. 5, with `e(k) = e {k}`) yields a non-projective left ideal
(`BooleanIdempotents.not_projective`, the explicit left ideal `BooleanIdempotents.I e h1`), so
`gl.dim R ≥ 2`.  The hypotheses are symmetric (the `e S` commute), so the same family in `Rᵐᵒᵖ`
gives `gl.dim Rᵐᵒᵖ ≥ 2`. -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- **Osofsky, `n = 1`**: a `Set ℕ`-indexed Boolean family of idempotents with `e {i} ≠ 0` forces
`2 ≤ l.gl.dim R`. -/
theorem two_le_globalDimension_of_booleanIdempotents (e : Set ℕ → R)
    (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ≠ 0) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  two_le_globalDimension_of_not_projective_ideal R (BooleanIdempotents.not_projective e h1 h2 h3)

/-- **Osofsky, `n = 1`, right side**: the same family forces `2 ≤ r.gl.dim R`. -/
theorem two_le_globalDimension_op_of_booleanIdempotents (e : Set ℕ → R)
    (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ≠ 0) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} Rᵐᵒᵖ :=
  two_le_globalDimension_of_booleanIdempotents (fun S => MulOpposite.op (e S))
    (fun S T => by rw [← MulOpposite.op_mul, ← h1, Set.inter_comm])
    (by simp [h2]) (fun i => by simpa using h3 i)

/-- `¬ P_70.left R` (not left hereditary) forces `2 ≤ l.gl.dim R`. -/
theorem two_le_globalDimension_of_not_P_70_left (h : ¬ P_70.left R) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  two_le_of_not_le_one fun hle => h ((globalDimension_le_one_iff R).mp hle)

/-- `¬ P_70.right R` (not right hereditary) forces `2 ≤ r.gl.dim R`. -/
theorem two_le_globalDimension_op_of_not_P_70_right (h : ¬ P_70.right R) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} Rᵐᵒᵖ :=
  two_le_of_not_le_one fun hle => h ((globalDimension_le_one_iff Rᵐᵒᵖ).mp hle)

/-- The coordinate indicator idempotents `1_S ∈ ∏_ℕ K` form a Boolean family. -/
private theorem pi_indicator_facts (K : Type u) [Ring K] [Nontrivial K] :
    (∀ S T : Set ℕ, (S ∩ T).indicator (1 : ℕ → K) = S.indicator 1 * T.indicator 1) ∧
    (∅ : Set ℕ).indicator (1 : ℕ → K) = 0 ∧ ∀ i, ({i} : Set ℕ).indicator (1 : ℕ → K) ≠ 0 := by
  classical
  refine ⟨fun S T => funext fun n => ?_, Set.indicator_empty _, fun i h => ?_⟩
  · simp only [Set.indicator_apply, Pi.mul_apply, Set.mem_inter_iff, Pi.one_apply]
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp [hS, hT]
  · simpa using congrFun h i

/-- **`2 ≤ l.gl.dim (∏_ℕ K)`** for any nontrivial ring `K` (ZFC; Osofsky, `n = 1`). -/
theorem two_le_globalDimension_pi (K : Type u) [Ring K] [Nontrivial K] :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (ℕ → K) := by
  obtain ⟨h1, h2, h3⟩ := pi_indicator_facts K
  exact two_le_globalDimension_of_booleanIdempotents (fun S => S.indicator (1 : ℕ → K)) h1 h2 h3

/-- **`2 ≤ r.gl.dim (∏_ℕ K)`** for any nontrivial ring `K` (ZFC; Osofsky, `n = 1`). -/
theorem two_le_globalDimension_pi_op (K : Type u) [Ring K] [Nontrivial K] :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (ℕ → K)ᵐᵒᵖ := by
  obtain ⟨h1, h2, h3⟩ := pi_indicator_facts K
  exact two_le_globalDimension_op_of_booleanIdempotents (fun S => S.indicator (1 : ℕ → K)) h1 h2 h3

/-- A left self-injective, non-left-Artinian ring has `2 ≤ l.gl.dim R`: left hereditary + left
self-injective ⟹ semisimple (`T_272`) ⟹ left Artinian. -/
theorem two_le_globalDimension_of_P_80_left (hinj : P_80.left R) (hA : ¬ P_63.left R) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  two_le_globalDimension_of_not_P_70_left fun h => hA <| by
    have : IsSemisimpleRing R := (T_272 (R := R)).mpr ⟨h, hinj⟩
    exact (inferInstance : IsArtinianRing R)

/-- A right self-injective, non-right-Artinian ring has `2 ≤ r.gl.dim R`. -/
theorem two_le_globalDimension_op_of_P_80_right (hinj : P_80.right R) (hA : ¬ P_63.right R) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} Rᵐᵒᵖ :=
  two_le_globalDimension_of_P_80_left (R := Rᵐᵒᵖ) hinj hA

end DartLean
