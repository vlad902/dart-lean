module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_148.Def
public import DartLean.Slop.Rings.R_158.Properties
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.RingProperties.P_43.Def

@[expose] public section

/-! # `R_148`: ring-property facts

Proofs of `P_m` facts about `R_148` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `R_148` is infinite: it maps onto `T = R_158` by taking the constant coefficient, and `T`
maps onto `ℚ` by the constant-term map `constantCoeffQuot`. -/
instance : Infinite R_148 := by
  have h1 : Function.Surjective (constantCoeffQuot ∘
      (DartLean.SkewPolynomial.constantCoeffHom (R := R_158) :
        SkewPolynomial R_158 → R_158)) := by
    refine Function.Surjective.comp (fun q => ⟨R_158.mk (MvPolynomial.C q), ?_⟩)
      R_148.constantCoeffHom_surjective
    rw [constantCoeffQuot_mk, MvPolynomial.constantCoeff_C]
  exact Infinite.of_surjective _ h1

/-- **`PROP_000043` (finite) fails for `RING_000148`.**  DART's reason is "there are at least
infinitely many indeterminates"; formalized through the composite surjection
`R_148 ↠ T ↠ ℚ` (constant coefficient in the skew variable, then constant term in the `xᵢ`),
which already forces `R_148` to be infinite. -/
@[dart_ring_property]
theorem not_P_43_R_148 : ¬ P_43 R_148 := by
  dsimp [P_43]
  exact not_finite_iff_infinite.mpr inferInstance

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000148` (Ram's Ore extension
ring), with reason "countably many indeterminates and a countable field": `R_148 = T[x; σ]` is
`SkewMonoidAlgebra T (Multiplicative ℕ)`, i.e. finitely supported functions `ℕ → T`, and
`T = R_158` is countable. -/
@[dart_ring_property]
theorem P_149_R_148 : P_149 R_148 := by
  dsimp [P_149, R_148]
  have hT : Countable R_158 := P_149_R_158
  have hm : Countable (Multiplicative ℕ) := inferInstanceAs (Countable ℕ)
  have : Countable (Multiplicative ℕ →₀ R_158) := inferInstance
  exact Function.Injective.countable
    (f := (SkewMonoidAlgebra.coeff : SkewMonoidAlgebra R_158 (Multiplicative ℕ) → _))
    SkewMonoidAlgebra.coeff_injective

end

end DartLean
