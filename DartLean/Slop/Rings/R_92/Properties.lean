module

public import DartLean.Slop.Rings.R_91.P_114
public import DartLean.Slop.Rings.R_92.PowerSeries
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Rings.R_91.P_111
public import DartLean.Slop.PowerSeries.PowerSeriesDerivation
public import DartLean.Slop.RingProperties.P_136.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.CommutativeAlgebra.WeakJacobianGlobal
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_92.Def
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Rings.R_91.P_27
public import DartLean.RingProperties.P_37.Def
public import Mathlib.Algebra.GroupWithZero.Idempotent

@[expose] public section

/-! # `R_92`: ring-property facts

Proofs of `P_m` facts about `R_92` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000092` does not have stable range 1** (`PROP_000027`): `evalOneₐ` maps `R_92` onto
`ℝ[x, y]/(x² + y² − 1) = R_91`, stable range 1 passes to quotients (`MP_4_P_27`), and `R_91`
lacks it (`not_P_27_R_91`). -/
@[dart_ring_property]
theorem not_P_27_R_92 : ¬ P_27 R_92 := fun h =>
  not_P_27_R_91 (ImageOf.left_of_MP_4 MP_4_P_27
    ⟨(AdicCompletion.evalOneₐ I_91).toRingHom, AdicCompletion.evalOneₐ_surjective I_91⟩ h)

end

section

/-! ### `RING_000092` is not a unique factorization domain (`PROP_000114`, **lacks**)

DART's stated reason for `RING_000091` is *"the divisor class group is the group of two
elements"*, and the same is true of `R_92`; but no divisor-class-group theory is needed here
either.  `R_92 ≅ R_91⟦T⟧ ≅ S_91⟦T⟧` (`R_92_equivPowerSeries`, `powerSeriesCongr R_91_equivS`),
and in `S_91⟦T⟧` the *constant* power series reproduce the circle relation

  `x² = (1 − y)(1 + y)`,  `(1 − y) + (1 + y) = 2` a unit.

So in a UFD `S_91⟦T⟧` the gcd of the two factors would be a unit and
`exists_associated_pow_of_mul_eq_pow` would give `d` with `d² ~ᵤ (1 − y)`.  Applying the ring
homomorphism `constantCoeff : S_91⟦T⟧ → S_91` (which preserves `Associated`) pushes that down to
`(constantCoeff d)² ~ᵤ (1 − y)` **inside `S_91`**, which `not_associated_sq_um_91`
(`DartLean/Slop/Rings/R_91/P_114.lean`, the degree-parity + formal-reality argument) forbids.

Note the direction of the argument: "`R⟦T⟧` a UFD ⟹ `R` a UFD" is *not* used (and is delicate);
only the single Associated-statement is transported, along the retraction `constantCoeff`.

This cell was open in DART's `RING_000092` row; `false` is the correct value. -/

/-- `S_91⟦T⟧` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_powerSeries_S_91 :
    ¬ UniqueFactorizationMonoid (PowerSeries S_91) := by
  intro hufm
  classical
  let _ : GCDMonoid (PowerSeries S_91) := UniqueFactorizationMonoid.toGCDMonoid _
  set Cm : PowerSeries S_91 := PowerSeries.C (ι_91 um_91) with hCm
  set Cp : PowerSeries S_91 := PowerSeries.C (ι_91 up_91) with hCp
  have hrel : (PowerSeries.C α_91) ^ 2 = Cm * Cp := by
    rw [hCm, hCp, ← map_mul, ← map_pow, alpha_sq_eq]
  have hgcd : IsUnit (gcd Cm Cp) := by
    refine isUnit_of_dvd_unit ?_ (isUnit_two_S_91.map (PowerSeries.C (R := S_91)))
    have h1 := gcd_dvd_left Cm Cp
    have h2 := gcd_dvd_right Cm Cp
    have hsum : Cm + Cp = PowerSeries.C (ι_91 2) := by
      rw [hCm, hCp, ← map_add, ← map_add, um_add_up]
    rw [← hsum]
    exact dvd_add h1 h2
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hgcd (k := 2) hrel.symm
  have hd' := hd.map (PowerSeries.constantCoeff (R := S_91))
  rw [map_pow, hCm, PowerSeries.constantCoeff_C] at hd'
  exact not_associated_sq_um_91 _ hd'

/-- **DART `RING_000092 × PROP_000114`**: `R_92` is not a unique factorization domain. -/
@[dart_ring_property]
theorem not_P_114_R_92 : ¬ P_114 R_92 := by
  rintro h
  obtain ⟨_hcomm, _hdom, hufm⟩ := P_114.well_defined
    (R_92_equivPowerSeries.trans (powerSeriesCongr R_91_equivS)) h
  exact not_uniqueFactorizationMonoid_powerSeries_S_91 hufm

end

section

/-! ### `RING_000092` is a regular ring (`PROP_000116`, **has**)

`R_92 ≅ R_91⟦T⟧` (`R_92_equivPowerSeries`), `R_91` is regular (the affine real conic is smooth,
`R_91_isRegularRing`), and regularity ascends to power series rings
(`PowerSeries.isRegularRing_of_isRegularRing`, `DartLean/Slop/PowerSeries/PowerSeriesRegularRing.lean`).

This cell was open in DART's `RING_000092` row; `true` is the correct value. -/

@[dart_ring_property]
theorem P_116_R_92 : P_116 R_92 := by
  have h : P_116 (PowerSeries R_91) := by
    dsimp [P_116]
    exact ⟨⟨⟨mul_comm⟩⟩, inferInstance⟩
  exact P_116.well_defined R_92_equivPowerSeries.symm h

end

section

attribute [local instance 2000] Ring.toIntAlgebra

/-! ### `RING_000092` is excellent (`PROP_000136`, **has**)

`R_92 ≅ R_91⟦T⟧` (`R_92_equivPowerSeries`) is a quotient of `S = ℝ[x, y]⟦T⟧`, and `S` is
excellent by **Matsumura, *Commutative Algebra*, Theorem 102** and the Remark on p. 287
(`k[X₁, …, Xₙ]⟦Y⟧` is excellent in characteristic zero), formalized as
`P_136_of_derivations_of_ringKrullDim_le`:

* `S` is regular (`PowerSeries.isRegularRing_of_isRegularRing`);
* every residue field `S ⧸ M` is finite over `ℝ`: `T ∈ M` (`X_mem_of_isMaximal`), so `S ⧸ M` is a
  quotient of `ℝ[x, y]`, and Zariski's lemma applies;
* `dim S = dim ℝ[x, y] + 1 = 3` (`PowerSeries.ringKrullDim_of_isNoetherianRing`);
* the derivations `∂/∂x`, `∂/∂y` (coefficientwise, `PowerSeries.mapDerivation`) and `d/dT` kill `ℝ`
  and are dual to `x, y, T`.

Excellence passes to quotients (`MP_4_P_136`). This cell was open in DART's `RING_000092` row. -/

/-- `ℝ[x, y]⟦T⟧`. -/
local notation "S92" => PowerSeries (MvPolynomial (Fin 2) ℝ)

/-- Every residue field of `ℝ[x, y]⟦T⟧` at a maximal ideal is finite over `ℝ`. -/
theorem finite_quotient_maximal_powerSeries_mvPolynomial (M : Ideal S92) (hM : M.IsMaximal) :
    Module.Finite ℝ (S92 ⧸ M) := by
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] S92 ⧸ M :=
    (Ideal.Quotient.mkₐ ℝ M).comp (IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 2) ℝ) S92)
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    change Ideal.Quotient.mk M (PowerSeries.C (PowerSeries.constantCoeff f)) = _
    rw [Ideal.Quotient.eq]
    obtain ⟨g, hg⟩ : PowerSeries.X ∣ PowerSeries.C (PowerSeries.constantCoeff f) - f := by
      rw [PowerSeries.X_dvd_iff]; simp
    rw [hg]
    exact M.mul_mem_right _ (X_mem_of_isMaximal hM)
  let : Field (S92 ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType ℝ (S92 ⧸ M) := Algebra.FiniteType.of_surjective φ hφ
  exact finite_of_finite_type_of_isJacobsonRing ℝ (S92 ⧸ M)

/-- A derivation of `S92` over `R`, viewed over `ℤ` (with the `Ring.toIntAlgebra` instance). -/
private noncomputable def toIntDerivation {R : Type*} [CommSemiring R] [Algebra R S92]
    (D : Derivation R S92 S92) : Derivation ℤ S92 S92 :=
  Derivation.mk' (D.toLinearMap.restrictScalars ℤ) D.leibniz

@[simp]
private theorem toIntDerivation_apply {R : Type*} [CommSemiring R] [Algebra R S92]
    (D : Derivation R S92 S92) (f : S92) : toIntDerivation D f = D f := rfl

/-- **Matsumura, Remark on p. 287**: `ℝ[x, y]⟦T⟧` is excellent. -/
theorem P_136_powerSeries_mvPolynomial_fin_two_real : P_136 S92 := by
  let δ : Fin 3 → Derivation ℤ S92 S92 := ![
    toIntDerivation (PowerSeries.mapDerivation (MvPolynomial.pderiv 0)),
    toIntDerivation (PowerSeries.mapDerivation (MvPolynomial.pderiv 1)),
    toIntDerivation (PowerSeries.derivative (R := MvPolynomial (Fin 2) ℝ))]
  let x : Fin 3 → S92 := ![PowerSeries.C (MvPolynomial.X 0), PowerSeries.C (MvPolynomial.X 1),
    PowerSeries.X]
  refine P_136_of_derivations_of_ringKrullDim_le (k := ℝ) (n := 3)
    finite_quotient_maximal_powerSeries_mvPolynomial ?_ δ ?_ x ?_
  · rw [PowerSeries.ringKrullDim_of_isNoetherianRing, ringKrullDim_mvPolynomial_fin_two_real]
    norm_num
  · intro i c
    have hc : algebraMap ℝ S92 c = PowerSeries.C (MvPolynomial.C c) := by
      simp [PowerSeries.algebraMap_apply]
    rw [hc]
    fin_cases i <;> simp [δ]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [δ, x, MvPolynomial.pderiv_X]

/-- **`RING_000092` is excellent** (`PROP_000136`). -/
@[dart_ring_property]
theorem P_136_R_92 : P_136 R_92 := by
  have hsurj : Function.Surjective
      (R_92_equivPowerSeries.symm.toRingHom.comp (PowerSeries.map π_91) : S92 →+* R_92) :=
    R_92_equivPowerSeries.symm.surjective.comp
      (PowerSeries.map_surjective _ π_91_surjective)
  exact ImageOf.left_of_MP_4 MP_4_P_136 ⟨_, hsurj⟩ P_136_powerSeries_mvPolynomial_fin_two_real

end

section

/-- The `I`-adic completion of `ℝ[x, y]` is uncountable: the constants `ℝ` already inject into
its first stage `ℝ[x, y]/(x² + y² − 1)`. -/
@[dart_ring_property]
theorem not_P_149_R_92 : ¬ P_149 R_92 := by
  dsimp [P_149]
  exact R_92_not_countable

end

/-- **`PROP_000037` (strongly connected) for `RING_000092`**. -/
@[dart_ring_property]
theorem P_37_R_92 : P_37 R_92 := by
  have : IsDomain R_92 := R_92_isDomain
  exact fun _ he => IsIdempotentElem.iff_eq_zero_or_one.mp he

end DartLean
