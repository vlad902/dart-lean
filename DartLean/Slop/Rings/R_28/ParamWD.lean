module

public import DartLean.Slop.Rings.R_28.RatFuncCoeffTwist
public import DartLean.Slop.Rings.R_156.Properties
public import DartLean.Slop.OreExtension.WeylAlgebraField

@[expose] public section

namespace DartLean

section

/-! ### Coefficientwise derivations of a cyclic algebra `(K/F, σ, u)`

A derivation `δ` of the field `K` commuting with `σ` and killing `u` extends to
`Cyclic3 K σ u = K ⊕ K x ⊕ K x²` by `δ (c₀ + c₁ x + c₂ x²) = δc₀ + δc₁ x + δc₂ x²`. -/

namespace Cyclic3

variable {K : Type*} [Field K] {σ : K →+* K} {u : K} [IsCyclic3 K σ u]

/-- The coefficientwise derivation `δ` on `(K/F, σ, u)`. -/
def coeffDeriv (δ : RingDerivation K) (hσ : ∀ a, δ (σ a) = σ (δ a)) (hu : δ u = 0) :
    RingDerivation (Cyclic3 K σ u) where
  toFun a := mk fun i => δ (a.coeff i)
  map_add' a b := by ext i; simp
  leibniz' a b := by
    ext i
    fin_cases i <;>
      simp [δ.leibniz, hu, hσ] <;> ring

theorem coeff_coeffDeriv (δ : RingDerivation K) (hσ : ∀ a, δ (σ a) = σ (δ a)) (hu : δ u = 0)
    (a : Cyclic3 K σ u) (i : Fin 3) : (coeffDeriv δ hσ hu a).coeff i = δ (a.coeff i) := rfl

theorem coeffDeriv_ι (δ : RingDerivation K) (hσ : ∀ a, δ (σ a) = σ (δ a)) (hu : δ u = 0)
    (c : K) : coeffDeriv δ hσ hu (ι c) = ι (δ c) := by
  ext i
  fin_cases i <;> simp [coeff_coeffDeriv, ι, ιFun]

end Cyclic3

end


universe u

-- Same canonical `ℤ`-algebra structure as in `R_28/Def.lean`.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # The member WD: `k = D(t) = (K₁₅₆(t)/ℚ(t), σ, 2)` with `d/dt` on the coefficients

`L = K₁₅₆(t)` (as `R_28.WitK K156`), `σ_L` = `σ₁₅₆` on the coefficients, and
`k = Cyclic3 L σ_L 2 = D ⊗_ℚ ℚ(t)` with `D = RING_000156`.  `2` is not a norm from `L`
(`RatFuncTwist.norm_ne`, from `two_not_norm`), so `k` is a division ring
(`Cyclic3.isUnit_of_ne_zero`), hence simple.  `d/dt` commutes with `σ_L` and kills `2`, so it
extends coefficientwise to `k` (`Cyclic3.coeffDeriv`); it is non-inner because it moves the central
element `t`. -/

namespace R_28

/-- `K₁₅₆(t)` in `Type u`. -/
abbrev LWD : Type u := WitK.{u} K156

/-- `σ₁₅₆` on the coefficients of `K₁₅₆(t)`. -/
noncomputable def σWD : LWD.{u} →+* LWD.{u} :=
  (ULift.ringEquiv (R := RatFunc K156)).symm.toRingHom.comp
    ((RatFuncTwist.σR σ156).comp (ULift.ringEquiv (R := RatFunc K156)).toRingHom)

theorem σWD_apply (a : LWD.{u}) : σWD a = ULift.up (RatFuncTwist.σR σ156 a.down) := rfl

instance : IsCyclic3 LWD.{u} σWD (2 : LWD.{u}) where
  σ_cube a := by
    simp only [σWD_apply]
    exact congrArg ULift.up (RatFuncTwist.σR_cube σ156 a.down)
  σ_u := map_ofNat _ 2

/-- `K₁₅₆ → K₁₅₆(t)`. -/
noncomputable def iWD : K156 →+* LWD.{u} :=
  (ULift.ringEquiv (R := RatFunc K156)).symm.toRingHom.comp (algebraMap K156 (RatFunc K156))

theorem σWD_iWD (a : K156) : σWD (iWD.{u} a) = iWD (σ156 a) := by
  change ULift.up (RatFuncTwist.σR σ156 (algebraMap K156 (RatFunc K156) a)) = ULift.up _
  rw [RatFuncTwist.σR_C]

theorem norm_ne_two_WD (μ : LWD.{u}) : μ * σWD μ * σWD (σWD μ) ≠ 2 := by
  intro h
  apply RatFuncTwist.norm_ne σ156 2 two_not_norm μ.down
  have := congrArg ULift.down h
  simpa [σWD_apply, map_ofNat] using this

theorem witDerivK_apply (K : Type) [Field K] (a : WitK.{u} K) :
    witDerivK.{u} K a = ULift.up (ratRingDerivK K a.down) := rfl

theorem witDerivK_σWD (a : LWD.{u}) : witDerivK K156 (σWD a) = σWD (witDerivK K156 a) := by
  rw [witDerivK_apply, witDerivK_apply, σWD_apply, σWD_apply]
  exact congrArg ULift.up (RatFuncTwist.σR_deriv σ156 a.down)

theorem witDerivK_two : witDerivK.{u} K156 (2 : LWD.{u}) = 0 := by
  rw [show (2 : LWD.{u}) = ((2 : ℕ) : LWD.{u}) by norm_num, RingDerivation.map_natCast]

/-- `D(t) = (K₁₅₆(t), σ, 2)`. -/
abbrev kWD : Type u := Cyclic3 LWD.{u} σWD (2 : LWD.{u})

/-- `d/dt` on `D(t)`, coefficientwise. -/
noncomputable def dWD : RingDerivation kWD.{u} :=
  Cyclic3.coeffDeriv (witDerivK K156) witDerivK_σWD witDerivK_two

theorem isUnit_kWD (a : kWD.{u}) (ha : a ≠ 0) : IsUnit a :=
  Cyclic3.isUnit_of_ne_zero norm_ne_two_WD a ha

instance : NoZeroDivisors kWD.{u} where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨v, rfl⟩ := isUnit_kWD a ha
      simpa using congrArg (fun y => (↑v⁻¹ : kWD.{u}) * y) h

instance : IsSimpleRing kWD.{u} := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  obtain ⟨v, rfl⟩ := isUnit_kWD x hx0'
  have := I.mul_mem_left (↑v⁻¹ : kWD.{u}) _ hxI
  rwa [Units.inv_mul] at this

instance : CharZero kWD.{u} :=
  (RingHom.charZero_iff (ϕ := (Cyclic3.ι : LWD.{u} →+* kWD.{u})) Cyclic3.ι_injective).mp
    inferInstance

theorem not_isInner_dWD : ¬ dWD.{u}.IsInner := by
  rintro ⟨c, hc⟩
  let t : LWD.{u} := ULift.up RatFunc.X
  have hσt : σWD t = t := by
    rw [σWD_apply]
    exact congrArg ULift.up (RatFuncTwist.σR_X σ156)
  have hdt : witDerivK.{u} K156 t = 1 := by
    rw [witDerivK_apply]
    exact congrArg ULift.up (ratRingDerivK_X K156)
  have h := hc (Cyclic3.ι t)
  rw [dWD, Cyclic3.coeffDeriv_ι, hdt, map_one, Cyclic3.ι_comm hσt c, sub_self] at h
  exact one_ne_zero h

end R_28

/-- **WD** `= (D(t), d/dt)`, `D = RING_000156`. -/
noncomputable def R_28.paramWD : R_28.Param.{u} where
  k := R_28.kWD.{u}
  algebra := R_28.ratAlgebra ((Cyclic3.ι : R_28.LWD.{u} →+* R_28.kWD.{u}).comp
    (algebraMap ℚ R_28.LWD.{u}))
  d := R_28.dWD.{u}
  not_inner := R_28.not_isInner_dWD.{u}
  dSimple := R_28.dSimple_of_isSimpleRing _

end DartLean
