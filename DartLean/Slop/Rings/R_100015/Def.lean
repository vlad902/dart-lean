module

public import DartLean.Slop.Rings.R_25.Properties
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingTheorems.T_585
public import DartLean.Slop.RingTheorems.T_265
public import DartLean.Slop.RingTheorems.T_83
public import DartLean.Slop.RingTheorems.T_211
public import DartLean.Slop.RingTheorems.T_198
public import DartLean.Slop.RingTheorems.T_458
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_98
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.Framework.CenterMetaProperty
public import Mathlib.Tactic.ReduceModChar

/-! # `R_100015`: the center of `𝔽₂[Q₈]` (`R_25`)

`R_100015.s₁` and `R_100015.s₂` are central class sums of `Q₈` in `R_25`
(`s₁_central`, `s₂_central`), giving elements `c₁`, `c₂` of the center
`R_100015 = Subring.center R_25` with `c₁_ne_c₂`. `R_100015` is a commutative Artinian local
ring (`P_1_C`, `P_63_left_C`, `P_23_C`) on which `P_105.left` and `P_95.left` fail
(`not_P_105_C`, `not_P_95_C`).
The other `not_P_<n>_C` theorems follow from logic rules `T_<n>`. The file ends with
`not_MP_10_of_R_25`: a property that `R_25` has but `R_100015` lacks refutes `MP_10`.
-/

@[expose] public section

namespace DartLean

/-- `R_100015`: the centre of `R_25 = 𝔽₂[Q₈]`. -/
abbrev R_100015 : Type := Subring.center R_25

namespace R_100015

open MonoidAlgebra QuaternionGroup R_25.Aux

/-- The class sum `a + a³` of `Q₈`, i.e. `a · τ`. -/
noncomputable def s₁ : A := single (a 1) 1 + single (a 3) 1

/-- The class sum `x + x a²` of `Q₈`, i.e. `x · τ`. -/
noncomputable def s₂ : A := single (xa 0) 1 + single (xa 2) 1

theorem s₁_eq : s₁ = single (a 1) 1 * τ := by
  rw [s₁, τ, mul_add, mul_one, single_mul_single, mul_one]
  rfl

theorem s₂_eq : s₂ = single (xa 0) 1 * τ := by
  rw [s₂, τ, mul_add, mul_one, single_mul_single, mul_one]
  rfl

/-- A central element's coefficients are conjugation invariant. -/
theorem coeff_conj {c : A} (hc : ∀ y : A, y * c = c * y) (g h : QuaternionGroup 2) :
    c.coeff (g⁻¹ * h) = c.coeff (h * g⁻¹) := by
  have := congrArg (fun x : A => x.coeff h) (hc (single g 1))
  simpa using this

/-- **Key identity**: for central `c`, `c τ = ε(c) τ`. -/
theorem mul_τ {c : A} (hc : ∀ y : A, y * c = c * y) : c * τ = aug c • τ := by
  have e1 : c.coeff (a 3) = c.coeff (a 1) := by
    have := coeff_conj hc (xa 0) (xa 3)
    rwa [show ((xa 0)⁻¹ * xa 3 : QuaternionGroup 2) = a 3 by decide,
      show (xa 3 * (xa 0)⁻¹ : QuaternionGroup 2) = a 1 by decide] at this
  have e2 : c.coeff (xa 2) = c.coeff (xa 0) := by
    have := coeff_conj hc (a 1) (xa 1)
    rwa [show ((a 1)⁻¹ * xa 1 : QuaternionGroup 2) = xa 2 by decide,
      show (xa 1 * (a 1)⁻¹ : QuaternionGroup 2) = xa 0 by decide] at this
  have e3 : c.coeff (xa 3) = c.coeff (xa 1) := by
    have := coeff_conj hc (a 1) (xa 2)
    rwa [show ((a 1)⁻¹ * xa 2 : QuaternionGroup 2) = xa 3 by decide,
      show (xa 2 * (a 1)⁻¹ : QuaternionGroup 2) = xa 1 by decide] at this
  have haug : aug c = ∑ u, c.coeff u := by
    rw [aug_apply]; exact Finsupp.sum_fintype _ _ (by simp)
  rw [sum_q8] at haug
  have hτ : ∀ g, τ.coeff g = (if (1 : QuaternionGroup 2) = g then 1 else 0)
      + (if z = g then 1 else 0) := by
    intro g
    rw [τ, coeff_add, Finsupp.add_apply, coeff_single]
    change (Finsupp.single (1 : QuaternionGroup 2) (1 : ZMod 2)) g + _ = _
    rw [Finsupp.single_apply, Finsupp.single_apply]
  have hL : ∀ g, (c * τ).coeff g = c.coeff g + c.coeff (g * a 2) := by
    intro g
    rw [τ, mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, mul_one,
      show z⁻¹ = a 2 by decide]
  apply ext_coeff
  intro g
  rw [hL, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hτ, haug, e1, e2, e3]
  revert g
  refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [a_mul_a, xa_mul_a, show (0 + 2 : ZMod 4) = 2 by decide,
      show (1 + 2 : ZMod 4) = 3 by decide, show (2 + 2 : ZMod 4) = 0 by decide,
      show (3 + 2 : ZMod 4) = 1 by decide, e1, e2, e3]
    simp +decide only [reduceIte]
    ring_nf
    reduce_mod_char


/-- The sum of the two elements of a two-element conjugacy class is central. -/
theorem pair_central {p q : QuaternionGroup 2}
    (h : ∀ n : QuaternionGroup 2, (n * p = p * n ∧ n * q = q * n) ∨ (n * p = q * n ∧ n * q = p * n))
    (y : A) : y * (single p 1 + single q 1) = (single p 1 + single q 1) * y := by
  induction y using MonoidAlgebra.induction_on with
  | of n =>
      simp only [of_apply, mul_add, add_mul, single_mul_single, mul_one]
      rcases h n with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
  | add y₁ y₂ h₁ h₂ => rw [add_mul, h₁, h₂, ← mul_add]
  | smul r y h => rw [smul_mul_assoc, mul_smul_comm, h]

theorem s₁_central (y : A) : y * s₁ = s₁ * y := pair_central (by decide) y

theorem s₂_central (y : A) : y * s₂ = s₂ * y := pair_central (by decide) y

theorem zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide

/-- For central `c`, `c s = ε(c) s` whenever `s = g τ`. -/
theorem mul_single_τ {c : A} (hc : ∀ y : A, y * c = c * y) (g : QuaternionGroup 2) :
    c * (single g 1 * τ) = 0 ∨ c * (single g 1 * τ) = single g 1 * τ := by
  rw [← mul_assoc, ← hc, mul_assoc, mul_τ hc, mul_smul_comm]
  rcases zmod2_cases (aug c) with h | h <;> rw [h]
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

theorem s₁_coeff : s₁.coeff (a 1) = 1 := by
  simp +decide [s₁, coeff_single]

theorem s₂_coeff : s₂.coeff (a 1) = 0 := by
  simp +decide [s₂, coeff_single]

theorem s₁_ne_zero : s₁ ≠ 0 := fun h => by
  have := s₁_coeff; rw [h] at this; simp at this

theorem s₂_ne_zero : s₂ ≠ 0 := fun h => by
  have h2 : s₂.coeff (xa 0) = 1 := by simp +decide [s₂, coeff_single]
  rw [h] at h2; simp at h2

theorem s₁_ne_s₂ : s₁ ≠ s₂ := fun h => by
  have := s₁_coeff; rw [h, s₂_coeff] at this; exact zero_ne_one this

/-- `s₁` as an element of the centre. -/
noncomputable def c₁ : R_100015 := ⟨s₁, Subring.mem_center_iff.mpr s₁_central⟩

/-- `s₂` as an element of the centre. -/
noncomputable def c₂ : R_100015 := ⟨s₂, Subring.mem_center_iff.mpr s₂_central⟩

/-- View an element of `R_25` in `A`. -/
def toA (x : R_25) : A := x

theorem central_of_mem (c : R_100015) : ∀ y : A, y * toA c.val = toA c.val * y :=
  Subring.mem_center_iff.mp c.property

theorem mul_c₁ (c : R_100015) : c * c₁ = 0 ∨ c * c₁ = c₁ := by
  rcases mul_single_τ (central_of_mem c) (a 1) with h | h
  · left; apply Subtype.ext; change toA c.val * s₁ = 0; rw [s₁_eq]; exact h
  · right; apply Subtype.ext; change toA c.val * s₁ = s₁; rw [s₁_eq]; exact h

theorem mul_c₂ (c : R_100015) : c * c₂ = 0 ∨ c * c₂ = c₂ := by
  rcases mul_single_τ (central_of_mem c) (xa 0) with h | h
  · left; apply Subtype.ext; change toA c.val * s₂ = 0; rw [s₂_eq]; exact h
  · right; apply Subtype.ext; change toA c.val * s₂ = s₂; rw [s₂_eq]; exact h

theorem c₁_ne_zero : c₁ ≠ 0 := fun h => s₁_ne_zero (congrArg Subtype.val h)

theorem c₂_ne_zero : c₂ ≠ 0 := fun h => s₂_ne_zero (congrArg Subtype.val h)

theorem c₁_ne_c₂ : c₁ ≠ c₂ := fun h => s₁_ne_s₂ (congrArg Subtype.val h)

instance : IsLocalRing R_100015 :=
  have : IsLocalRing R_25 := P_23_R_25
  isLocalRing_center

/-- **The centre of `𝔽₂[Q₈]` is not uniform**: `(c₁) ∩ (c₂) = 0`. -/
theorem not_P_105_C : ¬ P_105.left R_100015 := by
  rintro ⟨-, h⟩
  refine h (Ideal.span {c₁}) (Ideal.span {c₂}) (by simpa using c₁_ne_zero)
    (by simpa using c₂_ne_zero) (eq_bot_iff.mpr fun x hx => ?_)
  obtain ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩ := And.intro (Ideal.mem_span_singleton'.mp hx.1)
    (Ideal.mem_span_singleton'.mp hx.2)
  rw [Ideal.mem_bot]
  rcases mul_c₁ u with h1 | h1
  · exact h1
  · rcases mul_c₂ v with h2 | h2
    · rw [← hv, h2]
    · exact absurd (h1.symm.trans (hv.symm.trans h2)) c₁_ne_c₂


theorem aug_eq_zero_of_mul_c₁ {c : R_100015} (h : c * c₁ = 0) : aug (toA c.val) = 0 := by
  have h' : toA c.val * (single (a 1) 1 * τ) = 0 := by
    rw [← s₁_eq]; exact congrArg Subtype.val h
  rw [← mul_assoc, ← central_of_mem, mul_assoc, mul_τ (central_of_mem c), mul_smul_comm,
    ← s₁_eq] at h'
  rcases zmod2_cases (aug (toA c.val)) with h0 | h0
  · exact h0
  · rw [h0, one_smul] at h'; exact absurd h' s₁_ne_zero

theorem mul_c₂_eq_zero_of_aug {c : R_100015} (h : aug (toA c.val) = 0) : c * c₂ = 0 := by
  apply Subtype.ext
  change toA c.val * s₂ = 0
  rw [s₂_eq, ← mul_assoc, ← central_of_mem, mul_assoc, mul_τ (central_of_mem c), h, zero_smul,
    mul_zero]

/-- A linear map `R a → R` with `a ↦ b`, whenever `ann a ⊆ ann b` (commutative `R`). -/
theorem exists_linearMap_span {R : Type*} [CommRing R] (x y : R)
    (h : ∀ r : R, r * x = 0 → r * y = 0) :
    ∃ f : (Ideal.span {x} : Ideal R) →ₗ[R] R, f ⟨x, Ideal.subset_span rfl⟩ = y := by
  set q : R →ₗ[R] (Ideal.span {x} : Ideal R) :=
    LinearMap.toSpanSingleton R _ ⟨x, Ideal.subset_span rfl⟩ with hq
  have hsurj : Function.Surjective q := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨r, rfl⟩
  have hker : LinearMap.ker q ≤ LinearMap.ker (LinearMap.toSpanSingleton R R y) := by
    intro r hr
    rw [LinearMap.mem_ker] at hr ⊢
    have : r * x = 0 := congrArg Subtype.val hr
    simpa using h r this
  refine ⟨((LinearMap.ker q).liftQ _ hker).comp
    (q.quotKerEquivOfSurjective hsurj).symm.toLinearMap, ?_⟩
  have h1 : q 1 = ⟨x, Ideal.subset_span rfl⟩ := by rw [hq]; simp
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← h1,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  simp

/-- **The centre of `𝔽₂[Q₈]` is not principally injective**: `c₁ ↦ c₂` does not extend. -/
theorem not_P_95_C : ¬ P_95.left R_100015 := by
  intro hP
  obtain ⟨f, hf⟩ := exists_linearMap_span c₁ c₂
    (fun r hr => mul_c₂_eq_zero_of_aug (aug_eq_zero_of_mul_c₁ hr))
  obtain ⟨g, hg⟩ := hP c₁ f
  have h1 := hg c₁ (Ideal.subset_span rfl)
  rw [hf, show c₁ = c₁ • (1 : R_100015) by rw [smul_eq_mul, mul_one], map_smul, smul_eq_mul,
    mul_comm] at h1
  rcases mul_c₁ (g 1) with h | h
  · exact c₂_ne_zero (h1.symm.trans h)
  · exact c₁_ne_c₂ (h.symm.trans h1)


/-! ### Rule-derived failures on the centre -/

theorem P_1_C : P_1 R_100015 := (inferInstance : IsMulCommutative R_100015)

theorem P_63_left_C : P_63.left R_100015 := (inferInstance : IsArtinianRing R_100015)

theorem P_63_right_C : P_63.right R_100015 :=
  RingProperty.right_of_isMulCommutative P_1_C P_63_left_C

theorem P_64_left_C : P_64.left R_100015 := T_9 P_63_left_C

theorem P_20_C : P_20 R_100015 := T_8 (Or.inl P_63_left_C)

theorem P_82_right_C : P_82.right R_100015 := (T_94 P_20_C).2

theorem P_23_C : P_23 R_100015 := (inferInstance : IsLocalRing R_100015)

theorem P_37_C : P_37 R_100015 := T_98 P_23_C

theorem P_101_left_C : P_101.left R_100015 := isEssential_socle_of_isArtinianRing R_100015

theorem not_P_98_C : ¬ P_98.left R_100015 := fun h => not_P_105_C (T_270 ⟨P_101_left_C, h⟩)

theorem not_P_178_C : ¬ P_178 R_100015 := fun h =>
  not_P_98_C (T_585 ⟨P_1_C, h, Or.inl P_63_left_C⟩).1

theorem not_P_19_C : ¬ P_19 R_100015 := fun h => not_P_98_C (T_265 ⟨P_1_C, P_23_C, h⟩).1

theorem not_P_18_C : ¬ P_18 R_100015 := fun h => not_P_19_C h.1

theorem not_P_80_C : ¬ P_80.left R_100015 := fun h => not_P_19_C ⟨P_64_left_C, h⟩

theorem not_P_78_C : ¬ P_78.left R_100015 := fun h => not_P_80_C (T_83.mp h).2

theorem not_P_79_C : ¬ P_79.left R_100015 := fun h => not_P_19_C (T_256.mpr ⟨P_63_right_C, h⟩)

theorem not_P_91_C : ¬ P_91.left R_100015 := fun h => not_P_19_C
  (T_80.mpr ⟨⟨P_63_left_C, P_63_right_C⟩, ⟨h, RingProperty.right_of_isMulCommutative P_1_C h⟩⟩)

theorem not_P_102_C : ¬ P_102.{0}.left R_100015 := fun h => not_P_19_C
  (T_211 ⟨Or.inl P_64_left_C, h, RingProperty.right_of_isMulCommutative P_1_C h⟩)

theorem not_P_106_C : ¬ P_106.left R_100015 := fun h => not_P_19_C
  (T_198 ⟨⟨h, RingProperty.right_of_isMulCommutative P_1_C h⟩, P_82_right_C⟩)

theorem not_P_110_C : ¬ P_110.left R_100015 := fun h => not_P_105_C
  ((RingProperty.left_iff_right_of_isMulCommutative P_1_C).mpr
    (T_458.mp ⟨RingProperty.right_of_isMulCommutative P_1_C h, P_37_C⟩))

theorem not_P_109_C : ¬ P_109.left R_100015 := fun h => not_P_110_C (T_157 h)

theorem not_P_92_C : ¬ P_92.left R_100015 := fun h => not_P_109_C (T_138 h)

theorem not_P_108_C : ¬ P_108.left R_100015 := fun h => not_P_95_C (T_160 h)

theorem not_P_107_C : ¬ P_107.left R_100015 := fun h => not_P_80_C (T_463 ⟨P_20_C, h⟩)

/-! ### Packaging for `MP_10` -/

/-- `Z(ULift R_25) ≅ ULift Z(R_25)`. -/
noncomputable def centerULiftEquiv.{u} : Subring.center (ULift.{u} R_25) ≃+* ULift.{u} R_100015 :=
  (Subring.centerCongr (ULift.ringEquiv (R := R_25))).trans (ULift.ringEquiv (R := R_100015)).symm

/-- **Generic refutation of `MP_10`** from `𝔽₂[Q₈]`: any property that `R_25` has but its
centre lacks is not inherited by centres. -/
theorem not_MP_10_of_R_25.{u} {P : RingProperty.{u}} (h1 : P.left (ULift.{u} R_25))
    (h2 : ¬ P.left (ULift.{u} R_100015)) : ¬ MP_10.{u} P := fun h =>
  h2 (P.well_defined centerULiftEquiv (h h1))

end R_100015

end DartLean
