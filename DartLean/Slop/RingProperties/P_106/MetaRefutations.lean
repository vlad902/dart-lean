module

public import DartLean.Slop.Rings.R_100200.QuadrantCrossWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_12.P_generated
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Rings.R_100177.Def
public import DartLean.Slop.CSContinuous.MatrixPolyNotQuasiContinuous
public import DartLean.Slop.Rings.R_52.EvConstBooleanWitness
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Rings.R_1.ULift
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_106`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000106` (Ikeda-Nakayama) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_106` (`NakayamaCycle.P_106_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_106_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_106.{u} : ¬ MP_7.{u} P_106 :=
  R_217_cornerOf_nakA.not_MP_7 (P_106.ulift_iff.mpr NakayamaCycle.P_106_left_nakA)
    (fun h => not_P_106_left_R_217 (P_106.ulift_iff.mp h))

/-- `PROP_000106` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_106.{u} : ¬ MP_10.{u} P_106 :=
  R_100015.not_MP_10_of_R_25 (P_106.ulift_iff.mpr P_106_left_R_25)
    (fun h => R_100015.not_P_106_C (P_106.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000106` does not satisfy `METAPROP_000009` (localization).
`B = ∏_{2^{<ω}} 𝔽₂` (indexed by the nodes of the binary tree) is Ikeda–Nakayama, a product of
domains; its localization at the indicators of cofinite sets is `P(2^{<ω})/fin`, which is not:
the branch ideals of the eventually-`false` branches and of the remaining branches are orthogonal
but cannot be separated (a diagonal / Baire-category argument; no Hausdorff gap needed).
Engine: `DartLean/Slop/Rings/R_100177/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_106.{u} : ¬ MP_9.{u} P_106 :=
  fun h => R_100177.not_P_106_T (h R_100177.S R_100177.P_106_B)

section

universe u

/-- **`M₂(R)` is not a left Ikeda–Nakayama ring**, for any commutative ring `R` in which `2` is a
non-zero-divisor and `-2` never has `1` in its image (e.g. `R = ℤ`).

The two left ideals are `R·!![1,0;0,0]` and `R·!![1,2;0,0]`; they meet in `0`, but `1` is not a
sum of an element killing the first and one killing the second. -/
theorem not_P_106_matrix_two (R : Type u) [CommRing R]
    (hcancel : ∀ z : R, 2 * z = 0 → z = 0) (hodd : ∀ z : R, -2 * z ≠ 1) :
    ¬ P_106.left (Matrix (Fin 2) (Fin 2) R) := by
  dsimp [P_106, RingProperty.left]
  intro h
  -- The intersection of the two principal left ideals is `⊥`.
  have hinf : ∀ X ∈ Ideal.span {(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)} ⊓
      Ideal.span {(!![1, 2; 0, 0] : Matrix (Fin 2) (Fin 2) R)},
      X * (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
    intro X hX
    rw [Submodule.mem_inf] at hX
    obtain ⟨M, hM⟩ := Submodule.mem_span_singleton.mp hX.1
    obtain ⟨N, hN⟩ := Submodule.mem_span_singleton.mp hX.2
    rw [smul_eq_mul] at hM hN
    rw [mul_one]
    have h1 : ∀ i, X i 1 = 0 := by
      intro i; rw [← hM]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hN0 : ∀ i, X i 0 = N i 0 := by
      intro i; rw [← hN]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hN1 : ∀ i, X i 1 = 2 * N i 0 := by
      intro i; rw [← hN]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h0 : ∀ i, X i 0 = 0 := by
      intro i
      rw [hN0 i]
      exact hcancel _ (by rw [← hN1 i, h1 i])
    ext i j
    fin_cases j
    · simpa using h0 i
    · simpa using h1 i
  obtain ⟨b, c, hb, hc, heq⟩ :=
    (h (Ideal.span {(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)})
      (Ideal.span {(!![1, 2; 0, 0] : Matrix (Fin 2) (Fin 2) R)}) 1).mp hinf
  have hbE : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) * b = 0 :=
    hb _ (Submodule.mem_span_singleton_self _)
  have hcD : (!![1, 2; 0, 0] : Matrix (Fin 2) (Fin 2) R) * c = 0 :=
    hc _ (Submodule.mem_span_singleton_self _)
  have hb00 : b 0 0 = 0 := by
    have := congrFun (congrFun hbE 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc00 : c 0 0 + 2 * c 1 0 = 0 := by
    have := congrFun (congrFun hcD 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hone : (1 : R) = b 0 0 + c 0 0 := by
    have := congrFun (congrFun heq 0) 0
    simpa using this
  rw [hb00, zero_add] at hone
  rw [← hone] at hc00
  exact hodd (c 1 0) (by linear_combination -hc00)

/-- `IntWitness = ULift ℤ` (`DartLean/Slop/Rings/R_1/ULift.lean`), the witness ring for the
`MP_1`/`MP_2` refutations below, has no zero divisors. -/
theorem IntWitness.noZeroDivisors :
    ∀ x y : IntWitness.{u}, x * y = 0 → x = 0 ∨ y = 0 := by
  intro x y h
  rw [ULift.ext_iff] at h
  simp only [ULift.mul_down, ULift.zero_down] at h
  rcases mul_eq_zero.mp h with h | h
  · left; exact ULift.ext (by simpa using h)
  · right; exact ULift.ext (by simpa using h)

theorem IntWitness.two_cancel : ∀ z : IntWitness.{u}, 2 * z = 0 → z = 0 := by
  have h2 : (2 : IntWitness.{u}).down = 2 := rfl
  intro z h
  rw [ULift.ext_iff] at h ⊢
  simp only [ULift.mul_down, ULift.zero_down, h2] at h ⊢
  omega

theorem IntWitness.neg_two_mul_ne_one : ∀ z : IntWitness.{u}, -2 * z ≠ 1 := by
  have h2 : (2 : IntWitness.{u}).down = 2 := rfl
  intro z h
  rw [ULift.ext_iff] at h
  simp only [ULift.mul_down, ULift.one_down, ULift.neg_down, h2] at h
  omega

/-- **`ULift ℤ` is a left Ikeda–Nakayama ring**, being a commutative domain. -/
theorem P_106_intWitness : P_106.left IntWitness.{u} :=
  P_106_of_noZeroDivisors _ IntWitness.noZeroDivisors

end

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  Witness `M₂(ℚ) = R_12 ⟨2⟩` (semisimple, IN, `P_106_left_R_12`; quasi-continuous by
`T_158`).  In `M₂(ℚ)[X] ≅ M₂(ℚ[X])` and `M₂(ℚ)⟦X⟧ ≅ M₂(ℚ⟦X⟧)` the idempotents `!![1,0;0,0]` and
`!![1,X;0,0]` generate independent left ideals whose sum is not a summand, so these rings are not
quasi-continuous, hence (`T_158`) not IN (`DartLean/Slop/CSContinuous/MatrixPolyNotQuasiContinuous.lean`). -/

/-- `MP_12` fails for `PROP_000106` (Ikeda–Nakayama). -/
@[dart_metaproperty]
theorem not_MP_12_P_106.{u} : ¬ MP_12.{u} P_106 :=
  (show PolynomialRingOf (Polynomial (R_12 ⟨2, by norm_num⟩)) (R_12 ⟨2, by norm_num⟩) from
      ⟨RingEquiv.refl _⟩).not_MP_12
    (P_106.ulift_iff.mpr (P_106_left_R_12 _))
    (fun h => MatrixNotQC.not_P_106_polynomial_matrix ℚ (P_106.ulift_iff.mp h))

/-- `MP_14` fails for `PROP_000106` (Ikeda–Nakayama). -/
@[dart_metaproperty]
theorem not_MP_14_P_106.{u} : ¬ MP_14.{u} P_106 :=
  (show PowerSeriesOf (PowerSeries (R_12 ⟨2, by norm_num⟩)) (R_12 ⟨2, by norm_num⟩) from
      ⟨RingEquiv.refl _⟩).not_MP_14
    (P_106.ulift_iff.mpr (P_106_left_R_12 _))
    (fun h => MatrixNotQC.not_P_106_powerSeries_matrix ℚ (P_106.ulift_iff.mp h))

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_106`.**  DART-unrecorded.  `EvConstBW` (eventually-constant
`𝔽₂`-sequences, DART's `R_52`) is Boolean, so every stalk is a field, hence Ikeda–Nakayama
(`P_106_of_isDomain`); but for the ideals `oddZero`, `evenZero` (meeting in `0`) the annihilator
sum `ann(oddZero) + ann(evenZero)` consists of eventually-zero sequences and misses `1`
(`EvConstBW.not_P_106`). -/
@[dart_metaproperty]
theorem not_MP_11_P_106 : ¬ MP_11.{u} P_106 :=
  not_MP_11_of_boolean_witness EvConstBW.boolean
    (fun {K} _ hK => by let := hK.toField; exact P_106_of_isDomain K)
    EvConstBW.not_P_106

end

/-- **`MP_13` (`I`-adic completion) is FALSE for `P_106`.**  DART-unrecorded.  The domain
`R = ℚ[ℚ≥0 × ℚ≥0]` is IN, hence quasi-continuous and CS (`P_106_of_isDomain`, `T_158`, `T_157`); the
ideal `I` of open-quadrant monomials is idempotent, so the `I`-adic completion is `R ⧸ I`, the
coordinate cross `ℚ[x^ℚ≥0] ×_ℚ ℚ[y^ℚ≥0]`, which is not CS (`(x̄) ⊓ (ȳ) = 0`, no idempotent
separates them).  See `DartLean/Slop/Rings/R_100200/QuadrantCrossWitness.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_106.{u} : ¬ MP_13.{u} P_106 :=
  not_MP_13_of_idempotent_ideal (R_100200.I (ULift.{u} ℚ)) (R_100200.I_ne_top _)
    (R_100200.I_mul_self _) (P_106_of_isDomain _)
    (fun h => R_100200.not_P_110_S _ (T_157 (T_158 h)))

end DartLean
