module

public import DartLean.Slop.RingTheorems.T_223
public import DartLean.RingMetaProperty
public import DartLean.Slop.Rings.R_114.P_32
public import DartLean.Slop.Rings.R_114.Properties
public import DartLean.Slop.NCAdicCompletion.DedekindFinite
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.RingProperties.P_32.Def
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.RingTheorems.T_195

@[expose] public section

/-! # Hand-written refutations for `P_32`

`R_114` (Huh–Lee–Smoktunowicz, *Armendariz rings and semicommutative rings*, Comm. Algebra 30
(2002) 751–761, Example 2) is semicommutative (`P_32_R_114`), but `R_114[x]` is not: with
`α = a₀ + a₁x + a₂x²`, `β = b₀ + b₁x + b₂x²` we have `αβ = 0` (`R_114T.alph_mul_bet`) while the
`x`-coefficient of `α c β` is `a₀cb₁ + a₁cb₀ ≠ 0`.

The non-vanishing is witnessed by an explicit representation `R_114 → M₄(𝔽₂)` into strictly upper
triangular matrices: `a₀, a₂ ↦ E₁₂`, `b₁ ↦ E₃₄`, `c ↦ E₂₃`, all other generators `↦ 0`.  It kills
every relator: all `aⱼbᵢ` vanish (`E₁₂E₃₄ = 0`); `a₀rb₀`, `a₂rb₂` vanish as `b₀, b₂ ↦ 0`;
`a₀ + a₁ + a₂ ↦ 2E₁₂ = 0`; and augmentation-ideal elements land in the strictly upper triangular
matrices, whose fourfold products vanish.  Then `a₀cb₁ + a₁cb₀ ↦ E₁₂E₂₃E₃₄ = E₁₄ ≠ 0`. -/

namespace DartLean

namespace R_114Rep

open Polynomial

/-- The matrix algebra the representation lands in. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) (ZMod 2)

/-- `M i j = 0` unless `j ≥ i + k` (so `k = 1` is "strictly upper triangular"). -/
def UpK (k : ℕ) (M : M4) : Prop := ∀ i j : Fin 4, (j : ℕ) < i + k → M i j = 0

theorem UpK.mul {a b : ℕ} {M N : M4} (hM : UpK a M) (hN : UpK b N) : UpK (a + b) (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < i + a
  · rw [hM i k hk, zero_mul]
  · rw [hN k j (by omega), mul_zero]

theorem UpK.add {k : ℕ} {M N : M4} (hM : UpK k M) (hN : UpK k N) : UpK k (M + N) :=
  fun i j h => by simp [hM i j h, hN i j h]

theorem UpK.eq_zero {M : M4} (h : UpK 4 M) : M = 0 := by
  ext i j; exact h i j (by omega)

theorem upK_zero_algebraMap (c : ZMod 2) : UpK 0 (algebraMap (ZMod 2) M4 c) := by
  intro i j h
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne]
  exact fun hij => by subst hij; omega

/-- Generator images: `a₀, a₂ ↦ E₁₂`, `b₁ ↦ E₃₄`, `c ↦ E₂₃`, others `↦ 0`. -/
def gens : Fin 7 → M4 :=
  ![!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], 0,
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], 0,
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0], 0,
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

theorem upK_one_gens (i : Fin 7) : UpK 1 (gens i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)

/-- The representation on the free algebra. -/
noncomputable def thetaF : R_114Free →ₐ[ZMod 2] M4 := FreeAlgebra.lift (ZMod 2) gens

theorem thetaF_ι (i : Fin 7) : thetaF (FreeAlgebra.ι (ZMod 2) i) = gens i := by
  simp [thetaF, FreeAlgebra.lift_ι_apply]

theorem upK_thetaF_sub (r : R_114Free) :
    UpK 1 (thetaF r - algebraMap (ZMod 2) M4 (R_114.epsFree r)) := by
  induction r using FreeAlgebra.induction with
  | grade0 c => simp [UpK]
  | grade1 i => simpa [thetaF_ι] using upK_one_gens i
  | add x y hx hy =>
    have := hx.add hy
    simpa [map_add, sub_add_sub_comm] using this
  | mul x y hx hy =>
    set u := thetaF x - algebraMap (ZMod 2) M4 (R_114.epsFree x)
    set v := thetaF y - algebraMap (ZMod 2) M4 (R_114.epsFree y)
    have e : thetaF (x * y) - algebraMap (ZMod 2) M4 (R_114.epsFree (x * y)) =
        u * v + algebraMap (ZMod 2) M4 (R_114.epsFree x) * v +
          u * algebraMap (ZMod 2) M4 (R_114.epsFree y) := by
      simp only [u, v, map_mul]; noncomm_ring
    rw [e]
    have h1 : UpK 1 (u * v) := fun i j h => (hx.mul hy) i j (by omega)
    have h2 : UpK 1 (algebraMap (ZMod 2) M4 (R_114.epsFree x) * v) := by
      simpa using (upK_zero_algebraMap _).mul hy
    have h3 : UpK 1 (u * algebraMap (ZMod 2) M4 (R_114.epsFree y)) := by
      simpa using hx.mul (upK_zero_algebraMap _)
    exact (h1.add h2).add h3

theorem upK_thetaF_of_isAug {r : R_114Free} (hr : R_114.IsAug r) : UpK 1 (thetaF r) := by
  have := upK_thetaF_sub r
  rwa [show R_114.epsFree r = 0 from hr, map_zero, sub_zero] at this

theorem thetaF_A (j : Fin 3) : thetaF (R_114.A j) = gens (Fin.castLE (by omega) j) :=
  thetaF_ι _

theorem thetaF_B (i : Fin 3) : thetaF (R_114.B i) = gens ⟨3 + (i : ℕ), by omega⟩ :=
  thetaF_ι _

theorem thetaF_C : thetaF R_114.C = gens 6 := thetaF_ι _

theorem thetaF_B0 : thetaF (R_114.B 0) = 0 := by rw [thetaF_B]; decide
theorem thetaF_B2 : thetaF (R_114.B 2) = 0 := by rw [thetaF_B]; decide
theorem thetaF_Asum : thetaF (R_114.A 0 + R_114.A 1 + R_114.A 2) = 0 := by
  rw [map_add, map_add, thetaF_A, thetaF_A, thetaF_A]; decide

/-- The representation descends to `R_114`. -/
noncomputable def theta : R_114 →ₐ[ZMod 2] M4 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨thetaF, by
    rintro _ _ (_ | _ | _ | _ | _ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r₁, r₂, r₃, r₄, h₁, h₂, h₃, h₄⟩)
    · rw [map_mul, thetaF_B0, mul_zero, map_zero]
    · rw [map_add, map_mul, map_mul, thetaF_A, thetaF_A, thetaF_B, thetaF_B, map_zero]; decide
    · rw [map_add, map_mul, map_mul, thetaF_A, thetaF_A, thetaF_B, thetaF_B, map_zero]; decide
    · rw [map_add, map_add, map_mul, map_mul, map_mul, thetaF_A, thetaF_A, thetaF_A, thetaF_B,
        thetaF_B, thetaF_B, map_zero]; decide
    · rw [map_mul, thetaF_B2, mul_zero, map_zero]
    · rw [map_mul, thetaF_B0, mul_zero, map_zero]
    · rw [map_mul, thetaF_B2, mul_zero, map_zero]
    · rw [map_mul, map_mul, thetaF_Asum, zero_mul, zero_mul, map_zero]
    · rw [map_mul, map_mul, map_mul, map_zero]
      exact (((upK_thetaF_of_isAug h₁).mul (upK_thetaF_of_isAug h₂)).mul
        (upK_thetaF_of_isAug h₃) |>.mul (upK_thetaF_of_isAug h₄)).eq_zero⟩

theorem theta_mk (x : R_114Free) : theta (R_114.mk x) = thetaF x := by
  rw [theta, R_114.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The `x`-coefficient of `α c β` is nonzero. -/
theorem key_ne_zero :
    R_114.a 0 * R_114.c * R_114.b 1 + R_114.a 1 * R_114.c * R_114.b 0 ≠ 0 := by
  intro h
  have h' := congrArg theta h
  simp only [map_add, map_mul, map_zero, R_114.a, R_114.b, R_114.c, theta_mk, thetaF_A,
    thetaF_B, thetaF_C] at h'
  revert h'
  decide

theorem coeff_one_alph_c_bet :
    (R_114T.alph * C R_114.c * R_114T.bet).coeff 1 =
      R_114.a 0 * R_114.c * R_114.b 1 + R_114.a 1 * R_114.c * R_114.b 0 := by
  have hc : (C R_114.c : Polynomial R_114) = C R_114.c * X ^ 0 := by simp
  rw [hc]
  simp only [R_114T.alph, R_114T.bet, add_mul, mul_add, McCoy.cmul, coeff_add,
    coeff_C_mul_X_pow]
  simp [add_comm]

/-- `R_114[x]` is not semicommutative. -/
theorem not_P_32_polynomial_R_114 : ¬ P_32 (Polynomial R_114) := by
  intro h
  have := congrArg (fun p => p.coeff 1)
    (h R_114T.alph R_114T.bet R_114T.alph_mul_bet (C R_114.c))
  simp only [coeff_one_alph_c_bet, coeff_zero] at this
  exact key_ne_zero this

end R_114Rep

/-- DaRT: `PROP_000032` (semicommutative) does not satisfy `METAPROP_000012` (polynomial rings),
witnessed by `RING_000114` (citation 319): `R_114` is semicommutative, `R_114[x]` is not
(`R_114Rep.not_P_32_polynomial_R_114`). -/
@[dart_metaproperty]
theorem not_MP_12_P_32.{u} : ¬ MP_12.{u} P_32 := by
  intro h
  have hX := h (P_32.ulift_iff.{0, u}.mpr P_32_R_114)
  exact R_114Rep.not_P_32_polynomial_R_114 (P_32.ulift_iff.{0, u}.mp (P_32.well_defined
    ((Polynomial.mapEquiv (ULift.ringEquiv : ULift.{u} R_114 ≃+* R_114)).trans
      (ULift.ringEquiv : ULift.{u} (Polynomial R_114) ≃+* Polynomial R_114).symm) hX))

/-- **`PROP_000032` (semicommutative) fails `METAPROP_000013` (`I`-adic completions)** over
noncommutative rings. DaRT-unrecorded. It forces Dedekind-finiteness (`T_195`, `T_223`:
semicommutative ⇒ 2-primal ⇒ Dedekind finite), and `ℚ⟨x,y⟩ = R_165` (a domain) has it, but the
completion of `R_165` at `ker (R_165 ↠ R_119)` maps onto Jacobson's algebra `R_119` with kernel
in the Jacobson radical, so is not Dedekind finite (`not_MP_13_of_imp_P_41`). -/
@[dart_metaproperty]
theorem not_MP_13_P_32.{u} : ¬ MP_13.{u} P_32 :=
  not_MP_13_of_imp_P_41 (fun _ _ h ↦ T_223 (T_195 h)) (P_32.ulift_iff.mpr P_32_R_165)

end DartLean
