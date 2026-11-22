module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Rings.R_71.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

open MvPolynomial

namespace DartLean

/-- The dual numbers `𝔽₂[ε]`, used as a test object for `RING_000071`. -/
abbrev D_71 := TrivSqZeroExt (ZMod 2) (ZMod 2)

theorem D_71_eps_ne_zero : (TrivSqZeroExt.inr 1 : D_71) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

/-- `xₙ ↦ ε`, all other variables `↦ 0`. -/
noncomputable def testVal_71 (n : ℕ) : ℕ → D_71 :=
  fun i => if i = n then TrivSqZeroExt.inr 1 else 0

theorem testVal_71_sq (n i : ℕ) : testVal_71 n i * testVal_71 n i = 0 := by
  unfold testVal_71
  by_cases h : i = n <;> simp [h, TrivSqZeroExt.inr_mul_inr]

theorem testVal_71_mul {n i j : ℕ} (h : i ≠ j) :
    testVal_71 n i * testVal_71 n j = 0 := by
  unfold testVal_71
  by_cases hi : i = n
  · have hj : j ≠ n := fun hj => h (hi.trans hj.symm)
    simp [hi, hj]
  · simp [hi]

/-- The evaluation `𝔽₂[x₁, x₂, …] → 𝔽₂[ε]` sending `xₙ ↦ ε` and every other variable to `0`. -/
noncomputable def testHom_71 (n : ℕ) : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] D_71 :=
  MvPolynomial.aeval (testVal_71 n)

theorem I_71_le_ker_testHom (n : ℕ) :
    I_71 ≤ RingHom.ker (testHom_71 n).toRingHom := by
  rw [I_71, Ideal.span_le]
  rintro f (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, testHom_71, map_mul, aeval_X]
    exact testVal_71_mul hij
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, testHom_71, map_pow, aeval_X]
    rw [pow_succ, pow_two, testVal_71_sq, zero_mul]
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, testHom_71, map_sub, map_pow, aeval_X]
    rw [pow_two, pow_two, testVal_71_sq, testVal_71_sq, sub_zero]

/-- The induced ring hom `R_71 → 𝔽₂[ε]`. -/
noncomputable def testQuot_71 (n : ℕ) : R_71 →+* D_71 :=
  Ideal.Quotient.lift I_71 (testHom_71 n).toRingHom fun _ ha =>
    RingHom.mem_ker.mp (I_71_le_ker_testHom n ha)

theorem testQuot_71_x71 (n i : ℕ) : testQuot_71 n (x71 i) = testVal_71 n i := by
  change Ideal.Quotient.lift I_71 (testHom_71 n).toRingHom _ (Ideal.Quotient.mk I_71 (X i)) = _
  rw [Ideal.Quotient.lift_mk I_71 (testHom_71 n).toRingHom]
  simp [testHom_71]

/-- The ascending chain `(x₀, …, x_{n-1})` of ideals of `R_71`. -/
noncomputable def R_71_chain (n : ℕ) : Ideal R_71 := Ideal.span (x71 '' {i | i < n})

theorem R_71_chain_mono (n : ℕ) : R_71_chain n ≤ R_71_chain (n + 1) :=
  Ideal.span_mono (Set.image_mono fun _ hi => by simpa using Nat.lt_succ_of_lt hi)

theorem R_71_x71_notMem (n : ℕ) : x71 n ∉ R_71_chain n := by
  intro hmem
  have hle : R_71_chain n ≤ RingHom.ker (testQuot_71 n) := by
    rw [R_71_chain, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hne : i ≠ n := by simpa using Nat.ne_of_lt hi
    simp only [SetLike.mem_coe, RingHom.mem_ker, testQuot_71_x71, testVal_71]
    simp [hne]
  have := hle hmem
  rw [RingHom.mem_ker, testQuot_71_x71] at this
  simp only [testVal_71] at this
  exact D_71_eps_ne_zero this

theorem R_71_chain_strictMono : StrictMono R_71_chain :=
  strictMono_nat_of_lt_succ fun n =>
    lt_of_le_of_ne (R_71_chain_mono n) fun he =>
      R_71_x71_notMem n (he ▸ Ideal.subset_span ⟨n, by simp, rfl⟩)

/-- DART records `RING_000071 × PROP_000064` as **lacks, on the left**, with the reason
"`J(R) = {x₁, x₂, …}` is not finitely generated".  Formalized as the equivalent strictly
ascending chain `(x₀) ⊊ (x₀, x₁) ⊊ ⋯`: the evaluation `xₙ ↦ ε`, `xᵢ ↦ 0` (`i ≠ n`) into the dual
numbers `𝔽₂[ε]` kills every defining relation, so it factors through `R_71` and separates `xₙ`
from `(x₀, …, x_{n-1})`. -/
@[dart_ring_property]
theorem not_P_64_left_R_71 : ¬ P_64.left R_71 := by
  dsimp [P_64, RingProperty.left]
  intro h
  rw [isNoetherianRing_iff] at h
  exact not_strictMono_of_wellFoundedGT R_71_chain R_71_chain_strictMono

end DartLean
