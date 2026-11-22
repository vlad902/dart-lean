module

public import DartLean.Slop.Rings.R_90.Def
public import DartLean.Slop.Rings.R_90.Properties
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

@[dart_ring_fact]
theorem R_90_krullDim_eq : ringClassicalKrullDim R_90 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm R_90_ringKrullDim_le_one ?_
  have hpoly : ringKrullDim (Polynomial ℚ) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  rw [← hpoly]
  exact ringKrullDim_le_of_surjective toPoly_90 toPoly_90_surjective

/-- DART's `DIM_000003` (cardinality) for `RING_000090` (`ℚ[x,y]/(x², xy)`): **`ℵ₀`**.
Countable by `P_149_R_90`; infinite because it is a nontrivial `ℚ`-algebra. -/
@[dart_ring_fact]
theorem R_90_card_eq : Cardinal.mk R_90 = Cardinal.aleph0 := by
  have hc : Countable R_90 := P_149_R_90
  have hi : Infinite R_90 :=
    Infinite.of_injective (algebraMap ℚ R_90) (algebraMap ℚ R_90).injective
  exact Cardinal.mk_eq_aleph0 R_90

/-- DART's `DIM_000002` (composition length) for `RING_000090`: `∞`.  `R_90` is a
commutative ring of nonzero Krull dimension (`R_90_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_90_length_eq : Module.length R_90 R_90 = ⊤ := by
  have hnt : Nontrivial R_90 := inferInstance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_90_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000090`, **right** value: `∞`.
`R_90` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_90_length_op_eq : Module.length R_90ᵐᵒᵖ R_90ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_90]; exact R_90_length_eq

/-- The constant term of the dual-number image is evaluation at the origin. -/
theorem R_90_toDual_fst (z : R_90) : (toDual_90 z).fst = ev0_90 z := by
  obtain ⟨f, rfl⟩ := π_90_surjective z
  change (aevalD_90 f).fst = MvPolynomial.eval 0 f
  induction f using MvPolynomial.induction_on with
  | C c => simp [aevalD_90, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, TrivSqZeroExt.fst_mul, hp, map_mul]
      fin_cases i <;> simp [aevalD_90]

/-- **`DIM_000005` for `RING_000090`: weak global dimension `∞`.**  `x` is a loop at the maximal
ideal `(x, y) = ker ev₀`: `(x, y)·x = 0`, and the `ε`-coefficient of `R_90 → ℚ[ε]`
(`x ↦ ε`, `y ↦ 0`) splits `ℚ = R_90 ⧸ (x, y)` off `(x, y)`. -/
@[dart_ring_fact]
theorem R_90_weakGlobalDim_eq : weakGlobalDim R_90 = ⊤ := by
  have hx0 : ev0_90 x_90 = 0 := by
    rw [← R_90_toDual_fst, toDual_90_x]; rfl
  have hann : ∀ a, ev0_90 a = 0 → a * x_90 = 0 := fun a ha => by
    rw [mul_x_90, ha]; simp
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char ev0_90
    (fun c => ⟨π_90 (C c), by simp⟩) (v := x_90) hx0 x_90_ne_zero hann
    (fun a ha => by rw [mul_comm]; exact hann a ha)
    ((TrivSqZeroExt.sndHom ℚ ℚ).toAddMonoidHom.comp
      ((toDual_90 : R_90 →+* D_90).toAddMonoidHom.comp
        (RingHom.ker ev0_90).subtype.toAddMonoidHom)) ?_ ?_
  · rintro r ⟨z, hz⟩
    have hz' : ev0_90 z = 0 := hz
    change (toDual_90 (r * z)).snd = ev0_90 r * (toDual_90 z).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, R_90_toDual_fst, R_90_toDual_fst, hz']
    simp
  · change (toDual_90 x_90).snd = 1
    rw [toDual_90_x]; rfl

/-- **`DIM_000004` for `RING_000090`: global dimension `∞`** (both sides, `R_90` being
commutative). -/
@[dart_ring_fact]
theorem R_90_globalDimension_eq : globalDimension.{0} R_90 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_90_weakGlobalDim_eq

section
/-- **DART's `DIM_000006` for `RING_000090`**: uniform dimension `2` (the ring is commutative, so
this is both cells). -/
@[dart_ring_fact]
theorem R_90_udim_eq : udim R_90 R_90 = 2 :=
  UDC.udim_eq_two_of_comm toPoly_90 (g := x_90) (z := y_90)
    (fun _ h => mem_span_x_90_iff.mpr h) (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom isAtom_span_x_90)
    (by rw [mul_comm]; exact x_90_mul_y_90) (by simp)
end

end DartLean
