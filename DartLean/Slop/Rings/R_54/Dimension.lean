module

public import DartLean.Slop.Rings.R_54.Def
public import DartLean.Slop.Rings.R_69.Dimension
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal TrivSqZeroExt

namespace DartLean

/-- The projection `T(D, V) ↠ D = R_69`, as a ring hom. -/
noncomputable def R_54toR_69 : R_54 →+* R_69 := (fstHom R_69 R_69 Zpinf).toRingHom

theorem R_54toR_69_surjective : Function.Surjective R_54toR_69 :=
  fun b ↦ ⟨TrivSqZeroExt.inl b, rfl⟩

/-- DART records Krull dimension `1` (`DIM_000001`): the projection `T(D, V) ↠ D` is surjective
with square-zero (hence nil) kernel, so it preserves Krull dimension, and `D = ℤ_(2)` is a DVR. -/
@[dart_ring_fact]
theorem R_54_krullDim_eq : ringClassicalKrullDim R_54 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hker : RingHom.ker R_54toR_69 ≤ nilradical R_54 := fun x hx ↦
    R_54.isNilpotent_of_fst_eq_zero (RingHom.mem_ker.mp hx)
  rw [← ringKrullDim_eq_of_surjective_of_ker_le_nilradical R_54toR_69 R_54toR_69_surjective hker]
  exact (ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq

/-- DART records cardinality `ℵ₀` (`DIM_000003`): `T(ℤ_(2), ℤ(2^∞))` is `ℤ_(2) × ℤ(2^∞)` as a set,
and both factors are countably infinite. -/
@[dart_ring_fact]
theorem R_54_card_eq : #R_54 = ℵ₀ := by
  have hinj : Function.Injective (fun x : R_54 ↦ ((x.fst, x.snd) : R_69 × Zpinf)) :=
    fun x y h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Countable R_54 := hinj.countable
  have : Infinite R_54 := Infinite.of_injective (fun a : R_69 ↦ (inl a : R_54)) inl_injective
  exact Cardinal.mk_eq_aleph0 R_54

/-- DART's `DIM_000002` (composition length) for `RING_000054`: `∞`.  `R_54` is a
commutative ring of nonzero Krull dimension (`R_54_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_54_length_eq : Module.length R_54 R_54 = ⊤ :=
  length_self_eq_top_of_ringKrullDim_ne_zero (by
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_54_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000054`, **right** value: `∞`.
`R_54` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_54_length_op_eq : Module.length R_54ᵐᵒᵖ R_54ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_54]; exact R_54_length_eq

end DartLean
