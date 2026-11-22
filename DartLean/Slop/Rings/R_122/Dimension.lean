module

public import DartLean.Slop.Rings.R_122.Def
public import DartLean.Slop.Rings.R_84.Dimension
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

open _root_.DartLean.TrivSqZeroExt

namespace DartLean

/-- **`ringKrullDim R_122 = 1`**, DART's recorded classical Krull dimension: the projection
`T(B, M) ↠ B` is surjective with square-zero (hence nil) kernel, so it preserves Krull dimension,
and `ringKrullDim ℤ_[2] = 1` (`R_84_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_122_krullDim_eq : ringClassicalKrullDim R_122 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hsurj : Function.Surjective (fstRingHom ℤ_[2] Zpinf) := fun b => ⟨TrivSqZeroExt.inl b, rfl⟩
  have hker : RingHom.ker (fstRingHom ℤ_[2] Zpinf) ≤ nilradical R_122 := by
    intro x hx
    exact R_122.isNilpotent_of_fst_eq_zero (by simpa [RingHom.mem_ker] using hx)
  have := ringKrullDim_eq_of_surjective_of_ker_le_nilradical
    (fstRingHom ℤ_[2] Zpinf) hsurj hker
  change ringKrullDim (TrivSqZeroExt ℤ_[2] Zpinf) = 1
  rw [← this]
  exact ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_84_krullDim_eq)

/-- **`#R_122 = 𝔠`** (DART `DIM_000003`): `T(ℤ_[2], ℚ_[2]/ℤ_[2])` is `ℤ_[2] × Zpinf` as a set, with
`Zpinf` countable. -/
@[dart_ring_fact]
theorem R_122_card_eq : Cardinal.mk R_122 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun x : R_122 => ((x.fst, x.snd) : ℤ_[2] × Zpinf)) := by
      intro x y h
      exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod, mk_padicInt]
    have : Cardinal.mk Zpinf ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    simp only [Cardinal.lift_id]
    calc Cardinal.continuum * Cardinal.mk Zpinf ≤ Cardinal.continuum * Cardinal.continuum :=
          mul_le_mul' le_rfl (this.trans Cardinal.aleph0_le_continuum)
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  · rw [← mk_padicInt 2]
    exact Cardinal.mk_le_of_injective (f := fun a : ℤ_[2] => (TrivSqZeroExt.inl a : R_122))
      TrivSqZeroExt.inl_injective

end DartLean
