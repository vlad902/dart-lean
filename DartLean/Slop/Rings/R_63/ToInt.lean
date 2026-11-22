module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_63.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Excellence.DedekindExcellent

@[expose] public section

/-! # `RING_000063 ↠ ℤ` in a single universe

`R_63.{u} = T(ℤ, ℤ(2^∞))` lives in `Type u` while `ℤ : Type`, so the generic trivial-extension
transfers of `NilKernelTransfer.lean` (which want base and module in one universe) are applied to
the surjection `R_63.{u} ↠ ULift.{u} ℤ` instead.  Its kernel `0 ⋉ ℤ(2^∞)` is nil, and
`ULift.{u} ℤ` is a regular, characteristic-zero, one-dimensional domain, hence universally
catenary and universally Japanese. -/

universe u

namespace DartLean

namespace R_63

open TrivSqZeroExt

/-- `ℤ` in `Type u`. -/
abbrev ZU : Type u := ULift.{u} ℤ

instance : IsRegularRing ZU.{u} := IsRegularRing.of_ringEquiv (ULift.ringEquiv (R := ℤ)).symm

instance : CharZero ZU.{u} := inferInstance

instance : IsDomain ZU.{u} := (ULift.ringEquiv (R := ℤ)).symm.isDomain_iff.mp inferInstance

instance : IsPrincipalIdealRing ZU.{u} :=
  IsPrincipalIdealRing.of_surjective (ULift.ringEquiv (R := ℤ)).symm.toRingHom
    (ULift.ringEquiv (R := ℤ)).symm.surjective

instance : Ring.DimensionLEOne ZU.{u} := inferInstance

/-- The projection `R_63 ↠ ℤ` (first coordinate), landing in `Type u`. -/
noncomputable def toZU : R_63.{u} →+* ZU.{u} :=
  ((ULift.ringEquiv (R := ℤ)).symm : ℤ →+* ZU.{u}).comp
    (NilKernel.trivFst (D := ℤ) (M := Pru2.PruferTwo.{u}))

theorem toZU_apply (x : R_63.{u}) : toZU x = ULift.up (x.fst) := rfl

theorem toZU_surjective : Function.Surjective toZU.{u} := by
  intro z
  exact ⟨inl z.down, rfl⟩

theorem ker_toZU : RingHom.ker toZU.{u} = RingHom.ker (NilKernel.trivFst (D := ℤ)
    (M := Pru2.PruferTwo.{u})) := by
  ext x
  simp only [RingHom.mem_ker, toZU_apply]
  constructor
  · intro h; exact congrArg ULift.down h
  · intro h; exact congrArg ULift.up h

theorem ker_toZU_le_nilradical : RingHom.ker toZU.{u} ≤ nilradical R_63.{u} := by
  rw [ker_toZU]
  exact NilKernel.ker_trivFst_le_nilradical

theorem isUniversallyCatenaryRing_ZU : IsUniversallyCatenaryRing ZU.{u} :=
  isUniversallyCatenaryRing_of_isRegularRing ZU.{u}

theorem P_139_ZU : P_139 ZU.{u} :=
  ⟨⟨⟨mul_comm⟩⟩, universallyJapanese_of_isGrothendieckRing_of_isJ2
    (isGrothendieckRing_of_charZero_dimensionLEOne ZU.{u})
    (isJ2_of_charZero_dimensionLEOne ZU.{u})⟩

end R_63

end DartLean
