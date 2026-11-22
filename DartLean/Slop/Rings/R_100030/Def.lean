module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Idealization.TrivSqZeroExtComm
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Socle.SocleReduced
public import DartLean.Slop.Regular.DomainNotField
public import DartLean.Slop.RingTheorems.T_92

@[expose] public section

universe u

namespace DartLean

namespace LocNonLocal

open PowerSeries IsLocalRing _root_.TrivSqZeroExt

/-! # Idealization `k⟦x⟧⟦y⟧ ⋉ k`, localized at `(x, 0)`

`R = A ⋉ k` for `A = k⟦x⟧⟦y⟧` and `k = A ⧸ 𝔪` is local with `(0, 1)` killed by the whole maximal
ideal: every element of `𝔪_R` is a zero divisor (so `R` is co-Hopfian, `P_83`) and every maximal
ideal has nonzero annihilator (so `R` is Kasch, `P_81`).  Inverting `s = (x, 0)` kills `0 ⋉ k`
(`s · (0, m) = (0, x m) = 0`), so `T = R[1/s] ≅ A[1/x]` — a domain that is not a field, hence
neither co-Hopfian nor Kasch. -/

/-- The residue field of `k⟦x⟧⟦y⟧`, as a module (type synonym). -/
def NLRes : Type u := ResidueField NLBase.{u}

noncomputable instance : AddCommGroup NLRes.{u} :=
  inferInstanceAs (AddCommGroup (ResidueField NLBase.{u}))
noncomputable instance : Module NLBase.{u} NLRes.{u} :=
  inferInstanceAs (Module NLBase.{u} (ResidueField NLBase.{u}))
noncomputable instance : Module NLBase.{u}ᵐᵒᵖ NLRes.{u} := oppositeModuleOfComm _ _
instance : IsCentralScalar NLBase.{u} NLRes.{u} := ⟨fun _ _ => rfl⟩

/-- `1 ∈ k`. -/
noncomputable def resOne : NLRes.{u} := (1 : ResidueField NLBase.{u})

theorem resOne_ne_zero : resOne.{u} ≠ 0 := one_ne_zero (α := ResidueField NLBase.{u})

theorem smul_res_eq_zero {a : NLBase.{u}} (ha : a ∈ maximalIdeal NLBase.{u}) (m : NLRes.{u}) :
    a • m = 0 := by
  refine (Algebra.smul_def (A := ResidueField NLBase.{u}) a m).trans ?_
  rw [ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha]
  exact zero_mul (M₀ := ResidueField NLBase.{u}) m

/-- `k⟦x⟧⟦y⟧ ⋉ k`. -/
abbrev NLIdeal : Type u := TrivSqZeroExt NLBase.{u} NLRes.{u}

theorem mul_inr_resOne_eq_zero {x : NLIdeal.{u}} (hx : ¬ IsUnit x) :
    x * inr resOne = 0 := by
  have hfst : x.fst ∈ maximalIdeal NLBase.{u} :=
    (mem_maximalIdeal _).mpr (fun h => hx (isUnit_iff_isUnit_fst.mpr h))
  refine TrivSqZeroExt.ext (by simp) ?_
  simp only [snd_mul, snd_inr, snd_zero, fst_inr, MulOpposite.op_zero, zero_smul, add_zero]
  exact smul_res_eq_zero hfst _

theorem P_83_nlIdeal : P_83.left NLIdeal.{u} := by
  intro x hreg
  by_contra hx
  refine resOne_ne_zero (congrArg TrivSqZeroExt.snd (hreg (inr resOne) ?_))
  rw [mul_comm]
  exact mul_inr_resOne_eq_zero hx

theorem P_81_nlIdeal : P_81.left NLIdeal.{u} := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ⟨inr resOne, fun h => ?_, fun x hx => ?_⟩
  · exact resOne_ne_zero (congrArg TrivSqZeroExt.snd h)
  · exact mul_inr_resOne_eq_zero fun hu => hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)

/-- `s = (x, 0)`. -/
noncomputable def idS : NLIdeal.{u} := inl (C X)

/-- `T = (k⟦x⟧⟦y⟧ ⋉ k)[1/(x, 0)] ≅ k⟦x⟧⟦y⟧[1/x]`. -/
abbrev NLIdealLoc : Type u := Localization.Away idS.{u}

/-- `(a, m) ↦ a`, into the fraction field of `A`. -/
noncomputable def idG : NLIdeal.{u} →+* FractionRing NLBase.{u} :=
  (algebraMap _ _).comp (fstHom NLBase.{u} NLBase.{u} NLRes.{u}).toRingHom

theorem idG_apply (r : NLIdeal.{u}) : idG r = algebraMap _ (FractionRing NLBase.{u}) r.fst := rfl

theorem isUnit_idG_idS : IsUnit (idG idS.{u}) := by
  rw [isUnit_iff_ne_zero, idG_apply, idS, fst_inl, Ne, IsFractionRing.to_map_eq_zero_iff]
  exact (map_ne_zero_iff _ C_injective).mpr X_ne_zero

/-- The embedding `T ↪ Frac A`. -/
noncomputable def idIota : NLIdealLoc.{u} →+* FractionRing NLBase.{u} :=
  IsLocalization.Away.lift idS isUnit_idG_idS

theorem idIota_injective : Function.Injective idIota.{u} := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers idS.{u}) z
  have hy : IsUnit (idG (y : NLIdeal.{u})) := isUnit_of_mem_powers _ isUnit_idG_idS y
  have hr : idG r = 0 := by
    have h := hz
    simp only [idIota, IsLocalization.Away.lift, IsLocalization.lift_mk'] at h
    exact (Units.mul_left_eq_zero _).mp h
  rw [idG_apply, IsFractionRing.to_map_eq_zero_iff] at hr
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨idS, Submonoid.mem_powers _⟩, ?_⟩
  have hr' : r = inr r.snd := TrivSqZeroExt.ext (by simp [hr]) (by simp)
  change idS * r = 0
  rw [hr', idS, inl_mul_inr]
  have : (C X : NLBase.{u}) ∈ maximalIdeal NLBase.{u} := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_C]
    exact prime_X.not_isUnit
  rw [smul_res_eq_zero this, inr_zero]

instance : Nontrivial NLIdealLoc.{u} :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := FractionRing NLBase.{u}) (by
    simpa only [map_zero, map_one] using congrArg idIota.{u} h)⟩⟩

instance : IsDomain NLIdealLoc.{u} := idIota_injective.isDomain

/-- `(y, 0) / 1 ∈ T`, a nonzero non-unit. -/
noncomputable def idY : NLIdealLoc.{u} := algebraMap NLIdeal.{u} NLIdealLoc.{u} (inl X)

theorem idY_ne_zero : idY.{u} ≠ 0 := fun h => by
  have h' := congrArg idIota.{u} h
  rw [idY, idIota, IsLocalization.Away.lift, IsLocalization.lift_eq, map_zero, idG_apply, fst_inl,
    IsFractionRing.to_map_eq_zero_iff] at h'
  exact X_ne_zero h'

theorem not_isUnit_idY : ¬ IsUnit idY.{u} := by
  have h := not_isUnit_mk'_of_map (T := NLIdealLoc.{u}) (M := Submonoid.powers idS.{u})
    (psi1.comp (fstHom NLBase.{u} NLBase.{u} NLRes.{u}).toRingHom)
    (isUnit_of_mem_powers _ ?_) (x := inl X) ?_ 1
  · rwa [IsLocalization.mk'_one] at h
  · rw [isUnit_iff_ne_zero, RingHom.comp_apply, idS]
    change psi1 (C X) ≠ 0
    rw [psi1, RingHom.comp_apply, constantCoeff_C, Ne, IsFractionRing.to_map_eq_zero_iff]
    exact X_ne_zero
  · change psi1 X = 0
    simp [psi1]

theorem not_P_83_nlIdealLoc : ¬ P_83.left NLIdealLoc.{u} :=
  not_P_83_of_isDomain_of_not_isUnit idY_ne_zero not_isUnit_idY

theorem not_P_81_nlIdealLoc : ¬ P_81.left NLIdealLoc.{u} := fun h => by
  have hsoc := T_92 h
  refine hsoc (socle_eq_bot_of_isReduced (fun e he => IsIdempotentElem.iff_eq_zero_or_one.mp he)
    fun hf => not_isUnit_idY ?_)
  let := hf.toField
  exact isUnit_iff_ne_zero.mpr idY_ne_zero


end LocNonLocal

end DartLean
