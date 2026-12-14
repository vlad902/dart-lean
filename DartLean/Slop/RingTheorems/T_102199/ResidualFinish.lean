module

public import DartLean.Slop.Completion.LinearCompactPerfect
public import DartLean.Slop.Duo.IdealSectionRanks
public import DartLean.Slop.RingTheorems.T_102199.AnnihilatorTransport
public import DartLean.Slop.RingTheorems.T_102199.CoreQuotient
public import DartLean.Slop.RingTheorems.T_102199.FiniteTruncations
public import DartLean.Slop.RingTheorems.T_102199.LocalCases
public import DartLean.Slop.RingTheorems.T_102199.ResidualQuotient
public import DartLean.Slop.RingTheorems.T_102199.ResidualSections

@[expose] public section

/-! # Assembly of the proper commutator case -/

/-! ## Finiteness and compactness from the separated quotient -/

namespace DartLean.T102199

open _root_.Cardinal

universe u

variable {R : Type u} [Ring R]

/-- If every countable family is redundant modulo an ideal, the quotient has only
finite semisimple sections. -/
theorem finiteSemisimpleSections_of_redundant_mod [IsLocalRing R] (I : Ideal R)
    (hI : ∀ a : ℕ → R, ∃ n, a n ∈ Ideal.span (a '' {i | i ≠ n}) ⊔ I) :
    FiniteSemisimpleSections R (R ⧸ I) := by
  classical
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  by_contra! hκinf
  obtain ⟨C, D, hD, rfl⟩ := hκ
  let k := R ⧸ Ring.jacobson R
  let Q := C ⧸ D
  let _ : Module k Q := hD.module
  let _ : IsScalarTower R k Q := hD.isScalarTower
  let b := Module.Free.chooseBasis k Q
  have hc : Cardinal.lift.{u} (#ℕ) ≤ #(Module.Free.ChooseBasisIndex k Q) := by
    rwa [mk_nat, lift_aleph0, ← Module.Free.rank_eq_card_chooseBasisIndex]
  obtain ⟨j⟩ := (Cardinal.lift_mk_le' (α := ℕ) (β := Module.Free.ChooseBasisIndex k Q)).mp
    (by simpa only [lift_uzero] using hc)
  let v (i : ℕ) := b (j i)
  have hv : LinearIndependent k v := b.linearIndependent.comp j j.injective
  let E := Submodule.comap I.mkQ C
  let f : E →ₗ[R] C := (I.mkQ.comp E.subtype).codRestrict C fun x => x.property
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := I.mkQ_surjective x.val
    exact ⟨⟨y, show I.mkQ y ∈ C from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  let g := D.mkQ.comp f
  have hg : Function.Surjective g := D.mkQ_surjective.comp hf
  choose x hx using fun n => hg (v n)
  let a (n : ℕ) := (x n).val
  obtain ⟨n, hn⟩ := hI a
  let P := Submodule.span k (v '' {i | i ≠ n})
  let J := Submodule.map E.subtype (Submodule.comap g (P.restrictScalars R))
  have hs : Ideal.span (a '' {i | i ≠ n}) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨x i, ?_, rfl⟩
    change g (x i) ∈ P
    rw [hx]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hi : I ≤ J := by
    intro y hy
    have hz : I.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hy
    have hyE : y ∈ E := by change I.mkQ y ∈ C; rw [hz]; exact C.zero_mem
    refine ⟨⟨y, hyE⟩, ?_, rfl⟩
    have hfy : f ⟨y, hyE⟩ = 0 := Subtype.ext hz
    change D.mkQ (f ⟨y, hyE⟩) ∈ P
    rw [hfy, map_zero]
    exact P.zero_mem
  obtain ⟨y, hy, hya⟩ := Submodule.mem_map.mp (sup_le hs hi hn)
  have hyx : y = x n := Subtype.ext hya
  change g y ∈ P at hy
  rw [hyx, hx] at hy
  apply (linearIndependent_iff_notMem_span.mp hv n)
  change v n ∈ Submodule.span k (v '' {i | i ≠ n}) at hy
  rw [show ({i | i ≠ n} : Set ℕ) = Set.univ \ {n} by ext i; simp] at hy
  exact hy

/-- A linearly compact module has finite semisimple sections. -/
theorem finiteSemisimpleSections_of_linearlyCompact {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsLinearlyCompact R M) : FiniteSemisimpleSections R M := by
  intro C D hs
  let _ := hs
  have hQ := (h.of_le C).of_surjective D.mkQ D.mkQ_surjective
  exact ((IsSemisimpleModule.finite_tfae (R := R) (M := C ⧸ D)).out 3 1).mp
    hQ.isArtinian_of_isSemisimpleModule

namespace AnnihilatorTransport

local notation "H" => (commutatorIdeal R : Ideal R)

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation:max "Φ(" I ")" => doubleRightAnnihilator hl I
local notation "T" => (⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n))
local notation "D" => ((⨅ n : ℕ, commutatorIdeal R ^ n) : Ideal R)
local notation "W" => leftAnnihilator (D : Set R)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)
variable {h : R} (hh : h ∈ commutatorIdeal R) (ho : ∀ i, ν h ∉ a.P i)

include hl hi a ht in
/-- The separated quotient is linearly compact over the original ring. -/
theorem isLinearlyCompact_separatedQuotient : IsLinearlyCompact R (R ⧸ T) := by
  let _ := hl T
  exact isLinearlyCompact_quotient_module_of_closed_above hi T
    fun _ hI => closed_above_intersection hl a ht hI

include hl hi a ht in
/-- The separated quotient has finite semisimple sections. -/
theorem finiteSemisimpleSections_separatedQuotient : FiniteSemisimpleSections R (R ⧸ T) :=
  finiteSemisimpleSections_of_linearlyCompact (isLinearlyCompact_separatedQuotient hl hi a ht)

include hl hr hi hd ht hν hh ho in
/-- Redundancy in the separated quotient passes to the quotient by the intersection
of the actual commutator powers. -/
theorem finiteSemisimpleSections_actualQuotient [IsLocalRing R] :
    FiniteSemisimpleSections R (R ⧸ D) := by
  apply finiteSemisimpleSections_of_redundant_mod
  intro x
  obtain ⟨n, hn⟩ := exists_redundant_mod_of_finiteSemisimpleSections T
    (finiteSemisimpleSections_separatedQuotient hl hi a ht) (ν ∘ x)
  let I := Ideal.span (x '' {i | i ≠ n})
  have hspan : Ideal.span ((ν ∘ x) '' {i | i ≠ n}) ≤ Φ(I) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact nu_span_le hl hr hi hν I (Ideal.subset_span ⟨j, hj, rfl⟩)
      (Ideal.mem_span_singleton_self _)
  exact ⟨n, actual_closed hl hr hi hd a ht hν hh ho
    ((mem_iInf_sup_powers_iff hl hr hi hd a (hν (x n)) I).mpr
      (sup_le_sup hspan le_rfl hn))⟩

include hl hr hi in
/-- Finiteness of semisimple sections of the actual quotient also controls its
left annihilator. -/
theorem finiteSemisimpleSections_actualAnnihilator [IsLocalRing R]
    (hs : IsSimpleModule R (Ring.socle R)) (hSF : FiniteSemisimpleSections R (R ⧸ D)) :
    FiniteSemisimpleSections R (W : Ideal R) := by
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  by_contra! hinf
  let e := idealSection_botEquiv W
  obtain ⟨μ, hlt, hμ⟩ := (hκ.of_injective e.symm.toLinearMap e.symm.injective).annihilator_growth
    hl hr hi hs bot_le hinf
  have hbot : duoRightAnnihilator hl (⊥ : Ideal R) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _ y hy
    rw [(Submodule.mem_bot R).mp hy, zero_mul]
  have e' : IdealSection (duoRightAnnihilator hl (⊥ : Ideal R)) (duoRightAnnihilator hl W) ≃ₗ[R]
      R ⧸ duoRightAnnihilator hl W := by
    rw [hbot]
    exact idealSection_topEquiv _
  have hD : D ≤ duoRightAnnihilator hl W := fun x hx y hy => hy x hx
  let q := Submodule.factor hD
  have hq : Function.Surjective q := Submodule.factor_surjective _
  have hμ' := (hμ.of_injective e'.toLinearMap e'.injective).of_surjective q hq
  exact (hinf.trans_lt hlt).not_ge (finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hSF μ hμ').le

include hl hr hi hd ht hν hh ho in
/-- Every element annihilating the intersection already annihilates a finite
commutator power. -/
theorem exists_mem_commutatorPowerAnnihilator_of_mem_actualAnnihilator {s : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ c : R, c * t = s) {x : R} (hx : x ∈ W) :
    ∃ n, x ∈ commutatorPowerAnnihilator n := by
  by_contra! hbad
  have he (n : ℕ) : s ∈ H ^ n * Ideal.span {x} := by
    have hn : ¬ ∀ b ∈ H ^ n, b * x = 0 :=
      fun hb => hbad n ((mul_pow_commutatorIdeal_eq_zero_iff hl hr n x).mp hb)
    push Not at hn
    obtain ⟨b, hb, hbx⟩ := hn
    obtain ⟨c, hc⟩ := hgen (b * x) hbx
    rw [← hc, ← mul_assoc]
    exact Ideal.mul_mem_mul ((H ^ n).mul_mem_left c hb) (Ideal.mem_span_singleton_self _)
  have hmem : s ∈ D * Ideal.span {x} := by
    rw [commute_intersection hl hr hi hd a ht hν hh ho]
    exact (Submodule.mem_iInf _).mpr he
  rw [← commute_intersection_left hl hr hi hd a ht hν hh ho] at hmem
  have hzero : (Ideal.span {x} : Ideal R) * D ≤ ⊥ := by
    apply Ideal.mul_le.mpr
    intro y hy d had
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, hx d had, mul_zero]
    exact zero_mem _
  exact hs ((Submodule.mem_bot R).mp (hzero hmem))

include hl hr hi hd ht hν hh ho in
/-- The actual annihilator is linearly compact since all its cyclic submodules lie
in finite-power annihilators with finite semisimple sections. -/
theorem linearlyCompact_actualAnnihilator [IsLocalRing R]
    (hsoc : IsSimpleModule R (Ring.socle R))
    (hSF : FiniteSemisimpleSections R (R ⧸ H)) {s : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ c : R, c * t = s) :
    IsLinearlyCompact R (W : Ideal R) := by
  let _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) := inferInstance
  refine linearlyCompact_of_cyclic_of_finite_semisimple_sections (fun x => ?_)
    (finiteSemisimpleSections_actualAnnihilator hl hr hi hsoc
      (finiteSemisimpleSections_actualQuotient hl hr hi hd a ht hν hh ho))
  obtain ⟨n, hn⟩ := exists_mem_commutatorPowerAnnihilator_of_mem_actualAnnihilator
    hl hr hi hd a ht hν hh ho hs hgen x.property
  let Wn : Ideal R := commutatorPowerAnnihilator n
  let E := Submodule.span R {x}
  let i := (W : Ideal R).subtype
  let f : E →ₗ[R] Wn := (i.comp E.subtype).codRestrict Wn fun y => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
    change y.val.val ∈ Wn
    rw [← congrArg Subtype.val hc]
    exact Wn.mul_mem_left c hn
  have hf : Function.Injective f :=
    (LinearMap.injective_codRestrict_iff _).mpr
      ((Submodule.subtype_injective (W : Ideal R)).comp E.subtype_injective)
  let e := LinearEquiv.ofInjective f hf
  have hWn := linearlyCompact_commutatorPowerAnnihilator hl hr hi hs hgen n
    (finiteSemisimpleSections_commutatorPowerAnnihilator hl hr hi hsoc hSF n)
  exact (hWn.of_le f.range).of_surjective e.symm.toLinearMap e.symm.surjective

end AnnihilatorTransport

end DartLean.T102199

/-! ## The common core, actual intersection, and closed envelope in the proper case -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- The ideals and finiteness properties used in the residual step. -/
structure ProperCommutatorResidualData (hl : P_84.left R) where
  U : Ideal R
  D : Ideal R
  T : Ideal R
  core_le_actual : U ≤ D
  actual_le_commutator : D ≤ commutatorIdeal R
  core_closed : IsClosedIdeal U
  core_compact : IsLinearlyCompact R U
  actual_square_sup_core :
    letI := hl D
    D = D * D ⊔ U
  actual_commute (x : R) :
    letI := hl D
    Ideal.span {x} * D = D * Ideal.span {x}
  core_ann_eq : leftAnnihilator (U : Set R) = duoRightAnnihilator hl U
  actual_ann_eq : leftAnnihilator (D : Set R) = duoRightAnnihilator hl D
  core_inf_ann_le : U ⊓ leftAnnihilator (U : Set R) ≤ leftAnnihilator (D : Set R)
  actual_quotient_finite : FiniteSemisimpleSections R (R ⧸ D)
  actual_ann_finite : FiniteSemisimpleSections R (leftAnnihilator (D : Set R))
  core_ann_quotient_finite : FiniteSemisimpleSections R (R ⧸ leftAnnihilator (U : Set R))
  envelope_closed : IsClosedIdeal T
  actual_le_envelope : D ≤ T
  envelope_le_of_closed {I : Ideal R} : IsClosedIdeal I → D ≤ I → T ≤ I
  envelope_quotient_compact : IsLinearlyCompact R (R ⧸ T)

private theorem finiteSemisimpleSections_quotient_core_ann [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R)
    (hs : IsSimpleModule R (Ring.socle R)) (U : Ideal R)
    (hc : IsClosedIdeal U) (hU : IsLinearlyCompact R U) :
    FiniteSemisimpleSections R (R ⧸ leftAnnihilator (U : Set R)) := by
  let V := leftAnnihilator (U : Set R)
  have he : duoRightAnnihilator hl V = U := by
    ext x
    exact ⟨(isClosedIdeal_iff U).mp hc x, fun hx z hz => hz x hx⟩
  have ht : duoRightAnnihilator hl (⊤ : Ideal R) = ⊥ := by
    ext x
    exact ⟨fun hx => (Submodule.mem_bot R).mpr (by simpa using hx 1 Submodule.mem_top),
      fun hx z _ => by rw [(Submodule.mem_bot R).mp hx, mul_zero]⟩
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  by_contra! hκ'
  let e := idealSection_topEquiv V
  obtain ⟨μ, hμ, hμ'⟩ := (hκ.of_injective e.symm.toLinearMap e.symm.injective).annihilator_growth
    hl hr hi hs le_top hκ'
  have e' : IdealSection (duoRightAnnihilator hl V) (duoRightAnnihilator hl (⊤ : Ideal R)) ≃ₗ[R] U := by
    rw [ht, he]
    exact idealSection_botEquiv _
  have hfin := finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp
    (finiteSemisimpleSections_of_linearlyCompact hU) μ (hμ'.of_injective e'.toLinearMap e'.injective)
  exact (hκ'.trans_lt hμ).not_ge hfin.le

open AnnihilatorTransport in
/-- Reduce the nonzero proper commutator case to the residual criterion. -/
theorem leftLinearlyCompact_of_proper_commutator_of_residual [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R) (hdual : P_91.left R)
    (hs : IsSimpleModule R (Ring.socle R)) (hsoc : P_101.left R)
    (_hH0 : commutatorIdeal R ≠ ⊥) (hH1 : commutatorIdeal R ≠ ⊤)
    (finish : ProperCommutatorResidualData hl → P_170.left R) :
    P_170.left R := by
  let H := commutatorIdeal R
  let _ := hl H
  have hSF := finiteSemisimpleSections_commutatorQuotient hl hr hinj hH1 hs hsoc
  obtain ⟨s, hsS, hs0, hgen⟩ := exists_socle_generator hinj hsoc
  have hkasch : P_81.left R :=
    T_252_mirror ⟨(inferInstance : IsLocalRing R), fun h => hs0 ((Submodule.mem_bot R).mp (h ▸ hsS))⟩
  choose ν hν using exists_element hl hr hinj hkasch hs0 hgen
  have ht (n : ℕ) (I : Ideal R) (hle : doubleRightAnnihilator hl (H ^ n) ≤ I) :
      IsClosedIdeal I :=
    isClosedIdeal_of_closedCommutatorPower_le hl hr hinj hs0 hgen n
      (linearlyCompact_commutatorPowerAnnihilator hl hr hinj hs0 hgen n
        (finiteSemisimpleSections_commutatorPowerAnnihilator hl hr hinj hs hSF n)) I hle
  obtain ⟨a⟩ := SeparatedHyp.of_truncations hl hr hinj hH1 ht
  obtain ⟨h, hh, hνo, ho⟩ := full_support hl hr hinj hν hdual a ht
  let U := supportCore hl a
  let D := ⨅ n : ℕ, H ^ n
  let T := ⨅ n : ℕ, doubleRightAnnihilator hl (H ^ n)
  let P := ⨅ i : Fin a.indexCount, a.P i
  have hTc := isLinearlyCompact_separatedQuotient hl hinj a ht
  have hTP : T ≤ P := le_iInf a.le
  have hPc : IsLinearlyCompact R (R ⧸ P) :=
    hTc.of_surjective (Submodule.factor hTP) (Submodule.factor_surjective hTP)
  have hWc := linearlyCompact_actualAnnihilator hl hr hinj hdual a ht hν hh hνo hs hSF hs0 hgen
  have hUc := supportCore_linearCompact (hl := hl) (hr := hr) (hi := hinj) (hd := hdual)
    a ht hν hh hνo ho hs hPc hWc hs0 hgen
  have hUclosed := supportCore_closed hl hr hinj a
  have hDfinite := finiteSemisimpleSections_actualQuotient hl hr hinj hdual a ht hν hh hνo
  obtain ⟨hUeq, hUinf⟩ := core_ann_closed hl hr hinj hdual a ht hν hh hνo ho hs0 hgen
  exact finish
    { U := U
      D := D
      T := T
      core_le_actual := supportCore_le_actual hl a hh ho
      actual_le_commutator := actual_le_H hl
      core_closed := hUclosed
      core_compact := hUc
      actual_square_sup_core := actual_square_sup_core hl hr hinj hdual a ht hν hh hνo ho
      actual_commute := commute_intersection_left hl hr hinj hdual a ht hν hh hνo
      core_ann_eq := hUeq
      actual_ann_eq := actual_ann_eq hl hr hinj hdual a ht hν hh hνo
      core_inf_ann_le := hUinf
      actual_quotient_finite := hDfinite
      actual_ann_finite := finiteSemisimpleSections_actualAnnihilator hl hr hinj hs hDfinite
      core_ann_quotient_finite := finiteSemisimpleSections_quotient_core_ann hl hr hinj hs U hUclosed hUc
      envelope_closed := closed_above_intersection hl a ht le_rfl
      actual_le_envelope := actual_le_separated hl hr
      envelope_le_of_closed := fun hI hDI => actual_envelope_min hl hr hinj hdual a ht hν hh hνo hs0 hgen hI hDI
      envelope_quotient_compact := hTc }

end DartLean.T102199

/-! ## Finiteness of semisimple sections from the hollow residual -/

namespace DartLean.T102199

open _root_.Cardinal MulOpposite

universe u

variable {R : Type u} [Ring R] [IsLocalRing R]

private theorem sectionRank_zero : SectionRank R R 0 := by
  let C : Submodule R R := ⊥
  let D : Submodule R C := ⊥
  have h : Module.IsTorsionBySet R (C ⧸ D) (Ring.jacobson R : Set R) :=
    fun _ _ => Subsingleton.elim _ _
  let _ := h.module
  exact ⟨C, D, h, Module.rank_zero_iff_of_free.mpr inferInstance⟩

private theorem finiteSemisimpleSections_opposite_quotient
    (hl : P_84.left R) (hr : P_84.right R) (D : Ideal R)
    (hD : FiniteSemisimpleSections R (R ⧸ D)) :
    FiniteSemisimpleSections Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ DuoSocle.opIdealOrderIso hl hr D) := by
  let o := DuoSocle.opIdealOrderIso hl hr
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ h
  let e : IdealSection (o ⊤) (o D) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ ⧸ o D := by
    rw [o.map_top]
    exact idealSection_topEquiv _
  have h' := (h.of_injective e.symm.toLinearMap e.symm.injective).unopposite hl hr
    (le_top : D ≤ ⊤)
  let e' := idealSection_topEquiv D
  exact finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hD κ
    (h'.of_injective e'.toLinearMap e'.injective)

section Residual

variable {Y : Type u} [Ring Y] [IsLocalRing Y]
variable (σ : R →+* Yᵐᵒᵖ) (hσ : Function.Surjective σ)
variable (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
variable (hs : IsSimpleModule R (Ring.socle R))
variable (yl : P_84.left Y) (yr : P_84.right Y) (C : ResidualClosure Y)
variable {I : Ideal Y} (G : HollowDecomposition I) (hIH : I ≤ commutatorIdeal Y)
variable (hIJ : I ≤ Ring.jacobson Y)
variable (D : Ideal R) (hDI : D ≤ Ideal.comap σ (DuoSocle.opIdealOrderIso yl yr I))
variable (hAnn : ∀ x : R, (∀ a ∈ D, a * x = 0) → (∀ a ∈ D, x * a = 0))
variable (hD : FiniteSemisimpleSections R (R ⧸ D))

local notation "o" => DuoSocle.opIdealOrderIso hl hr
local notation "oy" => DuoSocle.opIdealOrderIso yl yr
private abbrev directionSection {Y : Type u} [Ring Y] {I : Ideal Y} (G : HollowDecomposition I)
    (yl : P_84.left Y) (yr : P_84.right Y) (i : G.ι) (x : Y) :=
  ResidualCut.IntermediateSection yl yr (G.ideal i) (principalCut (G.ideal i) x)

local notation "Z" => directionSection G yl yr

include hσ hl hr hi hs C G hIH hDI hAnn hD in
private theorem bound_one_direction (i : G.ι) (x : Y) :
    ∃ ν, SectionRank R R ν ∧
      ∀ κ, SectionRank Yᵐᵒᵖ (Z i x) κ → κ ≤ max ℵ₀ ν := by
  let N := Z i x
  let _ : Module R N := Module.compHom N σ
  have htY := ResidualCut.intermediate_torsion G yl yr C hIH i (principalCut (G.ideal i) x)
  have ht : Module.IsTorsionBySet R N (D : Set R) := fun z a =>
    htY (x := z) (a := ⟨σ a, hDI a.property⟩)
  have hdualT : Module.IsTorsionBySet Rᵐᵒᵖ (N →ₗ[R] R) (o D : Set Rᵐᵒᵖ) := by
    intro f a
    apply LinearMap.ext
    intro z
    change f z * a.val.unop = 0
    refine hAnn (f z) (fun d hd => ?_) a.val.unop a.property
    change d • f z = 0
    rw [← map_smul, ht (x := z) (a := ⟨d, hd⟩), map_zero]
  let _ : IsDivisionRing (R ⧸ Ring.jacobson R) :=
    ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  let _ : IsDivisionRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  obtain ⟨ν, hν, hbound⟩ := exists_sectionRank_dual_bound (R := R) (S := Rᵐᵒᵖ) (M := N) (E := R) hi
    (cyclic_finiteSemisimpleSections_of_torsion D hD ht)
    (cyclic_finiteSemisimpleSections_of_torsion (o D)
      (finiteSemisimpleSections_opposite_quotient hl hr D hD) hdualT)
    (fun Q => let ⟨h, hb, _⟩ := duo_dual_rank hl hr hs Q; ⟨h, hb⟩)
  let V := oy (ResidualCut.upper (G.ideal i) (principalCut (G.ideal i) x))
  let J := Submodule.comap V.subtype
    (oy (principalCut (G.ideal i) x ⊔ leftAnnihilator (G.ideal i : Set Y)))
  have hsec : IsModuleSection Yᵐᵒᵖ N Yᵐᵒᵖ :=
    isModuleSection_of_injective_surjective V.subtype V.subtype_injective J.mkQ J.mkQ_surjective
  have hsecR : IsModuleSection R N R := hsec.of_ringHom_surjective σ hσ
  have hdsec : IsModuleSection Rᵐᵒᵖ (N →ₗ[R] R) (R →ₗ[R] R) :=
    IsModuleSection.dual (R := R) (M := R) (Q := N) hi hsecR
  have hν' : SectionRank Rᵐᵒᵖ (R →ₗ[R] R) ν := hν.of_moduleSection hdsec
  let e := dualRegularEquiv R
  refine ⟨ν, (hν'.of_injective e.toLinearMap e.injective).regular_unopposite hl hr, ?_⟩
  intro κ hκ
  exact hbound κ (hκ.of_surjective_local_semilinear hσ (scalarRestrictionMap σ)
    (fun x => ⟨x, rfl⟩))

include hσ hl hr hi hs C G hIH hIJ hDI hAnn hD in
private theorem bound_direction (i : G.ι) :
    ∃ ν, SectionRank R R ν ∧
      ∀ x, principalCut (G.ideal i) x < G.ideal i → principalCut (G.ideal i) x ≠ ⊥ →
      ∀ κ, SectionRank Yᵐᵒᵖ (Z i x) κ → κ ≤ max ℵ₀ ν := by
  by_cases h : ∃ x, principalCut (G.ideal i) x < G.ideal i ∧ principalCut (G.ideal i) x ≠ ⊥
  · obtain ⟨y, hy, hy₀⟩ := h
    obtain ⟨ν, hν, hb⟩ := bound_one_direction σ hσ hl hr hi hs yl yr C G hIH D hDI hAnn hD i y
    refine ⟨ν, hν, fun x hx hx₀ κ hκ => ?_⟩
    obtain ⟨e⟩ := ResidualCut.section_equiv yl yr C ((le_iSup G.ideal i).trans (G.sup_eq.le.trans hIH))
      (G.idem i) (G.hollow i) ((le_iSup G.ideal i).trans (G.sup_eq.le.trans hIJ)) hx hx₀ hy hy₀
    exact hb κ (hκ.of_injective e.toLinearMap e.injective)
  · exact ⟨0, sectionRank_zero, fun x hx hx₀ _ _ => (h ⟨x, hx, hx₀⟩).elim⟩

include hσ hl hr hi hs C G hIH hIJ hDI hAnn hD in
/-- The residual directions and the ambient annihilator growth rule out
infinite rank in the original ring. -/
theorem finiteSemisimpleSections_of_hollow_residual
    (hker : FiniteSemisimpleSections R (RingHom.ker σ))
    (hquot : FiniteSemisimpleSections Yᵐᵒᵖ (Yᵐᵒᵖ ⧸ oy I))
    (hann : FiniteSemisimpleSections Yᵐᵒᵖ (oy (leftAnnihilator (I : Set Y)))) :
    FiniteSemisimpleSections R R := by
  classical
  let _ := G.finite
  let _ := Fintype.ofFinite G.ι
  choose ν hν hb using bound_direction σ hσ hl hr hi hs yl yr C G hIH hIJ D hDI hAnn hD
  let β := max ℵ₀ (Finset.univ.sup ν)
  have hb' (i : G.ι) (x : Y) (hx : principalCut (G.ideal i) x < G.ideal i)
      (hx₀ : principalCut (G.ideal i) x ≠ ⊥) (κ : Cardinal.{u})
      (hκ : SectionRank Yᵐᵒᵖ (Z i x) κ) : κ ≤ β :=
    (hb i x hx hx₀ κ hκ).trans (max_le_max le_rfl (Finset.le_sup (f := ν) (Finset.mem_univ _)))
  have hResidual (κ : Cardinal.{u}) (hκ : SectionRank Yᵐᵒᵖ Yᵐᵒᵖ κ) : κ ≤ β :=
    ResidualCut.rank_bound_of_intermediate G yl yr C hIH hIJ le_sup_left
      (fun r hr => ((finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hquot) r hr).le.trans le_sup_left)
      (fun r hr => ((finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hann) r hr).le.trans le_sup_left)
      hb' hκ
  let _ : IsDivisionRing (R ⧸ Ring.jacobson R) :=
    ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  let p := (RingHom.ker σ).liftQ σ.toSemilinearMap le_rfl
  have hp : Function.Bijective p := ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), by
    intro y
    obtain ⟨x, rfl⟩ := hσ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have hBound (κ : Cardinal.{u}) (hκ : SectionRank R R κ) : κ ≤ β := by
    obtain ⟨l, r, hl', hr', hsum⟩ := hκ.cut (RingHom.ker σ)
    exact hsum ▸ add_le_of_le le_sup_left
      (((finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hker) l hl').le.trans le_sup_left)
      (hResidual r (hr'.of_bijective_local_semilinear hσ p hp))
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  by_contra! hκ₀
  obtain ⟨ρ, hρ, hρ'⟩ := hκ.regular_growth hl hr hi hs hκ₀
  have hβ : ℵ₀ < β := (hκ₀.trans_lt hρ).trans_le (hBound ρ hρ')
  have hsν : ℵ₀ < Finset.univ.sup ν := by
    by_contra! h
    exact hβ.not_ge (max_le le_rfl h)
  have hn : (Finset.univ : Finset G.ι).Nonempty := by
    by_contra h
    have hh := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hh, Finset.sup_empty] at hsν
    exact (not_lt_of_ge zero_le) hsν
  obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ hn ν
  have hβ' : SectionRank R R β := by
    rw [show β = Finset.univ.sup ν from max_eq_right hsν.le, he]
    exact hν i
  obtain ⟨ρ', hρ'', hρ'''⟩ := hβ'.regular_growth hl hr hi hs hβ.le
  exact hρ''.not_ge (hBound ρ' hρ''')

end Residual

end DartLean.T102199

/-! ## Compactness of the original ring from its hollow residual -/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R] [IsLocalRing R]

private theorem finite_of_surjective_local_semilinear {A B M N : Type u} [Ring A] [Ring B]
    [IsLocalRing A] [IsLocalRing B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {σ : A →+* B} (hσ : Function.Surjective σ) (f : M →ₛₗ[σ] N)
    (hf : Function.Surjective f) (hM : FiniteSemisimpleSections A M) : FiniteSemisimpleSections B N :=
  finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr fun κ hκ =>
    finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hM κ
      (hκ.of_surjective_local_semilinear hσ f hf)

private theorem finite_unopposite {A : Type u} [Ring A] [IsLocalRing A]
    (hl : P_84.left A) (hr : P_84.right A) (h : FiniteSemisimpleSections Aᵐᵒᵖ Aᵐᵒᵖ) :
    FiniteSemisimpleSections A A := by
  let o := DuoSocle.opIdealOrderIso hl hr
  let eL : IdealSection (⊤ : Ideal A) ⊥ ≃ₗ[A] A :=
    (idealSection_topEquiv ⊥).trans (Submodule.quotEquivOfEqBot _ rfl)
  let eR : IdealSection (o ⊤) (o ⊥) ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := by
    rw [o.map_top, o.map_bot]
    exact (idealSection_topEquiv ⊥).trans (Submodule.quotEquivOfEqBot _ rfl)
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  exact finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp h κ
    (((hκ.of_injective eL.symm.toLinearMap eL.symm.injective).opposite hl hr bot_le).of_injective
      eR.toLinearMap eR.injective)

variable (hl : P_84.left R) (hr : P_84.right R) (A : ProperCommutatorResidualData hl)
local notation "U" => A.U
local notation "D" => A.D
local notation "V" => leftAnnihilator (U : Set R)
local notation "W" => leftAnnihilator (D : Set R)
local notation "T" => A.T

omit [IsLocalRing R] in
private theorem actual_and_core_annihilators {x : R} (hx : x ∈ V)
    (hDx : ∀ d ∈ D, d * x ∈ U) : x ∈ W := by
  let _ := hl U
  let _ := hl D
  let _ := hl V
  have hxU : x ∈ duoRightAnnihilator hl U := A.core_ann_eq ▸ hx
  have hD₂ : ∀ d ∈ D * D, d * x = 0 := by
    intro d hd
    refine Submodule.mul_induction_on hd (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have hbx : b * x ∈ U ⊓ V := ⟨hDx b hb, (V).mul_mem_left b hx⟩
      have hw : b * x ∈ duoRightAnnihilator hl D := A.actual_ann_eq ▸ A.core_inf_ann_le hbx
      rw [mul_assoc, hw a ha]
    · rw [add_mul, ha, hb, add_zero]
  have hzero (d : R) (hd : d ∈ D) : d * x = 0 := by
    obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp (A.actual_square_sup_core ▸ hd)
    rw [add_mul, hD₂ a ha, hxU u hu, zero_add]
  exact A.actual_ann_eq.symm ▸ (show x ∈ duoRightAnnihilator hl D from hzero)

omit [IsLocalRing R] in
private theorem finite_lift_of_residual_annihilator (X : Ideal R)
    (hX : ∀ x ∈ X, ∀ d ∈ D, d * x ∈ U) : FiniteSemisimpleSections R X := by
  let f := (V : Ideal R).mkQ.comp X.subtype
  let K := LinearMap.ker f
  let g : K →ₗ[R] W := (X.subtype.comp K.subtype).codRestrict W fun x =>
    actual_and_core_annihilators hl A ((Submodule.Quotient.mk_eq_zero V).mp x.property)
      (hX x.val.val x.val.property)
  have hg : Function.Injective g := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : W => z.val) h))
  have hK := A.actual_ann_finite.of_injective g hg
  have hImg := A.core_ann_quotient_finite.of_injective f.range.subtype f.range.subtype_injective
  have hXK := hImg.of_surjective f.quotKerEquivRange.symm.toLinearMap f.quotKerEquivRange.symm.surjective
  exact FiniteSemisimpleSections.of_submodule_quotient hK hXK

include hl hr A in
open ResidualClosure in
/-- Finish the proper commutator case with the residual quotient. -/
theorem leftLinearlyCompact_of_residual_data (hinj : P_80.left R) (hd : P_91.left R)
    (hs : IsSimpleModule R (Ring.socle R)) (hsoc : P_101.left R)
    (hH : commutatorIdeal R ≠ ⊤) : P_170.left R := by
  let _ := hl U
  let _ := hl D
  let Q := R ⧸ U
  let Y := Qᵐᵒᵖ
  let f : R →+* Q := Ideal.Quotient.mk U
  let σ : R →+* Yᵐᵒᵖ := (RingEquiv.opOp Q).toRingHom.comp f
  have hσ : Function.Surjective σ := (RingEquiv.opOp Q).surjective.comp Ideal.Quotient.mk_surjective
  have hDJ := A.actual_le_commutator.trans (commutatorIdeal_le_jacobson hH)
  have hUne : U ≠ ⊤ := ne_top_of_le_ne_top hH (A.core_le_actual.trans A.actual_le_commutator)
  let _ : IsLocalRing Y := oppositeQuotient_isLocalRing U hUne
  let _ := TauCeti.IsLocalRing.instDivisionRingQuotientJacobson Y
  let yl : P_84.left Y := oppositeQuotient_leftDuo hr U
  let yr : P_84.right Y := oppositeQuotient_rightDuo hl U
  let I := image hl hr U D
  let C := ofOppositeQuotient hl hr U hinj A.core_closed
  let o := DuoSocle.opIdealOrderIso yl yr
  have hI : I * I = I := image_idempotent hl hr U A.actual_square_sup_core
  have hIH : I ≤ commutatorIdeal Y := image_le_commutator hl hr U A.actual_le_commutator
  have hIJ : I ≤ Ring.jacobson Y := image_le_jacobson hl hr U hUne hDJ
  have hN := image_normal hl hr U A.actual_commute
  obtain ⟨s, hsS, hs0, hgen⟩ := exists_socle_generator hinj hsoc
  have hSocNe : Ring.socle R ≠ ⊥ := fun h => hs0 (Ideal.mem_bot.mp (h ▸ hsS))
  have hDAnn (x : R) : (∀ y ∈ D, y * x = 0) ↔ (∀ y ∈ D, x * y = 0) := by
    change x ∈ duoRightAnnihilator hl D ↔ x ∈ W
    rw [← A.actual_ann_eq]
  have hUAnn (x : R) : (∀ y ∈ U, y * x = 0) ↔ (∀ y ∈ U, x * y = 0) := by
    change x ∈ duoRightAnnihilator hl U ↔ x ∈ V
    rw [← A.core_ann_eq]
  have _ : Finite (AvoidingIdealFamily ⊥ I) := finite_avoiding_image hl hr U A.core_le_actual
    (finite_avoidingIdealFamily hl hr hd hinj hs0 hgen A.core_le_actual A.actual_square_sup_core.le
      hDAnn hUAnn)
  obtain ⟨G⟩ := hollowDecomposition_of_finite_avoiding C yl yr hI hIH hIJ
  have hpull : pull hl hr U I = D := by
    rw [pull_image, sup_eq_left.mpr A.core_le_actual]
  have hDI : D ≤ Ideal.comap σ (o I) := by
    intro d hd'
    change op (f d) ∈ I
    exact (mem_pull hl hr U).mp (hpull.symm ▸ hd')
  have hker : RingHom.ker σ = U := by
    ext x
    change op (op (f x)) = 0 ↔ x ∈ U
    rw [← op_zero, op_inj, ← op_zero, op_inj, Ideal.Quotient.eq_zero_iff_mem]
  have hkerF : FiniteSemisimpleSections R (RingHom.ker σ) := by
    rw [hker]
    exact finiteSemisimpleSections_of_linearlyCompact A.core_compact
  let p := (D).liftQ ((o I).mkQ.comp σ.toSemilinearMap) fun d hd' =>
    (Submodule.Quotient.mk_eq_zero _).mpr (hDI hd')
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, rfl⟩ := (o I).mkQ_surjective x
    obtain ⟨z, rfl⟩ := hσ y
    exact ⟨(D).mkQ z, rfl⟩
  have hquot := finite_of_surjective_local_semilinear hσ p hp A.actual_quotient_finite
  let J := leftAnnihilator (I : Set Y)
  let X := pull hl hr U J
  have hX (x : R) (hx : x ∈ X) (d : R) (hd' : d ∈ D) : d * x ∈ U := by
    have hh := ((mem_pull hl hr U).mp hx) (op (f d)) (hDI hd')
    change op (f (d * x)) = 0 at hh
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (op_injective hh)
  let g : X →ₛₗ[σ] o J := σ.toSemilinearMap.comp X.subtype |>.codRestrict (o J) fun x => x.property
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hσ y.val
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    exact (show σ x ∈ o J from hx.symm ▸ y.property)
  have hann := finite_of_surjective_local_semilinear hσ g hg (finite_lift_of_residual_annihilator hl A X hX)
  have hSF := finiteSemisimpleSections_of_hollow_residual σ hσ hl hr hinj hs yl yr C G
    hIH hIJ D hDI (fun x => (hDAnn x).mp) A.actual_quotient_finite hkerF hquot hann
  have hSFY' : FiniteSemisimpleSections Yᵐᵒᵖ Yᵐᵒᵖ :=
    finite_of_surjective_local_semilinear hσ σ.toSemilinearMap hσ hSF
  have hc : pull hl hr U (C.cl I) = T := pull_cl_image hl hr U hinj A.core_closed
    A.core_le_actual A.actual_le_envelope A.envelope_closed
    (fun _ hc hD => A.envelope_le_of_closed hc hD)
  let _ := yl (C.cl I)
  have hK := isLinearlyCompact_opposite_quotient hl hr U hc.ge A.envelope_quotient_compact
  have hY : P_170.left Y :=
    linearlyCompact_of_hollowDecomposition G C yl yr hIH hIJ
      (closed_jacobson_oppositeQuotient hl hr U hinj A.core_closed hUne hSocNe)
      (closed_span_mul_jacobson_oppositeQuotient hl hr U hinj A.core_closed hUne hSocNe)
      (image_ann_symmetric hl hr U hN) hN hK (finite_unopposite yl yr hSFY')
  have hQ : IsLinearlyCompact Q Q := isLinearlyCompact_of_unop
    (duo_of_surjective f Ideal.Quotient.mk_surjective hl)
    (duo_right_of_surjective f Ideal.Quotient.mk_surjective hr) hY
  exact IsLinearlyCompact.of_submodule_quotient A.core_compact
    (isLinearlyCompact_quotient_restrictScalars U hQ)

end DartLean.T102199
