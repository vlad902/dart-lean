module

public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.RingTheorems.T_100168
public import DartLean.Slop.Socle.TopSimpleSocleFG
public import DartLean.Slop.Socle.SocleAtom
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

namespace DartLean

/-! # Simple tops of left dual rings with nonzero right socle

Left duality makes the right socle semisimple on the left. An annihilator of a
maximal left submodule of that socle yields a rank-one right multiplication.
A simple right constituent then supplies an idempotent and a minimal right ideal
in the Jacobson quotient. The simple quotient is therefore semisimple.

Nicholson–Yousif gives the consequences of duality and the opposite
Kasch property (Proposition 6.36), but the reduction from nonzero socle to a
semisimple quotient is a separate argument.
-/

open MulOpposite
open PIRSocleFactor (rightSocle mem_rightSocle)

variable {R : Type*} [Ring R]

private theorem span_eq_of_atom {A : Type*} [Ring A] {I : Ideal A} (hI : IsAtom I)
    {x : A} (hx : x ∈ I) (hx0 : x ≠ 0) : Ideal.span {x} = I := by
  apply (hI.le_iff_eq (by simpa using hx0)).mp
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hx

private theorem leftAtom_of_rightAtom (hd : P_91.left R) {V : Ideal Rᵐᵒᵖ}
    (hV : IsAtom V) {v : R} (hv : op v ∈ V) (hv0 : v ≠ 0) :
    IsAtom (Ideal.span {v}) := by
  refine ⟨by simpa using hv0, fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hxspan : x ∈ Ideal.span {v} := hL.le hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxspan
  let : IsSimpleModule Rᵐᵒᵖ V := isSimpleModule_iff_isAtom.mpr hV
  let f := (LinearMap.mulRight Rᵐᵒᵖ (op c)).comp V.subtype
  have hf : Function.Injective f := by
    refine LinearMap.injective_of_ne_zero ?_
    intro h
    apply hx0
    exact (op_eq_zero_iff _).mp (by
      have hh := DFunLike.congr_fun h ⟨op v, hv⟩
      exact hh)
  have hvl : v ∈ L := by
    rw [← SetLike.mem_coe, ← hd L]
    intro b hb
    have hz : (c * v) * b = 0 := hb _ hx
    apply (op_eq_zero_iff _).mp
    have hmem : op (v * b) ∈ V := V.smul_mem (op b) hv
    have h : (⟨op (v * b), hmem⟩ : V) = 0 := hf (by
      change op (c * (v * b)) = f 0
      rw [← mul_assoc, hz, op_zero, map_zero])
    exact congrArg Subtype.val h
  exact hL.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr hvl)

private theorem rightSocle_le_socle (hd : P_91.left R) :
    rightSocle R ≤ Ring.socle R := by
  let U : Ideal Rᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ Ring.socle R}
      add_mem' := fun hx hy => (Ring.socle R).add_mem hx hy
      zero_mem' := (Ring.socle R).zero_mem
      smul_mem' := fun a x hx => by
        change x.unop * a.unop ∈ Ring.socle R
        exact Ideal.mul_mem_right a.unop (Ring.socle R) (show x.unop ∈ Ring.socle R from hx) }
  have hle : Ring.socle Rᵐᵒᵖ ≤ U := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun V hV v hv => ?_
    by_cases hz : v = 0
    · exact hz ▸ U.zero_mem
    exact (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr
      (leftAtom_of_rightAtom hd hV (by simpa using hv) (by simpa using hz))))
      (Ideal.mem_span_singleton_self v.unop)
  exact fun _ hx => hle hx

private theorem rightSocle_jacobson {x r : R} (hx : x ∈ rightSocle R)
    (hr : r ∈ Ring.jacobson R) : x * r = 0 := by
  have hr' : op r ∈ Ring.jacobson Rᵐᵒᵖ := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hr
  exact (op_eq_zero_iff _).mp (jacobson_mul_socle_eq_zero hr' (mem_rightSocle.mp hx))

private theorem mem_jacobson_of_rightSocle_annihilates
    (h29 : P_29 R) (hS : rightSocle R ≠ ⊥) {r : R}
    (hr : ∀ x ∈ rightSocle R, x * r = 0) : r ∈ Ring.jacobson R := by
  by_contra hn
  obtain ⟨n, s, t, heq⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 hn
  apply hS
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← mul_one x, ← heq, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hx' : x * s i ∈ rightSocle R := (Ring.socle Rᵐᵒᵖ).smul_mem (op (s i)) hx
  rw [← mul_assoc, ← mul_assoc, hr _ hx', zero_mul]

private theorem exists_simple_right_image (hd : P_91.left R) (h100 : P_100.right R) :
    ∃ (e v : R) (V : Ideal Rᵐᵒᵖ), IsAtom V ∧ V ≤ Ring.socle Rᵐᵒᵖ ∧
      op v ∈ V ∧ v ≠ 0 ∧ v * e = v ∧
      Submodule.map (LinearMap.mulRight R e) (rightSocle R) = Ideal.span {v} := by
  let T := rightSocle R
  have hT : T ≠ ⊥ := by
    intro he
    apply h100
    rw [eq_bot_iff]
    intro x hx
    have hx' : x.unop ∈ T := by simpa [T, mem_rightSocle] using hx
    rw [he, Submodule.mem_bot] at hx'
    simpa using hx'
  have : IsSemisimpleModule R T :=
    IsSemisimpleModule.of_injective (Submodule.inclusion (rightSocle_le_socle hd))
      (Submodule.inclusion_injective _)
  let : Nontrivial T := Submodule.nontrivial_iff_ne_bot.mpr hT
  obtain ⟨W, hW, _⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R T)).resolve_left top_ne_bot
  obtain ⟨N, hN⟩ := exists_isCompl W
  let N' := N.map T.subtype
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have hsN : (s : R) ∉ N' := by
    rintro ⟨z, hz, he⟩
    have hzs : z = s := Subtype.ext he
    exact hs0 (Submodule.disjoint_def.mp hN.disjoint s hs (hzs ▸ hz))
  have hsDual := hsN
  rw [← SetLike.mem_coe, ← hd N'] at hsDual
  change ¬ ∀ y : R, (∀ b ∈ N', b * y = 0) → (s : R) * y = 0 at hsDual
  push Not at hsDual
  obtain ⟨a, haN, hsa⟩ := hsDual
  let f := LinearMap.mulRight R a
  have hmap : Submodule.map f T = (W.map T.subtype).map f := by
    refine le_antisymm ?_ (Submodule.map_mono (by
      rintro _ ⟨w, hw, rfl⟩
      exact w.property))
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (⟨x, hx⟩ : T) ∈ W ⊔ N := hN.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, n, hn, he⟩ := Submodule.mem_sup.mp hx'
    refine ⟨w, ⟨w, hw, rfl⟩, ?_⟩
    have hxwn : (w : R) + (n : R) = x := congrArg Subtype.val he
    change (w : R) * a = x * a
    have hn' : (n : R) * a = 0 := haN _ ⟨n, hn, rfl⟩
    rw [← hxwn, add_mul, hn', add_zero]
  have hAtom : IsAtom (Submodule.map f T) := by
    rw [hmap, ← Submodule.map_comp]
    apply isAtom_map_of_isAtom _ hW
    intro he
    have hz : (s : R) * a ∈ W.map (f.comp T.subtype) := ⟨s, hs, rfl⟩
    rw [he, Submodule.mem_bot] at hz
    exact hsa hz
  have hv : ∃ V : Ideal Rᵐᵒᵖ, IsAtom V ∧ ∃ v : R, op v ∈ V ∧ v * a ≠ 0 := by
    by_contra! h
    have hzero : ∀ x ∈ Ring.socle Rᵐᵒᵖ, x.unop * a = 0 := by
      intro x hx
      rw [socle_eq_sSup_atoms, sSup_eq_iSup'] at hx
      induction hx using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy => rw [unop_add, add_mul, hx, hy, add_zero]
      | mem V x hx => exact h V.val V.property x.unop (by simpa using hx)
    exact hsa (hzero (op (s : R)) s.property)
  obtain ⟨V, hV, v, hvV, hva⟩ := hv
  have hVS : V ≤ Ring.socle Rᵐᵒᵖ := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hV)
  have hvaV : op (v * a) ∈ V := V.smul_mem (op a) hvV
  have hve : op v ∈ Ideal.span {op (v * a)} :=
    span_eq_of_atom hV hvaV (fun hz => hva ((op_eq_zero_iff _).mp hz)) ▸ hvV
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hve
  let e := a * b.unop
  have hve' : v * e = v := by
    have := congrArg MulOpposite.unop hb
    simpa [e, mul_assoc] using this
  have hv0 : v ≠ 0 := fun h => hva (by rw [h, zero_mul])
  refine ⟨e, v, V, hV, hVS, hvV, hv0, hve', ?_⟩
  have hcomp : Submodule.map (LinearMap.mulRight R e) T =
      Submodule.map (LinearMap.mulRight R b.unop) (Submodule.map f T) := by
    rw [← Submodule.map_comp]
    apply congrArg (fun g : R →ₗ[R] R => Submodule.map g T)
    exact LinearMap.ext fun x => (mul_assoc x a b.unop).symm
  have hmem : v ∈ Submodule.map (LinearMap.mulRight R e) T := ⟨v, hVS hvV, hve'⟩
  have hAtom : IsAtom (Submodule.map (LinearMap.mulRight R e) T) := by
    rw [hcomp]
    apply isAtom_map_of_isAtom _ hAtom
    rw [← hcomp]
    exact fun h => hv0 (by simpa [h] using hmem)
  exact (span_eq_of_atom hAtom hmem hv0).symm

private theorem semisimple_quotient_op (h29 : P_29 R) (hd : P_91.left R)
    (h100 : P_100.right R) : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := by
  obtain ⟨e, v, V, hV, hVS, hvV, hv0, hve, hmap⟩ := exists_simple_right_image hd h100
  let B := Rᵐᵒᵖ
  let J := Ring.jacobson B
  let Q := B ⧸ J
  let π := Ideal.Quotient.mk J
  have : IsSimpleRing Q := P_29.symmetric h29
  have hT : rightSocle R ≠ ⊥ := by
    intro he
    have hvT : v ∈ rightSocle R := hVS hvV
    exact hv0 (by simpa [he] using hvT)
  have heπ : π (op e) ≠ 0 := fun he =>
    hv0 (hve ▸ rightSocle_jacobson (hVS hvV)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp he)))
  let I : Ideal Q := Ideal.span {π (op e)}
  have hI0 : I ≠ ⊥ := by
    intro he
    have hm : π (op e) ∈ I := Ideal.mem_span_singleton_self _
    exact heπ (by simpa [he] using hm)
  let f : B →ₗ[B] V :=
    (LinearMap.mulRight B (op v)).codRestrict V fun a => V.smul_mem a hvV
  have hJ : J ≤ LinearMap.ker f := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact jacobson_mul_socle_eq_zero ha (hVS hvV)
  let F : Q →ₗ[B] V := J.liftQ f hJ
  let fI : (I.restrictScalars B) →ₗ[B] V := F.comp (I.restrictScalars B).subtype
  have hfi : Function.Injective fI := by
    apply (LinearMap.ker_eq_bot).mp
    rw [eq_bot_iff]
    intro x hx
    have hfx : fI x = 0 := LinearMap.mem_ker.mp hx
    have hxI : (x : Q) ∈ I := x.property
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hxI
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hxq : (x : Q) = π (c * op e) := by rw [map_mul, hq]
    have hvc : v * c.unop = 0 := by
      change F (x : Q) = 0 at hfx
      rw [hxq] at hfx
      have hh' : f (c * op e) = 0 := hfx
      have hz : (c * op e) * op v = 0 := congrArg Subtype.val hh'
      change ((c : Rᵐᵒᵖ) * op e) * op v = (0 : Rᵐᵒᵖ) at hz
      rw [← op_unop c, ← op_mul, ← op_mul, ← mul_assoc, hve] at hz
      exact (op_eq_zero_iff _).mp hz
    have hkill : ∀ t ∈ rightSocle R, t * (e * c.unop) = 0 := by
      intro t ht
      have hte : t * e ∈ Ideal.span {v} := hmap ▸ ⟨t, ht, rfl⟩
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hte
      rw [← mul_assoc, ← hb, mul_assoc, hvc, mul_zero]
    have hj : e * c.unop ∈ Ring.jacobson R :=
      mem_jacobson_of_rightSocle_annihilates h29 hT hkill
    have hjo : c * op e ∈ J := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
    rw [Submodule.mem_bot]
    exact Subtype.ext (hxq.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hjo))
  have hfs : Function.Surjective fI := by
    intro y
    have hvsp : Ideal.span {op v} = V := span_eq_of_atom hV hvV (by simpa using hv0)
    have hy : (y : B) ∈ Ideal.span {op v} := by rw [hvsp]; exact y.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    refine ⟨⟨π (a * op e), ?_⟩, ?_⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨π a, (map_mul π _ _).symm⟩
    · apply Subtype.ext
      change (a * op e) * op v = y
      rw [mul_assoc, ← op_mul, hve, ha]
  have : IsSimpleModule B V := isSimpleModule_iff_isAtom.mpr hV
  have hsimple : IsSimpleModule B (I.restrictScalars B) :=
    IsSimpleModule.congr (LinearEquiv.ofBijective fI ⟨hfi, hfs⟩)
  have hIQ : IsSimpleModule Q I := by
    have : IsScalarTower B Q I := Submodule.isScalarTower I
    exact (isSimpleModule_quotient_iff (R := B) (J := J) (M := I)).mpr hsimple
  have hSoc : Ring.socle Q = ⊤ := by
    have hh := Ideal.asIdeal_toTwoSided (Ring.socle Q)
    rcases IsSimpleOrder.eq_bot_or_eq_top (Ring.socle Q).toTwoSided with h | h
    · rw [h] at hh
      have hbot : Ring.socle Q = ⊥ := by simpa using hh.symm
      exact (hI0 (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hIQ))).elim
    · rw [h] at hh
      exact hh.symm
  exact (socle_eq_top_iff_isSemisimpleRing Q).mp hSoc

private theorem rightKasch_of_semisimple_quotient (h29 : P_29 R)
    (h100 : P_100.right R) (hss : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ)) :
    P_81.right R := by
  let B := Rᵐᵒᵖ
  let Q := B ⧸ Ring.jacobson B
  let : IsSimpleRing Q := P_29.symmetric h29
  let : IsSemisimpleRing Q := hss
  obtain ⟨V, hV, _⟩ := SocleAtom.exists_isAtom_le_of_le_socle (R := B) le_rfl h100
  let : IsSimpleModule B V := isSimpleModule_iff_isAtom.mpr hV
  intro M _ _ hM
  let : IsSimpleModule B M := hM
  have hvT : Module.IsTorsionBySet B V (Ring.jacobson B) :=
    fun v j => Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator B V j.property) v
  have hmT : Module.IsTorsionBySet B M (Ring.jacobson B) :=
    fun m j => Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator B M j.property) m
  let mV := hvT.module
  let mM := hmT.module
  let : IsSimpleModule Q V := isSimpleModule_quotient_iff.mpr ‹IsSimpleModule B V›
  let : IsSimpleModule Q M := isSimpleModule_quotient_iff.mpr hM
  have hi : IsIsotypic Q Q :=
    ((isSimpleRing_isArtinianRing_iff (R := Q)).mp ⟨inferInstance, inferInstance⟩).2.1
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule Q M
  have : IsSimpleModule Q I := IsSimpleModule.congr e.symm
  obtain ⟨g⟩ := hi.isIsotypicOfType (M := Q) (S := V) I
  exact ⟨V, inferInstance, ⟨(e.trans g).restrictScalars B⟩⟩

/-- Left duality and a nonzero right socle make a simple top right Kasch,
semiperfect, and give both an essential left socle and left quasi-continuity. -/
@[dart_ring_theorem]
theorem T_101682 : P_29 R ∧ P_91.left R ∧ P_100.right R →
    P_81.right R ∧ P_25 R ∧ P_101.left R ∧ P_109.left R := by
  rintro ⟨h29, hd, h100⟩
  have hk := rightKasch_of_semisimple_quotient h29 h100 (semisimple_quotient_op h29 hd h100)
  exact ⟨hk, DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right hd hk⟩

/-- The opposite-ring version. -/
theorem T_101682_mirror : P_29 R ∧ P_91.right R ∧ P_100.left R →
    P_81.left R ∧ P_25 R ∧ P_101.right R ∧ P_109.right R := by
  rintro ⟨h29, hd, h100⟩
  obtain ⟨hk, hp, hs, hq⟩ := T_101682 (R := Rᵐᵒᵖ) ⟨P_29.symmetric h29, hd,
    P_100.well_defined (RingEquiv.opOp R) h100⟩
  exact ⟨P_81.well_defined (RingEquiv.opOp R).symm hk, (P_25.symmetric_iff R).mpr hp, hs, hq⟩

end DartLean
