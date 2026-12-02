module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_78.Meta
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Socle.ReversibleSocleMirror
public import DartLean.Slop.RingTheorems.T_29
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.FiniteLength

/-! # Reversibility and finite cogeneration give essential socle on the other side

For a nonzero element, its annihilator quotient inherits finite cogeneration from the
corresponding principal ideal. Its finite-length socle contains a minimal nonzero
two-sided ideal. The faithful quotient acting on this ideal is prime and embeds in a
finite power of the original regular module, using reversibility to express the
annihilator conditions. Thus the faithful quotient is semisimple, giving a minimal
ideal on the opposite side in the original principal ideal.

The finite-cogeneration criterion is Anderson–Fuller, *Rings and Categories of
Modules*, Proposition 10.7. The published results on reversible rings of Marks and
on finitely cogenerated rings of Chen–Ding–Yousif cover related cases. The full
implication uses the annihilator-quotient argument given here.
-/

@[expose] public section

namespace DartLean
namespace ReversibleFiniteCogeneration

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem fc_of_embedding {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    (hfc : IsFinitelyCogenerated R N) : IsFinitelyCogenerated R M :=
  P78.fc_ofLinearEquiv (LinearEquiv.ofInjective f hf).symm (hfc.submodule f.range)

private theorem quotient_fc_of_embedding {J : Ideal R} [J.IsTwoSided]
    {M : Type u} [AddCommGroup M] [Module R M]
    (f : R ⧸ J →ₗ[R] M) (hf : Function.Injective f)
    (hfc : IsFinitelyCogenerated R M) : P_103.left (R ⧸ J) :=
  P78.fc_ofOrderIso (submoduleOrderIso (J := J) (M := R ⧸ J)).symm (fc_of_embedding f hf hfc)

private def principalAnn (hrev : P_35 R) (x : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | r * x = 0} (zero_mul x)
    (fun {a b} ha hb => show (a + b) * x = 0 by rw [add_mul, ha, hb, add_zero])
    (fun {a} ha => show -a * x = 0 by rw [neg_mul, ha, neg_zero])
    (fun a {b} hb => show (a * b) * x = 0 by rw [mul_assoc, hb, mul_zero])
    (fun {a} b ha => show (a * b) * x = 0 from
      hrev _ _ (by rw [← mul_assoc, hrev _ _ ha, zero_mul]))

private theorem mem_principalAnn (hrev : P_35 R) (x r : R) :
    r ∈ principalAnn hrev x ↔ r * x = 0 := by
  simp [principalAnn]

private theorem principalQuotient_fc (hrev : P_35 R) (hfc : P_103.left R) (x : R) :
    P_103.left (R ⧸ (principalAnn hrev x).asIdeal) := by
  let J := (principalAnn hrev x).asIdeal
  let f := LinearMap.mulRight R x
  have hker : J = f.ker := by
    ext r
    change r ∈ (principalAnn hrev x).asIdeal ↔ r ∈ f.ker
    rw [TwoSidedIdeal.mem_asIdeal, mem_principalAnn, LinearMap.mem_ker]
    rfl
  exact quotient_fc_of_embedding (J.liftQ f hker.le)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker)) hfc

private theorem minimalInSocle (hfc : P_103.left R) [Nontrivial R] :
    ∃ W : TwoSidedIdeal R, IsAtom W ∧ W.asIdeal.FG := by
  let S := Ring.socle R
  let S₂ := S.toTwoSided
  have hS : S ≠ ⊥ := by
    have := essSocle_of_finitelyCogenerated hfc
    have h := this (⊤ : Ideal R) top_ne_bot
    simpa [S] using h
  have hS₂ : S₂ ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro ht
    have hmem : x ∈ S₂ := Ideal.mem_toTwoSided.mpr hx
    exact hx0 ((TwoSidedIdeal.mem_bot R).mp (ht ▸ hmem))
  have hs : S₂.asIdeal ≤ S := fun x hx =>
    Ideal.mem_toTwoSided.mp (TwoSidedIdeal.mem_asIdeal.mp hx)
  let : IsSemisimpleModule R S := isSemisimpleModule_of_le_socle le_rfl
  let : Module.Finite R S := Module.Finite.iff_fg.mpr (fg_socle_of_P_103 hfc)
  let pull (W : TwoSidedIdeal R) := Submodule.comap S.subtype W.asIdeal
  let F : Set (Submodule R S) :=
    {T | ∃ W : TwoSidedIdeal R, W ≠ ⊥ ∧ W.asIdeal ≤ S ∧ T = pull W}
  obtain ⟨_, ⟨W, hW, hWS, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal F ⟨pull S₂, S₂, hS₂, hs, rfl⟩
  have hWfg : W.asIdeal.FG := by
    have hmap : (pull W).map S.subtype = W.asIdeal :=
      le_antisymm (Submodule.map_le_iff_le_comap.mpr le_rfl) fun y hy =>
        ⟨⟨y, hWS hy⟩, hy, rfl⟩
    rw [← hmap]
    exact (IsNoetherian.noetherian (pull W)).map S.subtype
  refine ⟨W, ⟨hW, fun V hVW => ?_⟩, hWfg⟩
  by_contra hV
  have hVS : V.asIdeal ≤ S := fun x hx =>
    hWS (TwoSidedIdeal.mem_asIdeal.mpr (hVW.le (TwoSidedIdeal.mem_asIdeal.mp hx)))
  apply hmin (pull V) ⟨V, hV, hVS, rfl⟩
  refine lt_of_le_of_ne (fun x hx =>
    TwoSidedIdeal.mem_asIdeal.mpr (hVW.le (TwoSidedIdeal.mem_asIdeal.mp hx))) ?_
  intro hEq
  apply hVW.ne
  apply le_antisymm hVW.le
  intro x hx
  have hxS := hWS (TwoSidedIdeal.mem_asIdeal.mpr hx)
  have hxp : (⟨x, hxS⟩ : S) ∈ pull W := TwoSidedIdeal.mem_asIdeal.mpr hx
  rw [← hEq] at hxp
  exact TwoSidedIdeal.mem_asIdeal.mp hxp

private def rightAnn (W : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {a | ∀ w ∈ W, w * a = 0}
    (fun _ _ => mul_zero _) (fun ha hb w hw => by rw [mul_add, ha w hw, hb w hw, add_zero])
    (fun ha w hw => by rw [mul_neg, ha w hw, neg_zero])
    (fun a {b} hb w hw => by rw [← mul_assoc, hb _ (W.mul_mem_right _ _ hw)])
    (fun {a} b ha w hw => by rw [← mul_assoc, ha w hw, zero_mul])

private theorem mem_rightAnn (W : TwoSidedIdeal R) (a : R) :
    a ∈ rightAnn W ↔ ∀ w ∈ W, w * a = 0 := by simp [rightAnn]

private theorem prime_of_minimal_rightAnn_comap {B : Type u} [Ring B] (π : R →+* B)
    (hπ : Function.Surjective π) {W : TwoSidedIdeal B} (hW : IsAtom W) :
    P_9 (R ⧸ (TwoSidedIdeal.comap π (rightAnn W)).asIdeal) := by
  rw [prime_quotient_iff]
  intro a b hab
  rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_comap, mem_rightAnn, mem_rightAnn]
  by_cases ha : ∀ w ∈ W, w * π a = 0
  · exact Or.inl ha
  right
  push Not at ha
  obtain ⟨w, hw, hwne⟩ := ha
  let V : TwoSidedIdeal B := TwoSidedIdeal.mk'
    {z | z ∈ W ∧ ∀ t : B, z * t * π b = 0}
    ⟨W.zero_mem, by simp⟩
    (fun ha hb => ⟨W.add_mem ha.1 hb.1, fun t => by rw [add_mul, add_mul, ha.2, hb.2, add_zero]⟩)
    (fun ha => ⟨W.neg_mem ha.1, fun t => by rw [neg_mul, neg_mul, ha.2, neg_zero]⟩)
    (fun {a b} hb => ⟨W.mul_mem_left _ _ hb.1, fun t => by
      rw [mul_assoc a, mul_assoc a, hb.2, mul_zero]⟩)
    (fun {a b} ha => ⟨W.mul_mem_right _ _ ha.1, fun t => by rw [mul_assoc a, ha.2]⟩)
  have hVmem (z : B) : z ∈ V ↔ z ∈ W ∧ ∀ t : B, z * t * π b = 0 := by simp [V]
  have hwV : w * π a ∈ V := (hVmem _).mpr ⟨W.mul_mem_right _ _ hw, fun t => by
    obtain ⟨r, rfl⟩ := hπ t
    have h := (mem_rightAnn _ _).mp ((TwoSidedIdeal.mem_comap π).mp (hab r)) w hw
    simpa only [map_mul, mul_assoc] using h⟩
  have hVne : V ≠ ⊥ := fun h =>
    hwne ((TwoSidedIdeal.mem_bot B).mp (h ▸ hwV))
  have hVW : V = W := (hW.le_iff_eq hVne).mp fun z hz => ((hVmem _).mp hz).1
  intro z hz
  have := ((hVmem z).mp (hVW ▸ hz)).2 1
  simpa only [mul_one] using this

section Quotient

variable (hrev : P_35 R) (x : R)

local notation "K" => TwoSidedIdeal.asIdeal (principalAnn hrev x)
local notation "B" => R ⧸ K
local notation "π" => Ideal.Quotient.mk K

private theorem quotient_zero (r : R) : π r = (0 : B) ↔ r * x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_principalAnn]

private theorem quotient_rightAnn_fc (hfc : P_103.left R) {W : TwoSidedIdeal B}
    (hfg : W.asIdeal.FG) :
    P_103.left (R ⧸ (TwoSidedIdeal.comap π (rightAnn W)).asIdeal) := by
  classical
  obtain ⟨n, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  choose t ht using fun i => Ideal.Quotient.mk_surjective (I := (principalAnn hrev x).asIdeal) (w i)
  let J := (TwoSidedIdeal.comap π (rightAnn W)).asIdeal
  let f : R →ₗ[R] (Fin n → R) := LinearMap.pi fun i => LinearMap.mulRight R (x * t i)
  have hker : J = f.ker := by
    ext r
    simp only [J, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, mem_rightAnn, f,
      LinearMap.ker_pi, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulRight_apply]
    have hgen : (∀ y ∈ W, y * π r = 0) ↔ ∀ i, w i * π r = 0 := by
      change W.asIdeal ≤ (LinearMap.mulRight B (π r)).ker ↔ _
      rw [← hw, Submodule.span_le, Set.range_subset_iff]
      exact Iff.rfl
    rw [hgen]
    apply forall_congr' fun i => ?_
    have hflip (a b : R) : a * b = 0 ↔ b * a = 0 := ⟨hrev a b, hrev b a⟩
    rw [← ht i, ← map_mul, quotient_zero, hflip (t i * r) x, ← mul_assoc, hflip (x * t i) r]
  exact quotient_fc_of_embedding (J.liftQ f hker.le)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker)) (P78.fc_pi hfc n)

include hrev in
private theorem exists_min_right (hx : x ≠ 0) (hfc : P_103.left R) :
    ∃ a : R, FPFBireg.IsMinR (x * a) := by
  classical
  have hπ : Function.Surjective (π : R →+* B) := Ideal.Quotient.mk_surjective
  let : Nontrivial B := ⟨π 1, 0, fun h => hx (by simpa using (quotient_zero hrev x 1).mp h)⟩
  obtain ⟨W, hW, hWfg⟩ := minimalInSocle (principalQuotient_fc hrev hfc x)
  let J := (TwoSidedIdeal.comap π (rightAnn W)).asIdeal
  let A := R ⧸ J
  let σ : R →+* A := Ideal.Quotient.mk J
  have hAfc : P_103.left A := quotient_rightAnn_fc hrev x hfc hWfg
  let : IsSemisimpleRing A := isSemisimpleRing_of_semiprime_of_socle
    (T_29 (prime_of_minimal_rightAnn_comap π hπ hW))
    (essSocle_of_finitelyCogenerated hAfc) (fg_socle_of_P_103 hAfc)
  let : IsSemisimpleRing Aᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  let σo : Rᵐᵒᵖ →+* Aᵐᵒᵖ := σ.op
  have hσo : Function.Surjective σo := fun a => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := J) a.unop
    exact ⟨op r, MulOpposite.unop_injective hr⟩
  let κ := RingHom.ker σo
  let : IsSemisimpleRing (Rᵐᵒᵖ ⧸ κ) :=
    (RingHom.quotientKerEquivOfSurjective hσo).symm.isSemisimpleRing
  let M := W.op.asIdeal
  let : Module Rᵐᵒᵖ M := Module.compHom M (RingHom.op π)
  have htors : Module.IsTorsionBySet Rᵐᵒᵖ M (κ : Set Rᵐᵒᵖ) := by
    intro w r
    have hr : r.val ∈ κ := r.property
    have hrJ : r.val.unop ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg MulOpposite.unop (RingHom.mem_ker.mp hr))
    have hrW := (mem_rightAnn _ _).mp ((TwoSidedIdeal.mem_comap π).mp
      (TwoSidedIdeal.mem_asIdeal.mp hrJ))
    apply Subtype.ext
    apply MulOpposite.unop_injective
    exact hrW _ (TwoSidedIdeal.mem_op_iff.mp (TwoSidedIdeal.mem_asIdeal.mp w.property))
  let : Module (Rᵐᵒᵖ ⧸ κ) M := htors.module
  let : IsSemisimpleModule Rᵐᵒᵖ M := htors.isSemisimpleModule_iff.mp inferInstance
  have hM : (⊤ : Submodule Rᵐᵒᵖ M) ≠ ⊥ := by
    intro he
    apply hW.1
    refine le_bot_iff.mp fun w hw => (TwoSidedIdeal.mem_bot B).mpr ?_
    let y : M := ⟨op w, TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.mem_op_iff.mpr hw)⟩
    have hy : y ∈ (⊤ : Submodule Rᵐᵒᵖ M) := trivial
    rw [he, Submodule.mem_bot] at hy
    exact congrArg (fun z : M => z.val.unop) hy
  obtain ⟨T, _, hT⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le (⊤ : Submodule Rᵐᵒᵖ M)).resolve_left hM
  have hat := isSimpleModule_iff_isAtom.mp hT
  obtain ⟨w, hw, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
  obtain ⟨a, ha⟩ := hπ w.val.unop
  have ha0 : π a ≠ 0 := by
    intro h
    exact hwne (Subtype.ext (MulOpposite.unop_injective (ha.symm.trans h)))
  refine ⟨a, ⟨fun h => ha0 ((quotient_zero hrev x a).mpr (hrev _ _ h)), fun r hr => ?_⟩⟩
  let y : M := (op r) • w
  have hy : y ∈ T := T.smul_mem (op r) hw
  have hy0 : y ≠ 0 := by
    intro h
    have hπar : π (a * r) = 0 := by
      rw [map_mul, ha]
      exact congrArg (fun z : M => z.val.unop) h
    exact hr (by rw [mul_assoc]; exact hrev _ _ ((quotient_zero hrev x _).mp hπar))
  have hspan : Submodule.span Rᵐᵒᵖ {y} = T := (hat.le_iff_eq
    (fun h => hy0 (Submodule.span_singleton_eq_bot.mp h))).mp (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hy))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hw)
  have heq : π a * π r * π s.unop = π a := by
    have h := congrArg (fun z : M => z.val.unop) hs
    change w.val.unop * π r * π s.unop = w.val.unop at h
    simpa only [ha] using h
  have hsub : π (a * r * s.unop - a) = 0 := by rw [map_sub, map_mul, map_mul, heq, sub_self]
  have hmul := hrev _ _ ((quotient_zero hrev x _).mp hsub)
  rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc] at hmul
  exact ⟨s.unop, hmul⟩

end Quotient

/-- Left finite cogeneration in a reversible ring forces the right socle to be essential. -/
private theorem P_101_right_of_P_35_of_P_103_left (hrev : P_35 R) (hfc : P_103.left R) :
    P_101.right R :=
  RevSocle.P_101_right_iff.mpr fun x hx => exists_min_right hrev x hx hfc

end ReversibleFiniteCogeneration

variable {R : Type u} [Ring R]

/-- A reversible right finitely cogenerated ring has essential left socle. -/
@[dart_ring_theorem]
theorem T_101798 : P_35 R ∧ P_103.right R → P_101.left R :=
  fun ⟨hrev, hfc⟩ => (RingProperty.left_iff_right_op R).mpr
    (ReversibleFiniteCogeneration.P_101_right_of_P_35_of_P_103_left
      (R := Rᵐᵒᵖ) (P_35.symmetric hrev) hfc)

/-- A reversible left finitely cogenerated ring has essential right socle. -/
theorem T_101798_mirror : P_35 R ∧ P_103.left R → P_101.right R :=
  fun ⟨hrev, hfc⟩ => ReversibleFiniteCogeneration.P_101_right_of_P_35_of_P_103_left hrev hfc

end DartLean
