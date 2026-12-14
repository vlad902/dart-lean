module

public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.Modules.SemisimpleSectionRanks
public import DartLean.Slop.Modules.SemisimpleSections
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.Socle.DuoSocleMirror
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Duality and opposite ranks for ideal sections -/

/-! ## Duality on ideal sections of a self-injective ring

A linear map from a left ideal section into the regular module is right multiplication
by an element of the right annihilator of its denominator. Two multipliers give the same
map exactly when their difference annihilates the numerator.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The subquotient of a left ideal by a smaller left ideal. -/
abbrev IdealSection (A B : Ideal R) :=
  A ⧸ Submodule.comap A.subtype B

/-- The right ideal section associated to dualizing a left ideal section. -/
abbrev AnnihilatorSection (A B : Ideal R) :=
  rAnn B ⧸ Submodule.comap (rAnn B).subtype (rAnn A)

/-- A multiplier annihilating the denominator defines a map out of the ideal section. -/
def annihilatorSectionMap (A B : Ideal R) :
    rAnn B →ₗ[Rᵐᵒᵖ] (IdealSection A B →ₗ[R] R) where
  toFun c := (Submodule.comap A.subtype B).liftQ
    ((LinearMap.mulRight R c.val).comp A.subtype) (fun x hx =>
      LinearMap.mem_ker.mpr (c.property x.val hx))
  map_add' c d := by
    ext x
    change x.val * (c.val + d.val) = x.val * c.val + x.val * d.val
    exact mul_add _ _ _
  map_smul' c d := by
    ext x
    change x.val * (d.val * c.unop) = x.val * d.val * c.unop
    exact (mul_assoc _ _ _).symm

@[simp]
private theorem annihilatorSectionMap_mk (A B : Ideal R) (c : rAnn B) (a : A) :
    annihilatorSectionMap A B c (Submodule.Quotient.mk a) = a.val * c.val := rfl

/-- The kernel of the multiplier map consists of those annihilating the numerator. -/
theorem annihilatorSectionMap_ker (A B : Ideal R) :
    LinearMap.ker (annihilatorSectionMap A B) = Submodule.comap (rAnn B).subtype (rAnn A) := by
  ext c
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    have hh := DFunLike.congr_fun h (Submodule.Quotient.mk (⟨x, hx⟩ : A))
    change x * c.val = 0
    simpa only [annihilatorSectionMap_mk, Subtype.coe_mk, LinearMap.zero_apply] using hh
  · intro h
    ext x
    exact h x.val x.property

/-- Injectivity of the ambient regular module makes the multiplier map onto. -/
theorem annihilatorSectionMap_surjective (h : Module.Injective R R)
    {A B : Ideal R} (hBA : B ≤ A) : Function.Surjective (annihilatorSectionMap A B) := by
  intro f
  let Q : Submodule R A := Submodule.comap A.subtype B
  obtain ⟨g, hg⟩ := h.out A.subtype A.subtype_injective (f.comp Q.mkQ)
  have he (x : R) : g x = x * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul x (1 : R)
  have hB : g 1 ∈ rAnn B := by
    intro b hb
    have hh := hg (⟨b, hBA hb⟩ : A)
    change g b = f (Submodule.Quotient.mk (⟨b, hBA hb⟩ : A)) at hh
    rwa [he, (Submodule.Quotient.mk_eq_zero Q).mpr hb, map_zero] at hh
  refine ⟨⟨g 1, hB⟩, ?_⟩
  ext x
  change x.val * g 1 = f (Submodule.Quotient.mk x)
  exact (he _).symm.trans (hg x)

/-- A dual over the left self-injective regular module is the corresponding right
annihilator section, with the right scalar action on the values of the dual maps. -/
noncomputable def idealSection_dualEquiv (hi : Module.Injective R R)
    {A B : Ideal R} (hBA : B ≤ A) :
    AnnihilatorSection A B ≃ₗ[Rᵐᵒᵖ] (IdealSection A B →ₗ[R] R) :=
  (Submodule.quotEquivOfEq _ _ (annihilatorSectionMap_ker A B).symm).trans
    ((annihilatorSectionMap A B).quotKerEquivOfSurjective (annihilatorSectionMap_surjective hi hBA))

section BimoduleLine

variable {K L : Type u} [DivisionRing K] [DivisionRing L]
variable {S : Type u} [AddCommGroup S] [Module K S] [Module L S] [SMulCommClass K L S]

private theorem smul_line (e : K ≃ₗ[K] S) (l : L) (a : K) :
    l • e a = e (a * e.symm (l • e 1)) := by
  calc l • e a = l • (a • e 1) := by rw [← e.map_smul, smul_eq_mul, mul_one]
    _ = a • l • e 1 := (smul_comm a l (e 1)).symm
    _ = e (a * e.symm (l • e 1)) := by rw [← smul_eq_mul, e.map_smul, e.apply_symm_apply]

/-- On a line for both commuting scalar actions, the second action is right multiplication
in the first scalar coordinate, up to a ring equivalence. -/
noncomputable def bimoduleLineScalarEquiv (e : K ≃ₗ[K] S) (f : L ≃ₗ[L] S) : L ≃+* Kᵐᵒᵖ := by
  let ρ : L →+* Kᵐᵒᵖ :=
    { toFun := fun l => op (e.symm (l • e 1))
      map_zero' := by rw [zero_smul, map_zero, op_zero]
      map_one' := by rw [one_smul, e.symm_apply_apply, op_one]
      map_add' := fun a b => by rw [add_smul, map_add, op_add]
      map_mul' := fun a b => by
        apply unop_injective
        change e.symm ((a * b) • e 1) = e.symm (b • e 1) * e.symm (a • e 1)
        calc
          e.symm ((a * b) • e 1) = e.symm (a • e (e.symm (b • e 1))) := by
            rw [mul_smul, e.apply_symm_apply]
          _ = _ := by rw [smul_line e, e.symm_apply_apply] }
  have h1 : f.symm (e 1) ≠ 0 := by
    intro h
    have he0 : e 1 = 0 := f.symm.injective (h.trans (map_zero f.symm).symm)
    exact one_ne_zero (e.injective (he0.trans (map_zero e).symm))
  refine RingEquiv.ofBijective ρ ⟨?_, ?_⟩
  · intro a b hab
    have hh := e.symm.injective (op_injective hab)
    have h := congrArg f.symm hh
    simp only [map_smul, smul_eq_mul] at h
    exact mul_right_cancel₀ h1 h
  · intro k
    refine ⟨f.symm (e k.unop) * (f.symm (e 1))⁻¹, ?_⟩
    apply unop_injective
    change e.symm ((f.symm (e k.unop) * (f.symm (e 1))⁻¹) • e 1) = k.unop
    apply e.injective
    simp only [e.apply_symm_apply]
    apply f.symm.injective
    simp only [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h1, mul_one]

@[simp]
theorem bimoduleLineScalarEquiv_apply (e : K ≃ₗ[K] S) (f : L ≃ₗ[L] S) (l : L) :
    bimoduleLineScalarEquiv e f l = op (e.symm (l • e 1)) := rfl

variable {M : Type u} [AddCommGroup M] [Module K M]

/-- The full dual into a bimodule line has the rank of the ordinary skew-field dual. -/
theorem rank_bimoduleLineDual_eq (e : K ≃ₗ[K] S) (f : L ≃ₗ[L] S) :
    Module.rank L (M →ₗ[K] S) = Module.rank Kᵐᵒᵖ (M →ₗ[K] K) := by
  let g : (M →ₗ[K] S) ≃+ (M →ₗ[K] K) :=
    { toFun := fun a => e.symm.toLinearMap.comp a
      invFun := fun b => e.toLinearMap.comp b
      left_inv := fun a => LinearMap.ext fun x => e.apply_symm_apply (a x)
      right_inv := fun b => LinearMap.ext fun x => e.symm_apply_apply (b x)
      map_add' := fun a b => LinearMap.ext fun x => e.symm.map_add (a x) (b x) }
  refine rank_eq_of_equiv_equiv (bimoduleLineScalarEquiv e f) g
    (bimoduleLineScalarEquiv e f).bijective fun a b => LinearMap.ext fun x => ?_
  change e.symm (a • b x) = e.symm (b x) * ((bimoduleLineScalarEquiv e f a).unop)
  rw [bimoduleLineScalarEquiv_apply, unop_op]
  calc
    e.symm (a • b x) = e.symm (a • e (e.symm (b x))) := by rw [e.apply_symm_apply]
    _ = _ := by rw [smul_line e, e.symm_apply_apply]

/-- Erdős–Kaplansky for the full dual into a bimodule line. -/
theorem rank_lt_rank_bimoduleLineDual (e : K ≃ₗ[K] S) (f : L ≃ₗ[L] S)
    (h : Cardinal.aleph0 ≤ Module.rank K M) :
    Module.rank K M < Module.rank L (M →ₗ[K] S) := by
  rw [rank_bimoduleLineDual_eq (M := M) e f]
  exact rank_lt_rank_dual' h

end BimoduleLine

end DartLean.T102199

/-! ## The ranks of semisimple sections and their duals in a local duo ring -/

namespace DartLean.T102199

open MulOpposite _root_.Cardinal

universe u

variable {R : Type u} [Ring R] [IsLocalRing R]

local notation "k" => R ⧸ Ring.jacobson R
local notation "l" => Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ

private abbrev rightSocleModule (hl : P_84.left R) : Module Rᵐᵒᵖ (Ring.socle R) := by
  let _ : SMul Rᵐᵒᵖ (Ring.socle R) := ⟨fun r x => by
    have := hl (Ring.socle R)
    exact ⟨x.val * r.unop, Ideal.mul_mem_right r.unop (Ring.socle R) x.property⟩⟩
  exact Function.Injective.module Rᵐᵒᵖ (Ring.socle R).subtype.toAddMonoidHom Subtype.val_injective
    (fun _ _ => rfl)

private def rightSocleEquiv (hl : P_84.left R) (hr : P_84.right R) :
    letI := rightSocleModule hl
    Ring.socle R ≃ₗ[Rᵐᵒᵖ] Ring.socle Rᵐᵒᵖ := by
  let _ := rightSocleModule hl
  exact
    { toFun := fun x => ⟨op x.val, (DuoSocle.op_mem_socle_iff hl hr _).mpr x.property⟩
      invFun := fun x => ⟨x.val.unop, (DuoSocle.op_mem_socle_iff hl hr _).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def lineEquiv {A V : Type u} [Ring A] [IsLocalRing A]
    [AddCommGroup V] [Module A V] [Module (A ⧸ Ring.jacobson A) V]
    [IsScalarTower A (A ⧸ Ring.jacobson A) V] (h : IsSimpleModule A V) :
    (A ⧸ Ring.jacobson A) ≃ₗ[A ⧸ Ring.jacobson A] V := by
  let _ := h.nontrivial
  let x := (exists_ne (0 : V)).choose
  have hx : x ≠ 0 := (exists_ne (0 : V)).choose_spec
  let f := LinearMap.toSpanSingleton (A ⧸ Ring.jacobson A) V x
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hs : (a - b) • x = 0 := by
      rw [sub_smul, show a • x = b • x from hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hx)
  · intro v
    obtain ⟨a, ha⟩ := h.toSpanSingleton_surjective A hx v
    exact ⟨Ideal.Quotient.mk _ a, (TauCeti.quotient_mk_smul_of_isScalarTower a x).trans ha⟩

private theorem rank_le_rank_skewDual {K Q : Type u} [DivisionRing K] [AddCommGroup Q]
    [Module K Q] : Module.rank K Q ≤ Module.rank Kᵐᵒᵖ (Q →ₗ[K] K) := by
  classical
  let b := Module.Free.chooseBasis K Q
  let e := (b.constr Kᵐᵒᵖ (M' := K)).symm.trans
    (LinearEquiv.piCongrRight fun _ ↦ MulOpposite.opLinearEquiv Kᵐᵒᵖ)
  rw [e.rank_eq, Module.Free.rank_eq_card_chooseBasisIndex K Q]
  exact (Pi.linearIndependent_single_one _ Kᵐᵒᵖ).cardinal_le_rank

local notation "Soc" => Ring.socle R

theorem duo_dual_rank (hl : P_84.left R) (hr : P_84.right R)
    (hs : IsSimpleModule R (Ring.socle R))
    (Q : Type u) [AddCommGroup Q] [Module R Q] [Module k Q] [IsScalarTower R k Q] :
    ∃ hJ : Module.IsTorsionBySet Rᵐᵒᵖ (Q →ₗ[R] R) (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ),
      letI := hJ.module
      Module.rank k Q ≤ Module.rank l (Q →ₗ[R] R) ∧
        (ℵ₀ ≤ Module.rank k Q → Module.rank k Q < Module.rank l (Q →ₗ[R] R)) := by
  let _ := rightSocleModule hl
  have hs' : IsSimpleModule Rᵐᵒᵖ Soc := (rightSocleEquiv hl hr).isSimpleModule_iff.mpr
    (DuoSocle.isSimpleModule_socle_of_orderIso (DuoSocle.opIdealOrderIso hl hr) hs)
  have hL : Module.IsTorsionBySet R Soc (Ring.jacobson R : Set R) := by
    intro x a
    exact Subtype.ext (jacobson_mul_socle_eq_zero a.property x.property)
  have hR : Module.IsTorsionBySet Rᵐᵒᵖ Soc (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
    intro x a
    apply (rightSocleEquiv hl hr).injective
    rw [map_smul, map_zero]
    exact Subtype.ext (jacobson_mul_socle_eq_zero a.property ((rightSocleEquiv hl hr) x).property)
  let _ := hL.module
  let _ := hR.module
  let _ : IsScalarTower R k Soc := hL.isScalarTower
  let _ : IsScalarTower Rᵐᵒᵖ l Soc := hR.isScalarTower
  let _ : SMulCommClass k l Soc := ⟨by
    intro a b x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (b := b)
    rw [TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R),
      TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson Rᵐᵒᵖ),
      TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson Rᵐᵒᵖ),
      TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R)]
    exact Subtype.ext (mul_assoc _ _ _).symm⟩
  have hmem (f : Q →ₗ[R] R) (x : Q) : f x ∈ Soc := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson]
    refine mem_rightAnnihilatorIdeal.mpr fun r hrj => ?_
    change r • f x = 0
    rw [← map_smul, ← TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R),
      (Ideal.Quotient.eq_zero_iff_mem).mpr hrj, zero_smul, map_zero]
  have hJ : Module.IsTorsionBySet Rᵐᵒᵖ (Q →ₗ[R] R) (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
    intro f a
    ext x
    exact congrArg Subtype.val (hR (x := ⟨f x, hmem f x⟩) (a := a))
  refine ⟨hJ, ?_⟩
  let _ := hJ.module
  let _ : IsScalarTower Rᵐᵒᵖ l (Q →ₗ[R] R) := hJ.isScalarTower
  let e : (Q →ₗ[R] R) ≃ₗ[l] (Q →ₗ[k] Soc) :=
    { toFun := fun f =>
        { toFun := fun x => ⟨f x, hmem f x⟩
          map_add' := fun x y => Subtype.ext (f.map_add x y)
          map_smul' := by
            intro a x
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
            change (⟨f (Ideal.Quotient.mk _ r • x), _⟩ : Soc) =
              Ideal.Quotient.mk _ r • (⟨f x, _⟩ : Soc)
            rw [TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R),
              TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R)]
            exact Subtype.ext (f.map_smul r x) }
      invFun := fun f =>
        { toFun := fun x => (f x).val
          map_add' := fun x y => congrArg Subtype.val (f.map_add x y)
          map_smul' := fun r x => by
            change (f (r • x)).val = r • (f x).val
            rw [← TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson R), map_smul]
            exact congrArg Subtype.val (TauCeti.quotient_mk_smul_of_isScalarTower r (f x)) }
      left_inv := fun f => LinearMap.ext fun _ => rfl
      right_inv := fun f => LinearMap.ext fun _ => rfl
      map_add' := fun f g => LinearMap.ext fun _ => rfl
      map_smul' := by
        intro a f
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
        rw [RingHom.id_apply, TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson Rᵐᵒᵖ)]
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (r • f) x = ((Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) r) •
          (⟨f x, hmem f x⟩ : Soc)).val
        rw [TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson Rᵐᵒᵖ)]
        rfl }
  rw [e.rank_eq]
  let eL := lineEquiv hs
  let eR := lineEquiv hs'
  refine ⟨?_, rank_lt_rank_bimoduleLineDual eL eR⟩
  rw [rank_bimoduleLineDual_eq (M := Q) eL eR]
  exact rank_le_rank_skewDual

end DartLean.T102199

/-! ## Opposite ranks for a semisimple ideal section of a duo ring -/

namespace DartLean.T102199

open MulOpposite _root_.Cardinal

universe u

variable {R : Type u} [Ring R]

/-- The submodule lattice of an ideal section is the interval between its two ideals. -/
def idealSectionOrderIso {A B : Ideal R} (hBA : B ≤ A) :
    Submodule R (IdealSection A B) ≃o Set.Icc B A :=
  (Submodule.comapMkQRelIso _).trans
    { toFun := fun C => ⟨(Submodule.mapIic A C.val).val,
        ⟨fun b hb => ⟨⟨b, hBA hb⟩, C.property hb, rfl⟩, (Submodule.mapIic A C.val).property⟩⟩
      invFun := fun C => ⟨Submodule.comap A.subtype C.val, fun _ hx => C.property.1 hx⟩
      left_inv := fun C => Subtype.ext ((Submodule.mapIic A).left_inv C.val)
      right_inv := fun C => Subtype.ext (congrArg (fun D : Set.Iic A => D.val)
        ((Submodule.mapIic A).right_inv ⟨C.val, C.property.2⟩))
      map_rel_iff' := (Submodule.mapIic A).map_rel_iff }

private def intervalOrderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) (a b : α) :
    Set.Icc a b ≃o Set.Icc (e a) (e b) where
  toFun x := ⟨e x.val, e.monotone x.property.1, e.monotone x.property.2⟩
  invFun x := ⟨e.symm x.val, e.le_symm_apply.mpr x.property.1, e.symm_apply_le.mpr x.property.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_rel_iff' := e.map_rel_iff

private theorem rank_le_of_submoduleOrderIso {K L X Y : Type u} [DivisionRing K] [DivisionRing L]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module L Y]
    (e : Submodule K X ≃o Submodule L Y) :
    Module.rank K X ≤ Module.rank L Y := by
  let b := Module.Free.chooseBasis K X
  let V i := e (Submodule.span K {b i})
  have hV : iSupIndep V := b.linearIndependent.iSupIndep_span_singleton.map_orderIso e
  have hn i : V i ≠ ⊥ := by
    intro h
    apply b.ne_zero i
    have hz : Submodule.span K {b i} = ⊥ :=
      e.injective (h.trans e.map_bot.symm)
    exact (Submodule.mem_bot (R := K)).mp (hz ▸ Submodule.mem_span_singleton_self (b i))
  choose v hv hne using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hn i)
  rw [Module.Free.rank_eq_card_chooseBasisIndex K X]
  exact (iSupIndep.linearIndependent V hV hv hne).cardinal_le_rank

/-- An ideal lattice isomorphism preserves the ranks of semisimple ideal sections. -/
theorem idealSection_rank_eq_of_orderIso {S : Type u} [Ring S] [IsLocalRing R] [IsLocalRing S]
    (eI : Ideal R ≃o Ideal S) {A B : Ideal R} (hBA : B ≤ A)
    (hJ : Module.IsTorsionBySet R (IdealSection A B) (Ring.jacobson R : Set R)) :
    ∃ hJ' : Module.IsTorsionBySet S (IdealSection (eI A) (eI B)) (Ring.jacobson S : Set S),
      letI := hJ.module
      letI := hJ'.module
      Module.rank (R ⧸ Ring.jacobson R) (IdealSection A B) =
        Module.rank (S ⧸ Ring.jacobson S) (IdealSection (eI A) (eI B)) := by
  let e := (idealSectionOrderIso hBA).trans ((intervalOrderIso eI B A).trans
    (idealSectionOrderIso (eI.monotone hBA)).symm)
  let _ := hJ.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (IdealSection A B) := hJ.isScalarTower
  let _ : IsSemisimpleModule R (IdealSection A B) :=
    (isSemisimpleModule_quotient_iff (J := Ring.jacobson R)).mp inferInstance
  let _ : ComplementedLattice (Submodule S (IdealSection (eI A) (eI B))) := e.complementedLattice
  let _ : IsSemisimpleModule S (IdealSection (eI A) (eI B)) := ⟨⟩
  have hJ' : Module.IsTorsionBySet S (IdealSection (eI A) (eI B))
      (Ring.jacobson S : Set S) := fun x r =>
    Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator S _ r.property) x
  refine ⟨hJ', ?_⟩
  let _ := hJ'.module
  let _ : IsScalarTower S (S ⧸ Ring.jacobson S) (IdealSection (eI A) (eI B)) :=
    hJ'.isScalarTower
  let e := (submoduleOrderIso (R := R) (J := Ring.jacobson R) (M := IdealSection A B)).trans
    (e.trans (submoduleOrderIso (R := S) (J := Ring.jacobson S)
      (M := IdealSection (eI A) (eI B))).symm)
  exact (rank_le_of_submoduleOrderIso e).antisymm (rank_le_of_submoduleOrderIso e.symm)

/-- Every section of an ideal subquotient is an ideal subquotient between the
same bounds. -/
theorem exists_idealSection_equiv {Q : Type u} [AddCommGroup Q] [Module R Q]
    {A B : Ideal R} (hBA : B ≤ A) (hQ : IsModuleSection R Q (IdealSection A B)) :
    ∃ U V : Ideal R, B ≤ V ∧ V ≤ U ∧ U ≤ A ∧ Nonempty (IdealSection U V ≃ₗ[R] Q) := by
  obtain ⟨C, D, ⟨e⟩⟩ := hQ
  let q := (Submodule.comap A.subtype B).mkQ
  let P := Submodule.comap q C
  let U := P.map A.subtype
  have hUA : U ≤ A := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let i := Submodule.inclusion hUA
  let g : U →ₗ[R] C := (q.comp i).codRestrict C (by
    rintro ⟨x, ⟨y, hy, rfl⟩⟩
    exact hy)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a, ha⟩ := (Submodule.comap A.subtype B).mkQ_surjective x.val
    exact ⟨⟨a.val, ⟨a, show q a ∈ C from ha.symm ▸ x.property, rfl⟩⟩, Subtype.ext ha⟩
  let f := e.symm.toLinearMap.comp (D.mkQ.comp g)
  have hf : Function.Surjective f :=
    e.symm.surjective.comp (D.mkQ_surjective.comp hg)
  let V := f.ker.map U.subtype
  have hV : V ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hB : B ≤ V := by
    intro b hb
    have hz : q ⟨b, hBA hb⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    have hbU : b ∈ U := ⟨⟨b, hBA hb⟩, by change q _ ∈ C; rw [hz]; exact C.zero_mem, rfl⟩
    refine ⟨⟨b, hbU⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    have he : g ⟨b, hbU⟩ = 0 := Subtype.ext hz
    change e.symm (D.mkQ (g ⟨b, hbU⟩)) = 0
    rw [he, map_zero, map_zero]
  have hker : Submodule.comap U.subtype V = f.ker :=
    Submodule.comap_map_eq_of_injective U.subtype_injective _
  exact ⟨U, V, hB, hV, hUA, ⟨(Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective hf)⟩⟩

/-- Inclusion of the outer ideals induces a section of the larger subquotient. -/
theorem idealSection_isModuleSection {A B U V : Ideal R}
    (hBV : B ≤ V) (hUA : U ≤ A) :
    IsModuleSection R (IdealSection U V) (IdealSection A B) := by
  let i := Submodule.inclusion hUA
  let P := Submodule.comap U.subtype B
  let Q := Submodule.comap A.subtype B
  let j := P.mapQ Q i (fun _ hx => hx)
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨u, rfl⟩ := P.mkQ_surjective x
    change Q.mkQ (i u) = 0 at hx
    exact (Submodule.Quotient.mk_eq_zero P).mpr ((Submodule.Quotient.mk_eq_zero Q).mp hx)
  exact isModuleSection_of_injective_surjective j hj
    (Submodule.factor (fun _ hx => hBV hx)) (Submodule.factor_surjective _)

/-- Residue-field rank witnesses transfer along a lattice isomorphism of ideal sections. -/
theorem SectionRank.of_idealOrderIso {S : Type u} [Ring S] [IsLocalRing R] [IsLocalRing S]
    (eI : Ideal R ≃o Ideal S) {A B : Ideal R} (hBA : B ≤ A) {κ : Cardinal.{u}}
    (hκ : SectionRank R (IdealSection A B) κ) :
    SectionRank S (IdealSection (eI A) (eI B)) κ := by
  obtain ⟨C, D, hD, rfl⟩ := hκ
  let _ := hD.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
  obtain ⟨U, V, hBV, hVU, hUA, ⟨e⟩⟩ :=
    exists_idealSection_equiv hBA ⟨C, D, ⟨LinearEquiv.refl _ _⟩⟩
  have hUV : Module.IsTorsionBySet R (IdealSection U V) (Ring.jacobson R : Set R) := by
    intro x r
    apply e.injective
    rw [map_smul, map_zero]
    exact hD (x := e x) (a := r)
  let _ := hUV.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (IdealSection U V) := hUV.isScalarTower
  obtain ⟨h', hrank⟩ := idealSection_rank_eq_of_orderIso eI hVU hUV
  let _ := h'.module
  let _ : IsScalarTower S (S ⧸ Ring.jacobson S)
      (IdealSection (eI U) (eI V)) :=
    h'.isScalarTower
  rw [← (LinearEquiv.quotientOfRestrictScalars (J := Ring.jacobson R) e).rank_eq,
    hrank]
  exact sectionRank_of_isModuleSection
    (idealSection_isModuleSection ((eI).monotone hBV)
      ((eI).monotone hUA))

/-- Residue-field rank witnesses transfer between opposite ideal sections. -/
theorem SectionRank.opposite (hl : P_84.left R) (hr : P_84.right R) [IsLocalRing R]
    {A B : Ideal R} (hBA : B ≤ A) {κ : Cardinal.{u}}
    (hκ : SectionRank R (IdealSection A B) κ) :
    SectionRank Rᵐᵒᵖ (IdealSection (DuoSocle.opIdealOrderIso hl hr A)
      (DuoSocle.opIdealOrderIso hl hr B)) κ :=
  hκ.of_idealOrderIso (DuoSocle.opIdealOrderIso hl hr) hBA

theorem SectionRank.unopposite (hl : P_84.left R) (hr : P_84.right R) [IsLocalRing R]
    {A B : Ideal R} (hBA : B ≤ A) {κ : Cardinal.{u}}
    (hκ : SectionRank Rᵐᵒᵖ (IdealSection (DuoSocle.opIdealOrderIso hl hr A)
      (DuoSocle.opIdealOrderIso hl hr B)) κ) :
    SectionRank R (IdealSection A B) κ := by
  let eI := DuoSocle.opIdealOrderIso hl hr
  have he := hκ.of_idealOrderIso eI.symm (eI.monotone hBA)
  exact (congrArg₂ (fun U V => SectionRank R (IdealSection U V) κ)
    (eI.symm_apply_apply A) (eI.symm_apply_apply B)) ▸ he

/-- Dualizing a section yields a section of the dual if the target is injective. -/
theorem IsModuleSection.dual {M Q : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] (hi : Module.Injective R R)
    (hQ : IsModuleSection R Q M) : IsModuleSection Rᵐᵒᵖ (Q →ₗ[R] R) (M →ₗ[R] R) := by
  obtain ⟨C, D, ⟨e⟩⟩ := hQ
  let f := LinearMap.lcomp Rᵐᵒᵖ R C.subtype
  let q := e.symm.toLinearMap.comp D.mkQ
  have hq : Function.Surjective q := e.symm.surjective.comp D.mkQ_surjective
  let g := LinearMap.lcomp Rᵐᵒᵖ R q
  have hg : Function.Injective g := LinearMap.lcomp_injective_of_surjective q hq
  let P := Submodule.comap f g.range
  let p : P →ₗ[Rᵐᵒᵖ] g.range := (f.comp P.subtype).codRestrict g.range fun x => x.property
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := hi.out C.subtype C.subtype_injective x.val
    have he : f y = x.val := LinearMap.ext hy
    exact ⟨⟨y, by change f y ∈ g.range; rw [he]; exact x.property⟩, Subtype.ext he⟩
  let j := LinearEquiv.ofInjective g hg
  let t : P →ₗ[Rᵐᵒᵖ] (Q →ₗ[R] R) := j.symm.toLinearMap.comp p
  have ht : Function.Surjective t := j.symm.surjective.comp hp
  exact isModuleSection_of_injective_surjective (R := Rᵐᵒᵖ)
    (L := P) (M := M →ₗ[R] R) (N := Q →ₗ[R] R) P.subtype P.subtype_injective t ht

/-- An infinite section rank grows strictly on passing to the opposite dual. -/
theorem SectionRank.dual_growth [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) {κ : Cardinal.{u}}
    (hκ : SectionRank R M κ) (hinf : ℵ₀ ≤ κ) :
    ∃ ν, κ < ν ∧ SectionRank Rᵐᵒᵖ (M →ₗ[R] R) ν := by
  obtain ⟨C, D, hD, rfl⟩ := hκ
  let _ := hD.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
  obtain ⟨hJ, _, hlt⟩ := duo_dual_rank hl hr hs (C ⧸ D)
  let _ := hJ.module
  let _ : IsScalarTower Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) ((C ⧸ D) →ₗ[R] R) :=
    hJ.isScalarTower
  exact ⟨_, hlt hinf, sectionRank_of_isModuleSection
    (IsModuleSection.dual hi ⟨C, D, ⟨LinearEquiv.refl _ _⟩⟩)⟩

/-- The right annihilator of an ideal in a left duo ring, viewed as a left ideal. -/
abbrev duoRightAnnihilator (hl : P_84.left R) (I : Ideal R) : Ideal R :=
  @rightAnnihilatorIdeal R _ I (hl I)

def rightAnnihilatorOpEquiv (hl : P_84.left R) (hr : P_84.right R) (I : Ideal R) :
    rAnn I ≃ₗ[Rᵐᵒᵖ] DuoSocle.opIdealOrderIso hl hr (duoRightAnnihilator hl I) where
  toFun x := ⟨op x.val, x.property⟩
  invFun x := ⟨unop x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On either side of a duo ring, an ideal section may be used to represent the dual
of an ideal section on the other side. -/
noncomputable def idealSection_dualOppositeEquiv
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    {A B : Ideal R} (hBA : B ≤ A) :
    let opI := DuoSocle.opIdealOrderIso hl hr
    IdealSection (opI (duoRightAnnihilator hl B)) (opI (duoRightAnnihilator hl A)) ≃ₗ[Rᵐᵒᵖ]
      (IdealSection A B →ₗ[R] R) := by
  intro opI
  let e := rightAnnihilatorOpEquiv hl hr B
  exact (Submodule.Quotient.equiv _ _ e (by
    ext x
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    )).symm.trans (idealSection_dualEquiv hi hBA)

theorem SectionRank.annihilator_growth [IsLocalRing R] (hl : P_84.left R) (hr : P_84.right R)
    (hi : Module.Injective R R) (hs : IsSimpleModule R (Ring.socle R))
    {A B : Ideal R} (hBA : B ≤ A) {κ : Cardinal.{u}}
    (hκ : SectionRank R (IdealSection A B) κ) (hinf : ℵ₀ ≤ κ) :
    ∃ ν, κ < ν ∧
      SectionRank R (IdealSection (duoRightAnnihilator hl B) (duoRightAnnihilator hl A)) ν := by
  obtain ⟨ν, hlt, hν⟩ := hκ.dual_growth hl hr hi hs hinf
  let e := idealSection_dualOppositeEquiv hl hr hi hBA
  have hAB : duoRightAnnihilator hl A ≤ duoRightAnnihilator hl B := fun x hx b hb =>
    hx b (hBA hb)
  exact ⟨ν, hlt, (hν.of_injective e.symm.toLinearMap e.symm.injective).unopposite hl hr hAB⟩

/-- The section with full numerator is the usual regular-module quotient. -/
def idealSection_topEquiv (I : Ideal R) : IdealSection (⊤ : Ideal R) I ≃ₗ[R] R ⧸ I :=
  Submodule.Quotient.equiv _ _ Submodule.topEquiv
    (Submodule.map_comap_eq_of_surjective Submodule.topEquiv.surjective I)

/-- The section with zero denominator is the ideal itself. -/
def idealSection_botEquiv (I : Ideal R) : IdealSection I (⊥ : Ideal R) ≃ₗ[R] I :=
  Submodule.quotEquivOfEqBot _ (by
    rw [← LinearMap.ker, LinearMap.ker_eq_bot]
    exact I.subtype_injective)

end DartLean.T102199

/-! ## Rank growth for the regular module -/

namespace DartLean.T102199

open _root_.Cardinal MulOpposite

universe u

/-- Evaluation at one identifies the right dual of the regular module with the opposite ring. -/
def dualRegularEquiv (R : Type u) [Ring R] : (R →ₗ[R] R) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun f := op (f 1)
  invFun a := LinearMap.mulRight R a.unop
  left_inv f := LinearMap.ext fun x => by
    change x * f 1 = f x
    simpa only [smul_eq_mul, mul_one] using (f.map_smul x (1 : R)).symm
  right_inv a := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Ranks of the two regular modules of a local duo ring agree. -/
theorem SectionRank.regular_unopposite {R : Type u} [Ring R] [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) {κ : Cardinal.{u}} (h : SectionRank Rᵐᵒᵖ Rᵐᵒᵖ κ) :
    SectionRank R R κ := by
  let o := DuoSocle.opIdealOrderIso hl hr
  let eL : IdealSection (⊤ : Ideal R) ⊥ ≃ₗ[R] R :=
    (idealSection_topEquiv ⊥).trans (Submodule.quotEquivOfEqBot _ rfl)
  let eR : IdealSection (o ⊤) (o ⊥) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := by
    rw [o.map_top, o.map_bot]
    exact (idealSection_topEquiv ⊥).trans (Submodule.quotEquivOfEqBot _ rfl)
  exact ((h.of_injective eR.symm.toLinearMap eR.symm.injective).unopposite hl hr bot_le).of_injective
    eL.toLinearMap eL.injective

theorem SectionRank.regular_growth {R : Type u} [Ring R] [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) {κ : Cardinal.{u}} (h : SectionRank R R κ)
    (hκ : ℵ₀ ≤ κ) : ∃ ν, κ < ν ∧ SectionRank R R ν := by
  obtain ⟨ν, hlt, hν⟩ := h.dual_growth hl hr hi hs hκ
  let e := dualRegularEquiv R
  exact ⟨ν, hlt, (hν.of_injective e.toLinearMap e.injective).regular_unopposite hl hr⟩

end DartLean.T102199
