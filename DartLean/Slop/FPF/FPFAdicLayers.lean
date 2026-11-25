module

public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.Artinian.Module
public import DartLean.Slop.Localization.OreCentralMultiple
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleRing.Congr
public import DartLean.Slop.Matrix.MatrixColumnLength
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Data.Matrix.PEquiv
public import DartLean.Slop.FPF.FPFAdicLeading
public import Mathlib.Algebra.Module.Bimodule
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import Mathlib.RingTheory.Noetherian.Orzech

/-! # Adic layers of a maximal ideal and their localizations -/

@[expose] public section

universe u v w

/-! ## Localizing finite bimodules over a simple Artinian classical quotient -/

namespace DartLean.FPFOreBimodule

open OreLocalization


section Maps

variable {A : Type u} [Ring A] {S : Submonoid A} [OreSet S]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable {N : Type w} [AddCommGroup N] [Module A N]

def mapAux (f : M →ₗ[A] N) : M[S⁻¹] → N[S⁻¹] :=
  liftExpand (fun x s => f x /ₒ s) fun x t s ht => by
    rw [map_smul, OreLocalization.expand _ _ _ ht]

@[simp]
private theorem mapAux_oreDiv (f : M →ₗ[A] N) (x : M) (s : S) :
    mapAux f (x /ₒ s) = f x /ₒ s := rfl

/-- Ore localization of a linear map. -/
def map (f : M →ₗ[A] N) : M[S⁻¹] →ₗ[A[S⁻¹]] N[S⁻¹] where
  toFun := mapAux f
  map_add' := by
    intro q r
    induction q using OreLocalization.ind with | _ x s
    induction r using OreLocalization.ind with | _ y t
    rw [oreDiv_add_oreDiv, mapAux_oreDiv, mapAux_oreDiv, mapAux_oreDiv, oreDiv_add_oreDiv]
    simp only [Submonoid.smul_def, map_add, map_smul]
  map_smul' := by
    intro q r
    induction q using OreLocalization.ind with | _ x s
    induction r using OreLocalization.ind with | _ y t
    simp only [RingHom.id_apply, oreDiv_smul_oreDiv, mapAux_oreDiv, map_smul]

@[simp]
theorem map_oreDiv (f : M →ₗ[A] N) (x : M) (s : S) :
    map f (x /ₒ s) = f x /ₒ s := rfl

theorem map_injective (f : M →ₗ[A] N) (hf : Function.Injective f) :
    Function.Injective (map (S := S) f) := by
  intro q r h
  induction q using OreLocalization.ind with | _ x s
  induction r using OreLocalization.ind with | _ y t
  simp only [map_oreDiv, oreDiv_eq_iff] at h ⊢
  obtain ⟨u, v, hxy, hst⟩ := h
  refine ⟨u, v, hf ?_, hst⟩
  rw [Submonoid.smul_def, map_smul, map_smul]
  simpa only [Submonoid.smul_def] using hxy

/-- Localization sends a finite module to a finite module. -/
theorem finite_localization [Module.Finite A M] :
    Module.Finite A[S⁻¹] M[S⁻¹] := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := M))
  let W := Submodule.span A[S⁻¹] ((fun x : M => x /ₒ (1 : S)) '' (s : Set M))
  have hW (x : M) : x /ₒ (1 : S) ∈ W := by
    have hx : x ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (fun z hz => ?_) ?_ ?_ ?_ hx
    · exact Submodule.subset_span ⟨z, hz, rfl⟩
    · simpa only [zero_oreDiv] using W.zero_mem
    · intro a b _ _ ha hb
      simpa only [add_oreDiv] using W.add_mem ha hb
    · intro r x _ hx
      simpa only [oreDiv_one_smul, smul_oreDiv_one] using
        W.smul_mem (r /ₒ (1 : S)) hx
  have hWtop : W = ⊤ := Submodule.eq_top_iff'.mpr fun q => by
    induction q using OreLocalization.ind with
    | _ x t =>
      have he : ((1 : A) /ₒ t) • (x /ₒ (1 : S)) = x /ₒ t :=
        OreLocalization.smul_cancel (s := (1 : S))
      rw [← he]
      exact W.smul_mem _ (hW x)
  exact ⟨⟨s.image (fun x => x /ₒ (1 : S)), by
    simpa only [Finset.coe_image] using hWtop⟩⟩

/-- The numerator map is semilinear over the inclusion into the Ore ring. -/
def numeratorLinearMap : M →ₛₗ[(OreLocalization.numeratorRingHom : A →+* A[S⁻¹])] M[S⁻¹] where
  toFun x := x /ₒ (1 : S)
  map_add' x y := (add_oreDiv (r := x) (r' := y)).symm
  map_smul' r x := by
    change (r • x) /ₒ (1 : S) = (r /ₒ (1 : S)) • (x /ₒ (1 : S))
    rw [oreDiv_one_smul, smul_oreDiv_one]

/-- The numerator map embeds a module on which each denominator acts injectively. -/
theorem numerator_injective
    (h : ∀ s : S, Function.Injective fun x : M => (s : A) • x) :
    Function.Injective (fun x : M => x /ₒ (1 : S)) := by
  intro x y hxy
  obtain ⟨u, v, e, hcoe⟩ := oreDiv_eq_iff.mp hxy
  have hv : (u : A) = v := by simpa only [Submonoid.coe_one, mul_one] using hcoe
  exact (h u (by simpa only [Submonoid.smul_def, ← hv] using e)).symm

end Maps

section Bimodule

variable {A : Type u} [Ring A] {S : Submonoid A} [OreSet S]
variable {B : Type v} [Ring B]
variable {M : Type w} [AddCommGroup M] [Module A M] [Module B M] [SMulCommClass A B M]

def scalarMap (b : B) : M →ₗ[A] M where
  toFun := (b • ·)
  map_add' := smul_add b
  map_smul' a x := (smul_comm a b x).symm

/-- A commuting scalar action on a module acts on its Ore localization. -/
def localizedAction : B →+* Module.End A[S⁻¹] M[S⁻¹] where
  toFun b := map (scalarMap b)
  map_one' := by
    ext q
    induction q using OreLocalization.ind with | _ x s
    simp [scalarMap]
  map_zero' := by
    ext q
    induction q using OreLocalization.ind with | _ x s
    simp [scalarMap, zero_oreDiv]
  map_add' b c := by
    ext q
    induction q using OreLocalization.ind with | _ x s
    simp [scalarMap, add_smul, add_oreDiv]
  map_mul' b c := by
    ext q
    induction q using OreLocalization.ind with | _ x s
    simp [scalarMap, smul_smul, mul_apply_eq_comp]

@[simp]
theorem localizedAction_oreDiv (b : B) (x : M) (s : S) :
    (localizedAction (S := S) b) (x /ₒ s) = (b • x) /ₒ s := rfl

end Bimodule

section Classical

open MulOpposite

variable {A : Type u} [Ring A] [OreSet (nonZeroDivisors A)]
variable {X : Type v} [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]

local notation "Q" => OreLocalization (nonZeroDivisors A) A
local notation "Y" => OreLocalization (nonZeroDivisors A) X
local notation "ι" => (GoldieQuotient.ι : A →+* Q)
local notation "num" => (numeratorLinearMap : X →ₛₗ[ι] Y)

/-- Localization of the right action over the opposite of the same Goldie quotient. -/
noncomputable def classicalRightAction [IsArtinian Q Y]
    (h : ∀ a ∈ nonZeroDivisors A, Function.Injective fun x : X => op a • x) :
    Qᵐᵒᵖ →+* Module.End Q Y :=
  (RingEquiv.opOp (Module.End Q Y)).symm.toRingHom.comp
    (GoldieQuotient.lift
      ((localizedAction (S := nonZeroDivisors A) (M := X) (B := Aᵐᵒᵖ)).op.comp
        (RingEquiv.opOp A).toRingHom) (fun a ha => by
          let f := localizedAction (S := nonZeroDivisors A) (M := X) (op a)
          have hi : Function.Injective f := map_injective (scalarMap (op a)) (h a ha)
          have hs := IsArtinian.surjective_of_injective_endomorphism f hi
          let e := LinearEquiv.ofBijective f ⟨hi, hs⟩
          have hu : IsUnit f := by
            refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
            · ext x
              exact e.apply_symm_apply x
            · ext x
              exact e.symm_apply_apply x
          exact hu.op)).op

theorem classicalRightAction_numerator [IsArtinian Q Y]
    (h : ∀ a ∈ nonZeroDivisors A, Function.Injective fun x : X => op a • x)
    (a : A) (x : X) :
    classicalRightAction h (op (ι a)) (num x) = num (op a • x) := by
  unfold classicalRightAction
  generalize_proofs hu
  change (unop (GoldieQuotient.lift
    ((localizedAction (S := nonZeroDivisors A) (M := X) (B := Aᵐᵒᵖ)).op.comp
      (RingEquiv.opOp A).toRingHom) hu (ι a)) : Module.End Q Y) (num x) = _
  rw [GoldieQuotient.lift_ι]
  exact localizedAction_oreDiv (op a) x 1

/-- The right Ore equations give right fractions in the same classical quotient
constructed from left fractions. -/
theorem exists_mul_right_numerator
    (hore : ∀ (a s : A), s ∈ nonZeroDivisors A →
      ∃ t ∈ nonZeroDivisors A, ∃ b : A, a * t = s * b)
    (q : Q) : ∃ s ∈ nonZeroDivisors A, ∃ a : A, q * ι s = ι a := by
  obtain ⟨a, s, ha⟩ := GoldieQuotient.exists_mul_eq q
  obtain ⟨t, ht, b, hb⟩ := hore a s s.property
  refine ⟨t, ht, b, (GoldieQuotient.isUnit_ι s).mul_left_cancel ?_⟩
  rw [← mul_assoc, ha, ← map_mul, hb, map_mul]

variable [Module (OreLocalization (nonZeroDivisors A) A)ᵐᵒᵖ
  (OreLocalization (nonZeroDivisors A) X)]
  [SMulCommClass (OreLocalization (nonZeroDivisors A) A)
    (OreLocalization (nonZeroDivisors A) A)ᵐᵒᵖ (OreLocalization (nonZeroDivisors A) X)]

omit [SMulCommClass A Aᵐᵒᵖ X] in
/-- A finite bimodule localized on the left is also generated on the right by
its numerator image if the extended right action is compatible. -/
theorem span_right_numerator [IsArtinianRing Qᵐᵒᵖ] [Module.Finite Aᵐᵒᵖ X]
    (hact : ∀ (a : A) (x : X), op (ι a) • num x = num (op a • x)) :
    Submodule.span Qᵐᵒᵖ (Set.range num) = ⊤ ∧ Module.Finite Qᵐᵒᵖ Y := by
  classical
  let W := Submodule.span Qᵐᵒᵖ (Set.range num)
  obtain ⟨g, hg⟩ := (Module.Finite.fg_top (R := Aᵐᵒᵖ) (M := X))
  have hlarge : W = Submodule.span Qᵐᵒᵖ (num '' (g : Set X)) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    swap
    · exact Set.image_subset_range _ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span Aᵐᵒᵖ (g : Set X) := hg ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [← op_unop a, ← hact]
      exact Submodule.smul_mem _ _ hx
  have hfg : W.FG := hlarge ▸ Submodule.fg_span (g.finite_toSet.image _)
  have : Module.Finite Qᵐᵒᵖ W := Module.Finite.iff_fg.mpr hfg
  have hstable (a : A) {y : Y} (hy : y ∈ W) : ι a • y ∈ W := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact Submodule.subset_span ⟨a • z, (LinearMap.map_smulₛₗ num a z)⟩
    | zero => rw [smul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact W.add_mem hx hy
    | smul b x _ hx => rw [smul_comm]; exact W.smul_mem b hx
  suffices h : W = ⊤ from ⟨h, Module.Finite.of_fg_top (h ▸ hfg)⟩
  apply Submodule.eq_top_iff'.mpr
  intro y
  induction y using OreLocalization.ind with
  | _ x s =>
    let m : W →ₗ[Qᵐᵒᵖ] W :=
      { toFun z := ⟨ι (s : A) • (z : Y), hstable (s : A) z.property⟩
        map_add' z z' := Subtype.ext (smul_add _ _ _)
        map_smul' b z := Subtype.ext (smul_comm _ _ _) }
    have hinj : Function.Injective m := fun z z' e => Subtype.ext
      ((GoldieQuotient.isUnit_ι s).smul_left_cancel.mp (congrArg Subtype.val e))
    have hx : num x ∈ W := Submodule.subset_span ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := IsArtinian.surjective_of_injective_endomorphism m hinj ⟨num x, hx⟩
    have he : ι (s : A) • ((x /ₒ s : Y)) = num x := OreLocalization.smul_cancel
    have hzy : (z : Y) = x /ₒ s := (GoldieQuotient.isUnit_ι s).smul_left_cancel.mp
      ((congrArg Subtype.val hz).trans he.symm)
    exact hzy ▸ z.property

omit [SMulCommClass A Aᵐᵒᵖ X]
  [SMulCommClass (OreLocalization (nonZeroDivisors A) A)
    (OreLocalization (nonZeroDivisors A) A)ᵐᵒᵖ (OreLocalization (nonZeroDivisors A) X)] in
/-- Every localized vector then admits a right denominator. -/
theorem exists_rightDenominator_of_span
    (hore : ∀ (a s : A), s ∈ nonZeroDivisors A →
      ∃ t ∈ nonZeroDivisors A, ∃ b : A, a * t = s * b)
    (hact : ∀ (a : A) (x : X), op (ι a) • num x = num (op a • x))
    (hspan : Submodule.span Qᵐᵒᵖ (Set.range num) = ⊤) (y : Y) :
    ∃ s ∈ nonZeroDivisors A, ∃ x : X, op (ι s) • y = num x := by
  let W := Submodule.span Qᵐᵒᵖ (Set.range num)
  have hy : y ∈ W := by rw [show W = ⊤ from hspan]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    exact ⟨1, Submonoid.one_mem _, x, by rw [hact, op_one, one_smul]⟩
  | zero => exact ⟨1, Submonoid.one_mem _, 0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨s, hs, x, hx⟩ := hz
    obtain ⟨t, ht, v, hv⟩ := hw
    obtain ⟨p, hp, r, hr⟩ := hore s t ht
    have h₁ : op (ι (s * p)) • z = num (op p • x) := by
      rw [map_mul, op_mul, mul_smul, hx, hact]
    have h₂ : op (ι (s * p)) • w = num (op r • v) := by
      rw [hr, map_mul, op_mul, mul_smul, hv, hact]
    exact ⟨s * p, Submonoid.mul_mem _ hs hp, op p • x + op r • v, by
      rw [smul_add, h₁, h₂, map_add]⟩
  | smul a z _ hz =>
    obtain ⟨s, hs, x, hx⟩ := hz
    let u : Qˣ := (GoldieQuotient.isUnit_ι ⟨s, hs⟩).unit
    obtain ⟨t, ht, r, hr⟩ := exists_mul_right_numerator hore ((↑u⁻¹ : Q) * a.unop)
    have e : a.unop * ι t = ι s * ι r := by
      rw [← hr, ← mul_assoc _ _ (ι t), ← mul_assoc]
      change _ = ((↑u : Q) * ↑u⁻¹) * a.unop * ι t
      rw [Units.mul_inv, one_mul]
    refine ⟨t, ht, op r • x, ?_⟩
    rw [← mul_smul, ← op_unop a, ← op_mul, e, op_mul, mul_smul, hx, hact]

end Classical

end DartLean.FPFOreBimodule

/-! ## Regular scalar actions on finite bimodules -/


namespace DartLean.FPFBimoduleRegular

open MulOpposite

variable {A X : Type*} [Ring A] [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X]
variable [SMulCommClass A Aᵐᵒᵖ X]

/-- In a bimodule finite on the left over a simple left Noetherian ring, a right Ore
denominator avoiding zero cannot kill a nonzero vector. -/
theorem eq_zero_of_right_smul [IsSimpleRing Aᵐᵒᵖ] [IsNoetherian A X]
    (S : Submonoid A) (hzero : (0 : A) ∉ S)
    (hore : ∀ a s : A, s ∈ S → ∃ t ∈ S, ∃ b : A, a * t = s * b)
    {x : X} {s : A} (hs : s ∈ S) (hx : op s • x = 0) : x = 0 := by
  have hmultiple {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
      ∃ s ∈ S, ∃ u v : A, s = a * u ∧ s = b * v := by
    obtain ⟨u, hu, v, h⟩ := hore a b hb
    exact ⟨a * u, S.mul_mem ha hu, u, v, rfl, h⟩
  have hkill {a b : A} {z : X} (h : op a • z = 0) : op (a * b) • z = 0 := by
    rw [op_mul, mul_smul, h, smul_zero]
  let T : Submodule A X :=
    { carrier := {z | ∃ a ∈ S, op a • z = 0}
      zero_mem' := ⟨1, S.one_mem, by simp⟩
      add_mem' := by
        rintro y z ⟨a, ha, hy⟩ ⟨b, hb, hz⟩
        obtain ⟨c, hc, u, v, hu, hv⟩ := hmultiple ha hb
        refine ⟨c, hc, ?_⟩
        rw [smul_add, show op c • y = 0 from hu.symm ▸ hkill (b := u) hy,
          show op c • z = 0 from hv.symm ▸ hkill (b := v) hz, add_zero]
      smul_mem' := by
        rintro a y ⟨s, hs, hy⟩
        refine ⟨s, hs, ?_⟩
        rw [← smul_comm a (op s), hy, smul_zero] }
  have hright {z : X} (hz : z ∈ T) (a : Aᵐᵒᵖ) : a • z ∈ T := by
    obtain ⟨s, hs, he⟩ := hz
    obtain ⟨t, ht, b, hb⟩ := hore a.unop s hs
    refine ⟨t, ht, ?_⟩
    rw [← mul_smul]
    change op (a.unop * t) • z = 0
    rw [hb]
    exact hkill he
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian T)
  have hFtorsion {z : X} (hz : z ∈ F) : ∃ s ∈ S, op s • z = 0 := by
    have hzT : z ∈ T := hF ▸ Submodule.subset_span hz
    exact hzT
  have hfinite (G : Finset X) (hG : G ⊆ F) :
      ∃ s ∈ S, ∀ z ∈ G, op s • z = 0 := by
    classical
    induction G using Finset.induction_on with
    | empty => exact ⟨1, S.one_mem, by simp⟩
    | @insert z G hz ih =>
        obtain ⟨a, ha, he⟩ := hFtorsion (hG (Finset.mem_insert_self _ _))
        obtain ⟨b, hb, hB⟩ := ih fun _ hy => hG (Finset.mem_insert_of_mem hy)
        obtain ⟨c, hc, u, v, hu, hv⟩ := hmultiple ha hb
        refine ⟨c, hc, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · rw [hu]
          exact hkill he
        · rw [hv]
          exact hkill (hB _ hy)
  obtain ⟨c, hc, hFc⟩ := hfinite F (fun _ h => h)
  have hcT {y : X} (hy : y ∈ T) : op c • y = 0 := by
    rw [← hF] at hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hFc z hz
    | zero => simp
    | add y z _ _ hy hz => simp only [smul_add, hy, hz, add_zero]
    | smul a z _ hz => rw [← smul_comm a (op c), hz, smul_zero]
  let I : Ideal Aᵐᵒᵖ :=
    { carrier := {a | ∀ y ∈ T, a • y = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb y hy
        rw [add_smul, ha y hy, hb y hy, add_zero]
      smul_mem' := by
        intro a b hb y hy
        rw [smul_eq_mul, mul_smul, hb y hy, smul_zero] }
  have htwo : I.IsTwoSided := ⟨fun {a} b ha y hy => by
    rw [mul_smul]
    exact ha _ (hright hy b)⟩
  have hne : I ≠ ⊥ := by
    intro e
    have hi : op c ∈ I := fun _ hz => hcT hz
    rw [e, Ideal.mem_bot] at hi
    have e0 : c = 0 := congrArg unop hi
    exact hzero (e0 ▸ hc)
  have ht : I = ⊤ :=
    ((isSimpleRing_iff_isTwoSided_imp (R := Aᵐᵒᵖ)).mp inferInstance).2 I htwo
      |>.resolve_left hne
  have h1 : (1 : Aᵐᵒᵖ) ∈ I := ht ▸ Submodule.mem_top
  have hh : (1 : Aᵐᵒᵖ) • x = 0 := h1 x ⟨s, hs, hx⟩
  simpa only [one_smul] using hh

end DartLean.FPFBimoduleRegular

/-! ## Free bimodules over simple Artinian rings -/


namespace DartLean.FPFSimpleBimoduleRank

variable {R K X : Type*} [Ring R] [Ring K] [AddCommGroup X] [Module R X]
variable {n : ℕ}

section MatrixAction

variable [Module (Matrix (Fin n) (Fin n) K) X] [SMulCommClass (Matrix (Fin n) (Fin n) K) R X]

private def matrixUnitAction (i j : Fin n) : X →ₗ[R] X where
  toFun x := (Matrix.single i j (1 : K) : (Matrix (Fin n) (Fin n) K)) • x
  map_add' _ _ := smul_add ..
  map_smul' a x := smul_comm _ a x

@[simp] private theorem matrixUnitAction_apply (i j : Fin n) (x : X) :
    matrixUnitAction (R := R) (K := K) i j x = (Matrix.single i j (1 : K) : (Matrix (Fin n) (Fin n) K)) • x := rfl

private theorem action_mul (i j k : Fin n) (x : X) :
    matrixUnitAction (R := R) (K := K) i j (matrixUnitAction (R := R) (K := K) j k x) =
      matrixUnitAction (R := R) (K := K) i k x := by
  simp only [matrixUnitAction_apply, ← mul_smul]
  rw [Matrix.single_mul_single_same, mul_one]

private theorem action_mul_of_ne (i j k l : Fin n) (h : j ≠ k) (x : X) :
    matrixUnitAction (R := R) (K := K) i j (matrixUnitAction (R := R) (K := K) k l x) = 0 := by
  simp only [matrixUnitAction_apply, ← mul_smul]
  rw [Matrix.single_mul_single_of_ne _ _ _ _ h, zero_smul]

private theorem action_sum (x : X) :
    ∑ i : Fin n, matrixUnitAction (R := R) (K := K) i i x = x := by
  simp only [matrixUnitAction_apply, ← Finset.sum_smul, Matrix.sum_single_one, one_smul]

include K in
/-- A commuting matrix action divides the module into equally sized summands, indexed by
the standard diagonal matrix units. -/
theorem exists_matrixLength_decomposition [NeZero n] :
    ∃ C : Submodule R X, Nonempty (X ≃ₗ[R] Fin n → C) := by
  classical
  let w : Fin n := 0
  let e (i j : Fin n) := matrixUnitAction (R := R) (K := K) (X := X) i j
  let C := LinearMap.range (e w w)
  have memC (i : Fin n) (x : X) : e w i x ∈ C := by
    refine ⟨e w i x, ?_⟩
    simp only [e, action_mul]
  have fixC (x : C) : e w w (x : X) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact action_mul _ _ _ _
  let f : X →ₗ[R] (Fin n → C) := LinearMap.pi fun i =>
    (e w i).codRestrict C (memC i)
  let g (v : Fin n → C) : X := ∑ i, e i w (v i : X)
  have left (x : X) : g (f x) = x := by
    change (∑ i : Fin n, e i w (e w i x)) = x
    simp only [e, action_mul, action_sum]
  have right (v : Fin n → C) : f (g v) = v := by
    funext i
    apply Subtype.ext
    change e w i (∑ j : Fin n, e j w (v j : X)) = (v i : X)
    rw [map_sum, Finset.sum_eq_single i]
    · simpa only [e, action_mul] using fixC (v i)
    · intro j _ hj
      exact action_mul_of_ne _ _ _ _ hj.symm _
    · simp
  exact ⟨C, ⟨LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective left,
    Function.RightInverse.surjective right⟩⟩⟩

end MatrixAction

section SimpleArtinian

open MulOpposite

variable [IsSimpleRing R] [IsArtinianRing R] [Module Rᵐᵒᵖ X]
variable [SMulCommClass Rᵐᵒᵖ R X] [Module.Finite R X]

/-- A bimodule finite on one side over a simple Artinian ring is free on that side.
The opposite action supplies the matrix-unit decomposition responsible for divisibility
of its composition length by the length of the regular module. -/
theorem exists_pi_equiv_regular : ∃ m : ℕ, Nonempty (X ≃ₗ[R] Fin m → R) := by
  classical
  obtain ⟨k, _, D, _, ⟨e⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing Rᵐᵒᵖ
  let : Module (Matrix (Fin k) (Fin k) D) X := Module.compHom X e.symm.toRingHom
  have : SMulCommClass (Matrix (Fin k) (Fin k) D) R X :=
    ⟨fun a b x => smul_comm (e.symm a) b x⟩
  obtain ⟨C, ⟨φ⟩⟩ := exists_matrixLength_decomposition (K := D) (n := k) (R := R) (X := X)
  obtain ⟨h, _, L, hL, ⟨ψ⟩⟩ := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  have hlen : Module.length R R = k := by
    rw [length_eq_of_ringEquiv ((RingEquiv.opOp R).trans e.op)]
    exact length_matrix_op_eq_of_divisionRing
  have hlen' : Module.length R R = h := calc
    _ = Module.length R (Fin h → L) := ψ.length_eq
    _ = h := by
      rw [Module.length_pi_of_fintype]
      simp
  have heq : h = k := by exact_mod_cast hlen'.symm.trans hlen
  subst h
  have htype : IsIsotypicOfType R C L :=
    (IsSimpleRing.isIsotypic R R).isIsotypicOfType (M := ↥C) (S := ↥L)
  obtain ⟨m, ⟨χ⟩⟩ := htype.linearEquiv_fun
  let swap : (Fin k → Fin m → L) ≃ₗ[R] (Fin m → Fin k → L) :=
    { toFun := fun f i j => f j i
      invFun := fun f j i => f i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨m, ⟨φ.trans ((LinearEquiv.piCongrRight fun _ => χ).trans
    (swap.trans (LinearEquiv.piCongrRight fun _ => ψ.symm)))⟩⟩

end SimpleArtinian

end DartLean.FPFSimpleBimoduleRank

/-! ## Bimodule structure on adic layers over a noncommutative residue ring -/

namespace DartLean.FPFAdicLayers

open MulOpposite OreLocalization


variable {R : Type u} [Ring R] (M : Ideal R) [M.IsTwoSided]

/-- The submodule of the nth power consisting of elements of the next power. -/
def next (n : ℕ) : Submodule R (M ^ n : Ideal R) :=
  Submodule.comap (M ^ n : Ideal R).subtype (M ^ (n + 1) : Ideal R)

/-- A layer of the adic filtration, with its induced residue bimodule structure. -/
abbrev Layer (n : ℕ) := (M ^ n : Ideal R) ⧸ next M n

abbrev Residue := R ⧸ M

/-- The map from the nth power to the nth layer. -/
abbrev mk (n : ℕ) : (M ^ n : Ideal R) →ₗ[R] Layer M n := (next M n).mkQ

omit [M.IsTwoSided] in
theorem mk_surjective (n : ℕ) : Function.Surjective (mk M n) := (next M n).mkQ_surjective

omit [M.IsTwoSided] in
theorem mk_eq_zero_iff (n : ℕ) {x : (M ^ n : Ideal R)} :
    mk M n x = 0 ↔ (x : R) ∈ M ^ (n + 1) :=
  Submodule.Quotient.mk_eq_zero (next M n)

omit [M.IsTwoSided] in
theorem mk_eq_mk_iff (n : ℕ) {x y : (M ^ n : Ideal R)} :
    mk M n x = mk M n y ↔ (x : R) - y ∈ M ^ (n + 1) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  rfl

def rightMulOnPower (n : ℕ) (r : R) : (M ^ n : Ideal R) →ₗ[R] (M ^ n : Ideal R) where
  toFun x := ⟨(x : R) * r, (M ^ n).mul_mem_right r x.property⟩
  map_add' x y := Subtype.ext (by simp only [Submodule.coe_add, add_mul])
  map_smul' a x := Subtype.ext (by simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, mul_assoc])

/-- Right multiplication on an adic layer. -/
def rightMul (n : ℕ) (r : R) : Layer M n →ₗ[R] Layer M n :=
  (next M n).mapQ (next M n) (rightMulOnPower M n r)
    fun _ hx => (M ^ (n + 1)).mul_mem_right r hx

@[simp]
theorem rightMul_mk (n : ℕ) (r : R) (x : (M ^ n : Ideal R)) :
    rightMul M n r (mk M n x) = mk M n ⟨(x : R) * r, (M ^ n).mul_mem_right r x.property⟩ :=
  rfl

/-- The left action on the layer factors through the residue ring. -/
def residueLeft (n : ℕ) : Residue M →+* Module.End ℤ (Layer M n) :=
  Ideal.Quotient.lift M (Module.toModuleEnd ℤ (Layer M n)) fun r hr => by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    change r • mk M n x = 0
    rw [← map_smul, mk_eq_zero_iff]
    change r * (x : R) ∈ M ^ (n + 1)
    rw [show n + 1 = 1 + n by omega]
    exact FPFAdicLeading.mul_mem_pow_add M (by simpa only [Submodule.pow_one] using hr) x.property

instance leftModule (n : ℕ) : Module (Residue M) (Layer M n) :=
  Module.compHom (Layer M n) (residueLeft M n)

@[simp]
theorem residue_smul_mk (n : ℕ) (r : R) (x : (M ^ n : Ideal R)) :
    Ideal.Quotient.mk M r • mk M n x = mk M n (r • x) :=
  by
    change residueLeft M n (Ideal.Quotient.mk M r) (mk M n x) = _
    rw [residueLeft, Ideal.Quotient.lift_mk]
    exact (map_smul (mk M n) r x).symm

/-- Right multiplication viewed as a ring hom into the opposite endomorphism ring. -/
def rightAction (n : ℕ) : R →+* (Module.End R (Layer M n))ᵐᵒᵖ where
  toFun r := op (rightMul M n r)
  map_one' := by
    apply unop_injective
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    simp only [unop_op, unop_one, rightMul_mk, one_apply_eq_self, mul_one]
  map_zero' := by
    apply unop_injective
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    simp only [unop_op, unop_zero, rightMul_mk, LinearMap.zero_apply, mk_eq_zero_iff, mul_zero]
    exact (M ^ (n + 1)).zero_mem
  map_add' a b := by
    apply unop_injective
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    simp only [unop_op, unop_add, rightMul_mk, LinearMap.add_apply, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [Submodule.coe_add, mul_add])
  map_mul' a b := by
    apply unop_injective
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    simp only [unop_op, unop_mul, mul_apply_eq_comp, rightMul_mk]
    congr 1
    exact Subtype.ext (by simp only [mul_assoc])

/-- The right action on the layer also factors through the residue ring. -/
def residueRight (n : ℕ) : Residue M →+* (Module.End R (Layer M n))ᵐᵒᵖ :=
  Ideal.Quotient.lift M (rightAction M n) fun r hr => by
    apply unop_injective
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    change rightMul M n r (mk M n x) = 0
    rw [rightMul_mk, mk_eq_zero_iff]
    exact FPFAdicLeading.mul_mem_pow_add M x.property (by simpa only [Submodule.pow_one] using hr)

noncomputable instance rightModule (n : ℕ) : Module (Residue M)ᵐᵒᵖ (Layer M n) :=
  Module.compHom (Layer M n) ((RingEquiv.opOp _).symm.toRingHom.comp (residueRight M n).op)

@[simp]
theorem residue_op_smul_mk (n : ℕ) (r : R) (x : (M ^ n : Ideal R)) :
    op (Ideal.Quotient.mk M r) • mk M n x =
      mk M n ⟨(x : R) * r, (M ^ n).mul_mem_right r x.property⟩ := by
  change (residueRight M n (Ideal.Quotient.mk M r)).unop (mk M n x) = _
  rw [residueRight, Ideal.Quotient.lift_mk]
  exact rightMul_mk M n r x

instance commute (n : ℕ) : SMulCommClass (Residue M) (Residue M)ᵐᵒᵖ (Layer M n) where
  smul_comm a b z := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) a
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := M) b.unop
    have hb : b = op (Ideal.Quotient.mk M s) := by rw [hs, op_unop]
    rw [hb]
    obtain ⟨x, rfl⟩ := mk_surjective M n z
    simp only [residue_op_smul_mk, residue_smul_mk]
    congr 1
    exact Subtype.ext (by simp only [SetLike.val_smul, smul_eq_mul, mul_assoc])

/-- The action from the original ring factors through the residue action. -/
theorem residue_smul_eq (n : ℕ) (r : R) (z : Layer M n) :
    Ideal.Quotient.mk M r • z = r • z := by
  obtain ⟨x, rfl⟩ := mk_surjective M n z
  rw [residue_smul_mk, map_smul]

instance finite_left [IsNoetherianRing R] (n : ℕ) : Module.Finite (Residue M) (Layer M n) := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := R) (M := Layer M n))
  refine ⟨⟨s, Submodule.eq_top_iff'.mpr fun z => ?_⟩⟩
  have hz : z ∈ Submodule.span R (s : Set (Layer M n)) := hs ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [← residue_smul_eq M n]
    exact Submodule.smul_mem _ _ hx

instance finite_right [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ) :
    Module.Finite (Residue M)ᵐᵒᵖ (Layer M n) := by
  let I := (M ^ n : Ideal R).toTwoSided.asIdealOpposite
  let f : I →ₛₗ[(Ideal.Quotient.mk M).op] Layer M n :=
    { toFun := fun x => mk M n ⟨(x : Rᵐᵒᵖ).unop, by
        simpa only [I, TwoSidedIdeal.mem_asIdealOpposite, Ideal.mem_toTwoSided] using x.property⟩
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
      map_smul' := fun r x => by
        change _ = op (Ideal.Quotient.mk M r.unop) • _
        rw [residue_op_smul_mk]
        congr 1 }
  refine Module.Finite.of_surjective f ?_
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective M n z
  refine ⟨⟨op (x : R), ?_⟩, rfl⟩
  simpa only [I, TwoSidedIdeal.mem_asIdealOpposite, Ideal.mem_toTwoSided, unop_op] using x.property

omit [M.IsTwoSided] in
/-- A finite projective power comes with finite dual coordinates. -/
theorem exists_dual_coordinates [IsNoetherianRing R] (n : ℕ)
    [Module.Projective R (M ^ n : Ideal R)] :
    ∃ (k : ℕ) (g : Fin k → (M ^ n : Ideal R))
      (f : Fin k → ((M ^ n : Ideal R) →ₗ[R] R)),
      ∀ x : (M ^ n : Ideal R), (∑ i, f i x • g i) = x := by
  classical
  obtain ⟨k, s, t, _, _, ht⟩ := Module.Finite.exists_comp_eq_id_of_projective R (M ^ n : Ideal R)
  refine ⟨k, fun i => s (Pi.single i 1), fun i => (LinearMap.proj i).comp t, fun x => ?_⟩
  have e := LinearMap.congr_fun ht x
  change s (t x) = x at e
  change (∑ i, t x i • s (Pi.single i 1)) = x
  calc
    _ = s (∑ i, Pi.single i (t x i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul]
      congr 1
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    _ = x := by rw [Finset.univ_sum_single, e]


omit [M.IsTwoSided] in
/-- A pair of coefficients, some nonzero, has a least occurring adic degree. -/
theorem exists_pair_degree (hsep : (⨅ n : ℕ, M ^ n) = ⊥) {a b : R}
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ j : ℕ, a ∈ M ^ j ∧ b ∈ M ^ j ∧ (a ∉ M ^ (j + 1) ∨ b ∉ M ^ (j + 1)) := by
  classical
  have hh : ∃ n : ℕ, ¬ (a ∈ M ^ n ∧ b ∈ M ^ n) := by
    by_contra! h
    have ha := (Submodule.mem_iInf _).mpr (fun n => (h n).1 : ∀ n, a ∈ M ^ n)
    have hb := (Submodule.mem_iInf _).mpr (fun n => (h n).2 : ∀ n, b ∈ M ^ n)
    rw [hsep, Submodule.mem_bot] at ha hb
    exact hne.elim (fun e => e ha) (fun e => e hb)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hh = j + 1 := by
    cases e : Nat.find hh with
    | zero =>
      exact False.elim ((Nat.find_spec hh) (e.symm ▸ by
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact ⟨Submodule.mem_top, Submodule.mem_top⟩))
    | succ j => exact ⟨j, rfl⟩
  have hnow : a ∈ M ^ j ∧ b ∈ M ^ j := by
    by_contra h
    have := Nat.find_min' hh h
    omega
  refine ⟨j, hnow.1, hnow.2, ?_⟩
  have hn : ¬ (a ∈ M ^ (j + 1) ∧ b ∈ M ^ (j + 1)) := hj ▸ Nat.find_spec hh
  exact not_and_or.mp hn

/-- Right-linear independence of a pair in an adic layer lifts to the ring,
provided the powers are projective on the left. -/
theorem lift_rightIndependent [IsNoetherianRing R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    {n : ℕ} (x y : (M ^ n : Ideal R))
    (hind : ∀ a b : Residue M, op a • mk M n x + op b • mk M n y = 0 →
      a = 0 ∧ b = 0) {a b : R} (hab : (x : R) * a + (y : R) * b = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hn
  obtain ⟨j, ha, hb, hnext⟩ := exists_pair_degree M hsep (not_and_or.mp hn)
  have : Module.Projective R (M ^ j : Ideal R) := hproj j
  obtain ⟨k, g, f, hf⟩ := exists_dual_coordinates M j
  let a' : (M ^ j : Ideal R) := ⟨a, ha⟩
  let b' : (M ^ j : Ideal R) := ⟨b, hb⟩
  have e : (x : R) • a' + (y : R) • b' = 0 := Subtype.ext
    (by simpa only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, Submodule.coe_zero] using hab)
  have hterms (i : Fin k) : f i a' ∈ M ∧ f i b' ∈ M := by
    have e' := congrArg (f i) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e'
    have er : op (Ideal.Quotient.mk M (f i a')) • mk M n x +
        op (Ideal.Quotient.mk M (f i b')) • mk M n y = 0 := by
      rw [residue_op_smul_mk, residue_op_smul_mk, ← map_add, mk_eq_zero_iff]
      change (x : R) * f i a' + (y : R) * f i b' ∈ M ^ (n + 1)
      rw [e']
      exact (M ^ (n + 1)).zero_mem
    obtain ⟨h₁, h₂⟩ := hind _ _ er
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp h₁, Ideal.Quotient.eq_zero_iff_mem.mp h₂⟩
  have ha' : a ∈ M ^ (j + 1) := by
    have e' := congrArg Subtype.val (hf a')
    simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] at e'
    change _ = a at e'
    rw [← e', Ideal.IsTwoSided.pow_succ]
    exact (M * M ^ j : Ideal R).sum_mem fun i _ => Ideal.mul_mem_mul (hterms i).1 (g i).property
  have hb' : b ∈ M ^ (j + 1) := by
    have e' := congrArg Subtype.val (hf b')
    simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] at e'
    change _ = b at e'
    rw [← e', Ideal.IsTwoSided.pow_succ]
    exact (M * M ^ j : Ideal R).sum_mem fun i _ => Ideal.mul_mem_mul (hterms i).2 (g i).property
  exact hnext.elim (fun f => f ha') (fun f => f hb')

/-- A Noetherian regular module cannot contain a free pair. -/
theorem not_ring_pair_independent [Nontrivial R] [IsNoetherianRing R] (x y : R) :
    ¬ (∀ a b : R, a * x + b * y = 0 → a = 0 ∧ b = 0) := by
  intro h
  let f : (Fin 2 → R) →ₗ[R] R :=
    (LinearMap.proj (0 : Fin 2)).smulRight x + (LinearMap.proj (1 : Fin 2)).smulRight y
  let g : (Fin 2 → R) →ₗ[R] Fin 1 → R := LinearMap.pi fun _ => f
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro a ha
    have e := congrFun (LinearMap.mem_ker.mp ha) (0 : Fin 1)
    change a 0 * x + a 1 * y = 0 at e
    obtain ⟨e₀, e₁⟩ := h _ _ e
    funext i
    fin_cases i
    · exact e₀
    · exact e₁
  have e := card_le_of_injective R g hg
  simp at e

/-- A right-independent pair cannot occur in any layer of the separated filtration. -/
theorem not_rightIndependent [Nontrivial R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    {n : ℕ} (x y : (M ^ n : Ideal R)) :
    ¬ (∀ a b : Residue M, op a • mk M n x + op b • mk M n y = 0 →
      a = 0 ∧ b = 0) := by
  intro hind
  apply not_ring_pair_independent (op (x : R)) (op (y : R))
  intro a b h
  have e := congrArg unop h
  obtain ⟨ha, hb⟩ := lift_rightIndependent M hsep hproj x y hind
    (by simpa only [unop_add, unop_mul, unop_op, unop_zero] using e)
  exact ⟨unop_injective (by simpa only [unop_zero] using ha),
    unop_injective (by simpa only [unop_zero] using hb)⟩

section Localized

variable [OreSet (nonZeroDivisors (Residue M))]
local notation "A" => Residue M
local notation "B" => OreLocalization (nonZeroDivisors A) A
local notation "W[" n "]" => OreLocalization (nonZeroDivisors A) (Layer M n)
local notation "ι" => (GoldieQuotient.ι : A →+* B)
local notation "num[" n "]" => (FPFOreBimodule.numeratorLinearMap : Layer M n →ₛₗ[ι] W[n])

/-- A pair of left-independent elements in the localized layer lifts to a
left-independent pair in the original ring. -/
theorem lift_leftIndependent [IsNoetherianRing R] [IsSemisimpleRing B]
    [∀ n, Module Bᵐᵒᵖ (W[n])]
    (hact : ∀ (n : ℕ) (a : A) (z : Layer M n),
      op (ι a) • num[n] z = num[n] (op a • z))
    (hinj : ∀ n, Function.Injective (num[n]))
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    {n : ℕ} (x y : (M ^ n : Ideal R))
    (hind : ∀ a b : B, a • num[n] (mk M n x) + b • num[n] (mk M n y) = 0 →
      a = 0 ∧ b = 0) {a b : R} (hab : a * (x : R) + b * (y : R) = 0) :
    a = 0 ∧ b = 0 := by
  classical
  by_contra hn
  obtain ⟨j, ha, hb, hnext⟩ := exists_pair_degree M hsep (not_and_or.mp hn)
  have : Module.Projective R (M ^ n : Ideal R) := hproj n
  obtain ⟨k, g, f, hf⟩ := exists_dual_coordinates M n
  let a' : (M ^ j : Ideal R) := ⟨a, ha⟩
  let b' : (M ^ j : Ideal R) := ⟨b, hb⟩
  let x' := num[n] (mk M n x)
  let y' := num[n] (mk M n y)
  let a₀ := num[j] (mk M j a')
  let b₀ := num[j] (mk M j b')
  let pair : B × B →ₗ[B] W[n] :=
    (LinearMap.fst B B B).smulRight x' + (LinearMap.snd B B B).smulRight y'
  have hpair : Function.Injective pair := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨p, q⟩ hpq
    change p • x' + q • y' = 0 at hpq
    exact Prod.ext (hind _ _ hpq).1 (hind _ _ hpq).2
  have selectors (u v : B) : ∃ ℓ : W[n] →ₗ[B] B, ℓ x' = u ∧ ℓ y' = v := by
    let L : B × B →ₗ[B] B :=
      (LinearMap.fst B B B).smulRight u + (LinearMap.snd B B B).smulRight v
    obtain ⟨ℓ, hℓ⟩ := IsSemisimpleModule.extension_property pair hpair L
    have hx := LinearMap.congr_fun hℓ (1, 0)
    have hy := LinearMap.congr_fun hℓ (0, 1)
    exact ⟨ℓ, by simpa [pair, L] using hx, by simpa [pair, L] using hy⟩
  let p (i : Fin k) := ι (Ideal.Quotient.mk M (f i x))
  let q (i : Fin k) := ι (Ideal.Quotient.mk M (f i y))
  let w (i : Fin k) := num[n] (mk M n (g i))
  have ex : (∑ i, p i • w i) = x' := by
    have e := congrArg (fun v => num[n] (mk M n v)) (hf x)
    simp only [map_sum, LinearMap.map_smulₛₗ] at e
    convert e using 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [p, w, RingHom.id_apply]
      rw [← residue_smul_eq M n, LinearMap.map_smulₛₗ]
  have ey : (∑ i, q i • w i) = y' := by
    have e := congrArg (fun v => num[n] (mk M n v)) (hf y)
    simp only [map_sum, LinearMap.map_smulₛₗ] at e
    convert e using 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [q, w, RingHom.id_apply]
      rw [← residue_smul_eq M n, LinearMap.map_smulₛₗ]
  have equation (i : Fin k) : op (p i) • a₀ + op (q i) • b₀ = 0 := by
    have e : a • x + b • y = 0 := Subtype.ext
      (by simpa only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul,
        Submodule.coe_zero] using hab)
    have er := congrArg (f i) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at er
    change op (ι _) • num[j] _ + op (ι _) • num[j] _ = 0
    rw [hact, hact, ← map_add, ← map_zero (num[j])]
    rw [residue_op_smul_mk, residue_op_smul_mk, ← map_add]
    apply congrArg (num[j])
    rw [mk_eq_zero_iff]
    change a * f i x + b * f i y ∈ M ^ (j + 1)
    rw [er]
    exact (M ^ (j + 1)).zero_mem
  have cancel (ℓ : W[n] →ₗ[B] B) :
      op (ℓ x') • a₀ + op (ℓ y') • b₀ = 0 := by
    have he : (∑ i, op (ℓ (w i)) • (op (p i) • a₀ + op (q i) • b₀)) = 0 := by
      simp only [equation, smul_zero, Finset.sum_const_zero]
    simp only [smul_add, ← mul_smul, ← op_mul, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← Finset.op_sum] at he
    have e₁ := congrArg ℓ ex
    have e₂ := congrArg ℓ ey
    simp only [map_sum, map_smul, smul_eq_mul] at e₁ e₂
    rwa [e₁, e₂] at he
  obtain ⟨ℓ₁, hx₁, hy₁⟩ := selectors 1 0
  obtain ⟨ℓ₂, hx₂, hy₂⟩ := selectors 0 1
  have ea : a₀ = 0 := by
    simpa only [hx₁, hy₁, op_one, op_zero, one_smul, zero_smul, add_zero]
      using cancel ℓ₁
  have eb : b₀ = 0 := by
    simpa only [hx₂, hy₂, op_one, op_zero, one_smul, zero_smul, zero_add]
      using cancel ℓ₂
  have eqa : mk M j a' = 0 := (hinj j) (ea.trans (map_zero (num[j])).symm)
  have eqb : mk M j b' = 0 := (hinj j) (eb.trans (map_zero (num[j])).symm)
  exact hnext.elim (fun h => h ((mk_eq_zero_iff M j).mp eqa))
    (fun h => h ((mk_eq_zero_iff M j).mp eqb))

end Localized

end DartLean.FPFAdicLayers

/-! ## Rank and simplicity of localized adic layers -/


namespace DartLean.FPFAdicLayers

open MulOpposite OreLocalization


variable {R : Type u} [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
  (M : Ideal R) [M.IsTwoSided]

section TorsionFree

variable [IsSimpleRing (Residue M)] [IsNoetherianRing (Residue M)]
  [IsNoetherianRing (Residue M)ᵐᵒᵖ]

local notation "Aₘ" => Residue M

omit [IsNoetherianRing Rᵐᵒᵖ] in
theorem right_regular_injective
    (hsemi : ∀ a : Aₘ, (∀ r : Aₘ, a * r * a = 0) → a = 0)
    (n : ℕ) (a : Aₘ) (ha : a ∈ nonZeroDivisors Aₘ) :
    Function.Injective fun x : Layer M n => op a • x := by
  intro x y h
  apply sub_eq_zero.mp
  refine FPFBimoduleRegular.eq_zero_of_right_smul (nonZeroDivisors Aₘ)
    (zero_notMem_nonZeroDivisors) (fun r _ hs => FPFNoetherianPrime.exists_right_ore hsemi r hs)
    ha ?_
  exact smul_sub _ _ _ |>.trans (sub_eq_zero.mpr h)

omit [IsNoetherianRing R] in
theorem left_regular_injective
    (hsemi : ∀ a : Aₘ, (∀ r : Aₘ, a * r * a = 0) → a = 0)
    (n : ℕ) (a : Aₘ) (ha : a ∈ nonZeroDivisors Aₘ) :
    Function.Injective fun x : Layer M n => a • x := by
  let : Module Aₘᵐᵒᵖᵐᵒᵖ (Layer M n) :=
    Module.compHom (Layer M n) (RingEquiv.opOp Aₘ).symm.toRingHom
  have : SMulCommClass Aₘᵐᵒᵖ Aₘᵐᵒᵖᵐᵒᵖ (Layer M n) :=
    ⟨fun a b x => (smul_comm ((RingEquiv.opOp Aₘ).symm b) a x).symm⟩
  intro x y h
  apply sub_eq_zero.mp
  refine FPFBimoduleRegular.eq_zero_of_right_smul (nonZeroDivisors Aₘᵐᵒᵖ)
    zero_notMem_nonZeroDivisors
    (fun r s hs => by
      obtain ⟨t, b, he⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemi r.unop
        ⟨s.unop, DartLean.unop_mem_nonZeroDivisors hs⟩
      exact ⟨op (t : Aₘ), DartLean.op_mem_nonZeroDivisors t.property, op b,
        congrArg op he⟩)
    (DartLean.op_mem_nonZeroDivisors ha) ?_
  change a • (x - y) = 0
  exact smul_sub _ _ _ |>.trans (sub_eq_zero.mpr h)

end TorsionFree

section Localized

variable [IsSimpleRing (Residue M)] [IsNoetherianRing (Residue M)]
  [IsNoetherianRing (Residue M)ᵐᵒᵖ] [OreSet (nonZeroDivisors (Residue M))]

local notation "Aₘ" => Residue M
local notation "Qₘ" => OreLocalization (nonZeroDivisors Aₘ) Aₘ
local notation "W[" n "]" => OreLocalization (nonZeroDivisors Aₘ) (Layer M n)
local notation "ι" => (GoldieQuotient.ι : Aₘ →+* Qₘ)
local notation "num[" n "]" => (FPFOreBimodule.numeratorLinearMap : Layer M n →ₛₗ[ι] W[n])

local instance (n : ℕ) : Module.Finite Qₘ W[n] := FPFOreBimodule.finite_localization

omit [IsNoetherianRing Rᵐᵒᵖ] [IsSimpleRing (Residue M)]
  [IsNoetherianRing (Residue M)ᵐᵒᵖ] in
theorem localized_isArtinian
    (h : ∀ a : Aₘ, (∀ r : Aₘ, a * r * a = 0) → a = 0) (n : ℕ) :
    IsArtinian Qₘ W[n] := by
  have : IsArtinianRing Qₘ := GoldieQuotient.isArtinianRing (B := Residue M) h
  exact isArtinian_of_fg_of_artinian' (R := Qₘ) (M := W[n])

noncomputable def localizedRightAction
    (h : ∀ a : Aₘ, (∀ r : Aₘ, a * r * a = 0) → a = 0) (n : ℕ) :
    Qₘᵐᵒᵖ →+* Module.End Qₘ W[n] :=
  @FPFOreBimodule.classicalRightAction (Residue M) _ _ (Layer M n) _ _ _ _
    (localized_isArtinian M h n) (right_regular_injective M h n)

@[instance_reducible] noncomputable def localizedRightModule
    (h : ∀ a : Aₘ, (∀ r : Aₘ, a * r * a = 0) → a = 0) (n : ℕ) :
    Module Qₘᵐᵒᵖ W[n] :=
  Module.compHom (R := Module.End Qₘ W[n]) (S := Qₘᵐᵒᵖ) W[n]
    (localizedRightAction M h n)

variable (hsemi : ∀ a : Residue M, (∀ r : Residue M, a * r * a = 0) → a = 0)

omit [IsNoetherianRing Rᵐᵒᵖ] in
theorem localized_right_smul_num (n : ℕ) (a : Aₘ) (x : Layer M n) :
    letI : Module Qₘᵐᵒᵖ W[n] := localizedRightModule M hsemi n
    op (ι a) • num[n] x = num[n] (op a • x) := by
  exact @FPFOreBimodule.classicalRightAction_numerator (Residue M) _ _ (Layer M n)
    _ _ _ _ (localized_isArtinian M hsemi n) (right_regular_injective M hsemi n) a x

omit [IsNoetherianRing Rᵐᵒᵖ] in
theorem localizedRightModule_comm (n : ℕ) :
    letI : Module Qₘᵐᵒᵖ W[n] := localizedRightModule M hsemi n
    SMulCommClass Qₘ Qₘᵐᵒᵖ W[n] := by
  let := localizedRightModule M hsemi n
  exact ⟨fun a b x => ((localizedRightAction M hsemi n) b).map_smul a x |>.symm⟩

omit [IsNoetherianRing R] in
include hsemi in
theorem num_injective (n : ℕ) : Function.Injective (num[n]) :=
  FPFOreBimodule.numerator_injective (fun s => left_regular_injective M hsemi n s s.property)

private theorem equiv_regular_of_no_pair {D X : Type u} [Ring D] [Nontrivial D]
    [AddCommGroup X] [Module D X] [Nontrivial X]
    (hfree : ∃ m : ℕ, Nonempty (X ≃ₗ[D] Fin m → D))
    (hpair : ∀ x y : X, ¬ ∀ a b : D, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Nonempty (D ≃ₗ[D] X) := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := hfree
  cases m with
  | zero =>
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact False.elim (hxy (e.injective (Subsingleton.elim _ _)))
  | succ m =>
    cases m with
    | zero => exact ⟨(LinearEquiv.funUnique (Fin 1) D D).symm.trans e.symm⟩
    | succ m =>
      let i : Fin (m + 2) := 0
      let j : Fin (m + 2) := 1
      have hij : i ≠ j := by
        intro h
        have hh := congrArg Fin.val h
        change (0 : ℕ) = 1 at hh
        omega
      exfalso
      apply hpair (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))
      intro a b h
      have hh := congrArg e h
      simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, map_zero] at hh
      have h₁ := congrFun hh i
      have h₂ := congrFun hh j
      constructor
      · simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
          smul_eq_mul, mul_one, mul_zero, add_zero, Pi.zero_apply] using h₁
      · simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
          smul_eq_mul, mul_one, mul_zero, zero_add, Pi.zero_apply] using h₂

include hsemi in
theorem localized_left_no_pair [Nontrivial R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (n : ℕ) (x y : W[n]) :
    ¬ ∀ a b : Qₘ, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
  have : IsSemisimpleRing Qₘ := GoldieQuotient.isSemisimpleRing hsemi
  let (j : ℕ) := localizedRightModule M hsemi j
  intro hp
  obtain ⟨v, s, rfl⟩ : ∃ v s, v /ₒ s = x := OreLocalization.ind (fun v s => ⟨v, s, rfl⟩) x
  obtain ⟨w, t, rfl⟩ : ∃ w t, w /ₒ t = y := OreLocalization.ind (fun w t => ⟨w, t, rfl⟩) y
  obtain ⟨x', rfl⟩ := mk_surjective M n v
  obtain ⟨y', rfl⟩ := mk_surjective M n w
  apply not_ring_pair_independent (x' : R) (y' : R)
  apply lift_leftIndependent M (localized_right_smul_num M hsemi) (num_injective M hsemi)
    hsep hproj x' y'
  intro a b e
  rw [← show ι (s : Aₘ) • (mk M n x' /ₒ s : W[n]) = num[n] (mk M n x') from
    OreLocalization.smul_cancel,
    ← show ι (t : Aₘ) • (mk M n y' /ₒ t : W[n]) = num[n] (mk M n y') from
    OreLocalization.smul_cancel, ← mul_smul, ← mul_smul] at e
  obtain ⟨ha, hb⟩ := hp _ _ e
  exact ⟨(GoldieQuotient.isUnit_ι s).mul_left_eq_zero.mp ha,
    (GoldieQuotient.isUnit_ι t).mul_left_eq_zero.mp hb⟩

theorem localized_right_no_pair [Nontrivial R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (n : ℕ) :
    letI : Module Qₘᵐᵒᵖ W[n] := localizedRightModule M hsemi n
    ∀ x y : W[n], ¬ ∀ a b : Qₘᵐᵒᵖ, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
  have : IsSemisimpleRing Qₘ := GoldieQuotient.isSemisimpleRing hsemi
  let := localizedRightModule M hsemi n
  have : SMulCommClass Qₘ Qₘᵐᵒᵖ W[n] := localizedRightModule_comm M hsemi n
  have hact := localized_right_smul_num M hsemi n
  obtain ⟨hspan, _⟩ := FPFOreBimodule.span_right_numerator hact
  have hclear := FPFOreBimodule.exists_rightDenominator_of_span
    (fun a _ hs => FPFNoetherianPrime.exists_right_ore hsemi a hs) hact hspan
  intro x y hp
  obtain ⟨s, hs, v, hv⟩ := hclear x
  obtain ⟨t, ht, w, hw⟩ := hclear y
  obtain ⟨x', rfl⟩ := mk_surjective M n v
  obtain ⟨y', rfl⟩ := mk_surjective M n w
  apply not_rightIndependent M hsep hproj x' y'
  intro a b he
  have h := congrArg (num[n]) he
  rw [map_add, map_zero, ← hact, ← hact, ← hv, ← hw, ← mul_smul, ← mul_smul] at h
  obtain ⟨ha, hb⟩ := hp _ _ h
  have hu : IsUnit (op (ι s)) := (GoldieQuotient.isUnit_ι ⟨s, hs⟩).op
  have hu' : IsUnit (op (ι t)) := (GoldieQuotient.isUnit_ι ⟨t, ht⟩).op
  exact ⟨(show Function.Injective (ι) from GoldieQuotient.ι_injective) (by
    simpa only [unop_op, unop_zero, map_zero] using congrArg unop (hu.mul_left_eq_zero.mp ha)),
    (show Function.Injective (ι) from GoldieQuotient.ι_injective) (by
    simpa only [unop_op, unop_zero, map_zero] using congrArg unop (hu'.mul_left_eq_zero.mp hb))⟩

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] [IsNoetherianRing (Residue M)ᵐᵒᵖ] in
private theorem localized_isSimpleRing : IsSimpleRing Qₘ := by
    apply GoldieQuotient.isSimpleRing
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    apply Or.inr
    let J : Ideal Aₘ :=
      { carrier := {x | ∀ r : Aₘ, x * r * b = 0}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy r
          rw [add_mul, add_mul, hx r, hy r, add_zero]
        smul_mem' := by
          intro z x hx r
          change z * x * r * b = 0
          rw [mul_assoc z x r, mul_assoc z (x * r) b, hx r, mul_zero] }
    have htwo : J.IsTwoSided := ⟨fun {x} y hx r => by
      rw [mul_assoc x y r]
      exact hx _⟩
    have hJ : J ≠ ⊥ := by
      intro e
      have hm : a ∈ J := h
      rw [e, Submodule.mem_bot] at hm
      exact ha hm
    have htop := ((isSimpleRing_iff_isTwoSided_imp (R := (Residue M))).mp
      inferInstance).2 J htwo |>.resolve_left hJ
    have h1 : (1 : Aₘ) ∈ J := htop ▸ Submodule.mem_top
    have h' : (1 : Aₘ) * 1 * b = 0 := h1 1
    simpa only [one_mul] using h'

theorem localized_rank_one [Nontrivial R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (n : ℕ) [Nontrivial (Layer M n)] :
    letI : Module Qₘᵐᵒᵖ W[n] := localizedRightModule M hsemi n
    Nonempty (Qₘ ≃ₗ[Qₘ] W[n]) ∧ Nonempty (Qₘᵐᵒᵖ ≃ₗ[Qₘᵐᵒᵖ] W[n]) := by
  have : IsSemisimpleRing Qₘ := GoldieQuotient.isSemisimpleRing hsemi
  have : IsSimpleRing Qₘ := localized_isSimpleRing M
  let := localizedRightModule M hsemi n
  have hcomm : SMulCommClass Qₘ Qₘᵐᵒᵖ W[n] := localizedRightModule_comm M hsemi n
  have : SMulCommClass Qₘᵐᵒᵖ Qₘ W[n] := ⟨fun a b x => (hcomm.smul_comm b a x).symm⟩
  have : Nontrivial W[n] := (num_injective M hsemi n).nontrivial
  have hact := localized_right_smul_num M hsemi n
  have : Module.Finite Qₘᵐᵒᵖ W[n] := (FPFOreBimodule.span_right_numerator hact).2
  have left := equiv_regular_of_no_pair
    (FPFSimpleBimoduleRank.exists_pi_equiv_regular (R := Qₘ) (X := W[n]))
    (localized_left_no_pair M hsemi hsep hproj n)
  let : Module Qₘᵐᵒᵖᵐᵒᵖ W[n] := Module.compHom W[n] (RingEquiv.opOp Qₘ).symm.toRingHom
  have : SMulCommClass Qₘᵐᵒᵖᵐᵒᵖ Qₘᵐᵒᵖ W[n] :=
    ⟨fun a b x => hcomm.smul_comm ((RingEquiv.opOp Qₘ).symm a) b x⟩
  exact ⟨left, equiv_regular_of_no_pair
    (FPFSimpleBimoduleRank.exists_pi_equiv_regular (R := Qₘᵐᵒᵖ) (X := W[n]))
    (localized_right_no_pair M hsemi hsep hproj n)⟩

private theorem eq_top_of_bimodule_submodule {D X : Type u} [Ring D] [IsSimpleRing D]
    [IsArtinianRing D] [AddCommGroup X] [Module D X] [Module Dᵐᵒᵖ X]
    [SMulCommClass D Dᵐᵒᵖ X] (f : D ≃ₗ[D] X) (g : Dᵐᵒᵖ ≃ₗ[Dᵐᵒᵖ] X)
    (U : Submodule D X) (hU : U ≠ ⊥)
    (hstable : ∀ (b : Dᵐᵒᵖ) {x : X}, x ∈ U → b • x ∈ U) : U = ⊤ := by
  let x := f 1
  let t := f.symm (g 1)
  have hf (a : D) : f a = a • x := by
    dsimp [x]
    rw [← map_smul, smul_eq_mul, mul_one]
  have hg (b : Dᵐᵒᵖ) : g b = b • g 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have ht : g 1 = t • x := by rw [← hf, LinearEquiv.apply_symm_apply]
  have hs (b : Dᵐᵒᵖ) : f.symm (g b) = t * f.symm (b • x) := by
    rw [hg, ht, ← smul_comm, map_smul, smul_eq_mul]
  have hright : Function.Surjective fun b : Dᵐᵒᵖ => f.symm (b • x) := by
    obtain ⟨b, hb⟩ := g.surjective x
    have he := hs b
    rw [hb, show f.symm x = 1 from f.symm_apply_apply 1] at he
    obtain ⟨v, hv⟩ := IsUnit.of_mul_eq_one _ he.symm
    intro a
    obtain ⟨b, hb⟩ := (f.symm.surjective.comp g.surjective) ((v : D) * a)
    use b
    apply v.isUnit.mul_left_cancel
    change (v : D) * f.symm (b • x) = (v : D) * a
    change f.symm (g b) = (v : D) * a at hb
    rw [hv, ← hs, hb, hv]
  let I : Ideal D := U.comap f.toLinearMap
  have hI : I.IsTwoSided := ⟨fun {a} c ha => by
    change f a ∈ U at ha
    change f (a * c) ∈ U
    obtain ⟨b, hb⟩ := hright c
    have he : b • x = f c := f.symm.injective (hb.trans (f.symm_apply_apply c).symm)
    have e : f (a * c) = b • f a := by
      rw [hf (a * c), mul_smul, ← hf c, ← he, smul_comm, ← hf a]
    exact e.symm ▸ hstable b ha⟩
  have hIne : I ≠ ⊥ := by
    intro he
    apply hU
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨a, rfl⟩ := f.surjective y
    have ha : a ∈ I := hy
    rw [he, Submodule.mem_bot] at ha
    rw [ha, map_zero]
  have htop := ((isSimpleRing_iff_isTwoSided_imp (R := D)).mp inferInstance).2 I hI
    |>.resolve_left hIne
  exact Submodule.eq_top_iff'.mpr fun y => by
    obtain ⟨a, rfl⟩ := f.surjective y
    exact show a ∈ I by rw [htop]; exact Submodule.mem_top

private def quotientRightAction {D X : Type u} [Ring D] [AddCommGroup X]
    [Module D X] [Module Dᵐᵒᵖ X] [SMulCommClass D Dᵐᵒᵖ X]
    (U : Submodule D X) (hU : ∀ (b : Dᵐᵒᵖ) {x : X}, x ∈ U → b • x ∈ U) :
    Dᵐᵒᵖ →+* Module.End D (X ⧸ U) where
  toFun b := U.mapQ U (FPFOreBimodule.scalarMap b) fun _ => hU b
  map_one' := LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    change U.mkQ ((1 : Dᵐᵒᵖ) • x) = U.mkQ x
    rw [one_smul]
  map_zero' := LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    change U.mkQ ((0 : Dᵐᵒᵖ) • x) = 0
    rw [zero_smul, map_zero]
  map_add' b c := LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    change U.mkQ ((b + c) • x) = U.mkQ (b • x) + U.mkQ (c • x)
    rw [add_smul, map_add]
  map_mul' b c := LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    change U.mkQ ((b * c) • x) = U.mkQ (b • (c • x))
    rw [mul_smul]

include hsemi in
private theorem eq_top_of_layer_submodule [Nontrivial R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (n : ℕ) [Nontrivial (Layer M n)] (U : Submodule Aₘ (Layer M n)) (hU : U ≠ ⊥)
    (hstable : ∀ (b : Aₘᵐᵒᵖ) {x : Layer M n}, x ∈ U → b • x ∈ U) : U = ⊤ := by
  have : IsSemisimpleRing Qₘ := GoldieQuotient.isSemisimpleRing hsemi
  let := localizedRightModule M hsemi n
  have : SMulCommClass Qₘ Qₘᵐᵒᵖ W[n] := localizedRightModule_comm M hsemi n
  have : IsSimpleRing Qₘ := localized_isSimpleRing M
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := localized_rank_one M hsemi hsep hproj n
  let V := Submodule.span Qₘ (num[n] '' (U : Set (Layer M n)))
  have hV : V ≠ ⊥ := by
    intro h
    apply hU
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : num[n] x ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at h0
    exact num_injective M hsemi n (h0.trans (map_zero (num[n])).symm)
  have hact := localized_right_smul_num M hsemi n
  have hVstable (a : Aₘ) {z : W[n]} (hz : z ∈ V) : op (ι a) • z ∈ V := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hact]
      exact Submodule.subset_span ⟨_, hstable _ hy, rfl⟩
    | zero => rw [smul_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact V.add_mem hx hy
    | smul b x _ hx => rw [← smul_comm]; exact V.smul_mem b hx
  have hVtop : V = ⊤ := by
    apply eq_top_of_bimodule_submodule f g V hV
    intro b z hz
    obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq b.unop
    have : SMulCommClass Qₘᵐᵒᵖ Qₘ W[n] := SMulCommClass.symm _ _ _
    let F : V →ₗ[Qₘ] V :=
      { toFun x := ⟨op (ι (s : Aₘ)) • (x : W[n]), hVstable _ x.property⟩
        map_add' x y := Subtype.ext (smul_add _ _ _)
        map_smul' c x := Subtype.ext (smul_comm _ _ _) }
    have hu : IsUnit (op (ι (s : Aₘ))) := (GoldieQuotient.isUnit_ι s).op
    have hinj : Function.Injective F := fun x y e =>
      Subtype.ext (hu.smul_left_cancel.mp (congrArg Subtype.val e))
    obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism F hinj ⟨z, hz⟩
    rw [← show op (ι (s : Aₘ)) • (x : W[n]) = z from congrArg Subtype.val hx, ← mul_smul]
    have hba : b * op (ι (s : Aₘ)) = op (ι a) := by
      apply unop_injective
      exact hs
    rw [hba]
    exact hVstable a x.property
  let Z := (Layer M n) ⧸ U
  let : Module Aₘᵐᵒᵖ Z := Module.compHom Z (quotientRightAction U hstable)
  have hzm (b : Aₘᵐᵒᵖ) (x : Layer M n) : b • U.mkQ x = U.mkQ (b • x) := rfl
  have hcomm : SMulCommClass Aₘ Aₘᵐᵒᵖ Z := ⟨fun a b z => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    rw [hzm, ← map_smul, ← map_smul, hzm, smul_comm]⟩
  let D := OreLocalization (nonZeroDivisors Aₘ) Z
  let q : W[n] →ₗ[Qₘ] D := FPFOreBimodule.map U.mkQ
  have hzero : V ≤ LinearMap.ker q := Submodule.span_le.mpr fun _ ⟨z, hz, h⟩ => by
    rw [← h]
    apply LinearMap.mem_ker.mpr
    change q (z /ₒ (1 : nonZeroDivisors Aₘ)) = 0
    rw [show q (z /ₒ (1 : nonZeroDivisors Aₘ)) = U.mkQ z /ₒ (1 : nonZeroDivisors Aₘ) from rfl,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hz, zero_oreDiv]
  have hzinj (s : nonZeroDivisors Aₘ) : Function.Injective fun z : Z => (s : Aₘ) • z := by
    let : Module Aₘᵐᵒᵖᵐᵒᵖ Z := Module.compHom Z (RingEquiv.opOp Aₘ).symm.toRingHom
    have : SMulCommClass Aₘᵐᵒᵖ Aₘᵐᵒᵖᵐᵒᵖ Z :=
      ⟨fun a b z => (hcomm.smul_comm ((RingEquiv.opOp Aₘ).symm b) a z).symm⟩
    have : IsNoetherian Aₘᵐᵒᵖ Z := isNoetherian_of_surjective
      ({ toFun := U.mkQ, map_add' := map_add U.mkQ, map_smul' := fun b z => (hzm b z).symm }
        : Layer M n →ₗ[Aₘᵐᵒᵖ] Z) (LinearMap.range_eq_top.mpr U.mkQ_surjective)
    intro x y h
    apply sub_eq_zero.mp
    refine FPFBimoduleRegular.eq_zero_of_right_smul (nonZeroDivisors Aₘᵐᵒᵖ)
      zero_notMem_nonZeroDivisors
      (fun r a ha => by
        obtain ⟨t, b, he⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemi r.unop
          ⟨a.unop, DartLean.unop_mem_nonZeroDivisors ha⟩
        exact ⟨op (t : Aₘ), DartLean.op_mem_nonZeroDivisors t.property, op b,
          congrArg op he⟩) (DartLean.op_mem_nonZeroDivisors s.property) ?_
    exact smul_sub _ _ _ |>.trans (sub_eq_zero.mpr h)
  apply Submodule.eq_top_iff'.mpr
  intro z
  have hz : num[n] z ∈ V := by rw [hVtop]; exact Submodule.mem_top
  have he := LinearMap.mem_ker.mp (hzero hz)
  change U.mkQ z /ₒ (1 : nonZeroDivisors Aₘ) = 0 at he
  have e := FPFOreBimodule.numerator_injective hzinj
    (he.trans (zero_oreDiv (1 : nonZeroDivisors Aₘ)).symm)
  exact (Submodule.Quotient.mk_eq_zero U).mp e

include hsemi in
theorem initial_simple_and_right_regular_basis [Nontrivial R]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (hnontriv : ∀ n, Nontrivial (Layer M n)) :
    (∀ (J : Ideal R), J.IsTwoSided → ∀ n,
      J ≤ M ^ n → ¬ J ≤ M ^ (n + 1) → M ^ n ≤ J ⊔ M ^ (n + 1)) ∧
    (∀ n, ∃ x : Layer M n, ∀ b : (Residue M)ᵐᵒᵖ, b • x = 0 → b = 0) := by
  constructor
  · intro J hJ n hle hnext
    let : J.IsTwoSided := hJ
    have : Nontrivial (Layer M n) := hnontriv n
    let U : Submodule Aₘ (Layer M n) :=
      { carrier := {z | ∃ x : (M ^ n : Ideal R), (x : R) ∈ J ∧ mk M n x = z}
        zero_mem' := ⟨0, J.zero_mem, map_zero _⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, J.add_mem hx hy, map_add _ _ _⟩
        smul_mem' := by
          rintro a _ ⟨x, hx, rfl⟩
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) a
          rw [residue_smul_eq M n, ← map_smul]
          exact ⟨r • x, J.smul_mem r hx, rfl⟩ }
    have hU : U ≠ ⊥ := by
      intro h
      obtain ⟨x, hxJ, hxM⟩ := IsConcreteLE.not_le_iff_exists.mp hnext
      have e : mk M n ⟨x, hle hxJ⟩ ∈ U := ⟨_, hxJ, rfl⟩
      rw [h, Submodule.mem_bot, mk_eq_zero_iff] at e
      exact hxM e
    have hstable (b : Aₘᵐᵒᵖ) {z : Layer M n} (hz : z ∈ U) : b • z ∈ U := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := M) b.unop
      obtain ⟨x, hx, he⟩ := hz
      have hb : op (Ideal.Quotient.mk M r) = b := (congrArg op hr).trans (op_unop _)
      let y : (M ^ n : Ideal R) := ⟨(x : R) * r, (M ^ n : Ideal R).mul_mem_right r x.property⟩
      refine ⟨y, J.mul_mem_right r hx, ?_⟩
      rw [← he, ← hb, residue_op_smul_mk]
    have htop := eq_top_of_layer_submodule M hsemi hsep hproj n U hU hstable
    intro x hx
    have hmem : mk M n ⟨x, hx⟩ ∈ U := by rw [htop]; exact Submodule.mem_top
    obtain ⟨y, hyJ, hey⟩ := hmem
    have e := (mk_eq_mk_iff M n).mp hey
    exact Submodule.mem_sup.mpr ⟨y, hyJ, x - y, by
      rw [← neg_sub]
      exact (M ^ (n + 1) : Ideal R).neg_mem e, by abel⟩
  · intro n
    have : Nontrivial (Layer M n) := hnontriv n
    have : IsSemisimpleRing Qₘ := GoldieQuotient.isSemisimpleRing hsemi
    let : Module Qₘᵐᵒᵖ W[n] := localizedRightModule M hsemi n
    have : SMulCommClass Qₘ Qₘᵐᵒᵖ W[n] := localizedRightModule_comm M hsemi n
    obtain ⟨_, ⟨g⟩⟩ := localized_rank_one M hsemi hsep hproj n
    have hact := localized_right_smul_num M hsemi n
    obtain ⟨hspan, _⟩ := FPFOreBimodule.span_right_numerator hact
    obtain ⟨s, hs, x, hx⟩ := FPFOreBimodule.exists_rightDenominator_of_span
      (fun a _ hs => FPFNoetherianPrime.exists_right_ore hsemi a hs) hact hspan (g 1)
    refine ⟨x, fun b hb => ?_⟩
    have he : op (ι b.unop) • num[n] x = 0 := by rw [hact, op_unop, hb, map_zero]
    rw [← hx, ← mul_smul, ← map_smul, smul_eq_mul, mul_one, ← map_zero g] at he
    have hb' := ((GoldieQuotient.isUnit_ι ⟨s, hs⟩).op).mul_left_eq_zero.mp (g.injective he)
    exact unop_injective (GoldieQuotient.ι_injective (by
      simpa only [unop_op, unop_zero, map_zero] using congrArg unop hb'))

include hsemi in
theorem rank_one_of_artinian_residue [Nontrivial R] [IsSemisimpleRing (Residue M)]
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hproj : ∀ n : ℕ, Module.Projective R (M ^ n : Ideal R))
    (hnontriv : ∀ n, Nontrivial (Layer M n)) :
    (∀ n, Nonempty (Layer M n ≃ₗ[Residue M] Residue M)) ∧
    (∀ n, Nonempty (Layer M n ≃ₗ[(Residue M)ᵐᵒᵖ] (Residue M)ᵐᵒᵖ)) := by
  have hι : Function.Surjective (ι) := by
    intro x
    obtain ⟨r, s, he⟩ := GoldieQuotient.exists_mul_eq x
    obtain ⟨u, hu⟩ := IsArtinianRing.isUnit_of_mem_nonZeroDivisors s.property
    refine ⟨(↑u⁻¹ : Aₘ) * r, (GoldieQuotient.isUnit_ι s).mul_left_cancel ?_⟩
    rw [← map_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul, hu, he]
  constructor
  · intro n
    have : Nontrivial (Layer M n) := hnontriv n
    have : SMulCommClass Aₘᵐᵒᵖ Aₘ (Layer M n) := SMulCommClass.symm _ _ _
    obtain ⟨e⟩ := equiv_regular_of_no_pair
      (FPFSimpleBimoduleRank.exists_pi_equiv_regular (R := Aₘ) (X := Layer M n)) (by
        intro x y h
        apply localized_left_no_pair M hsemi hsep hproj n (num[n] x) (num[n] y)
        rintro a b hab
        obtain ⟨a', rfl⟩ := hι a
        obtain ⟨b', rfl⟩ := hι b
        rw [← LinearMap.map_smulₛₗ, ← LinearMap.map_smulₛₗ, ← map_add,
          ← map_zero (num[n])] at hab
        obtain ⟨ha, hb⟩ := h _ _ (num_injective M hsemi n hab)
        rw [ha, hb, map_zero]
        exact ⟨rfl, rfl⟩)
    exact ⟨e.symm⟩
  · intro n
    have : Nontrivial (Layer M n) := hnontriv n
    let : Module Aₘᵐᵒᵖᵐᵒᵖ (Layer M n) :=
      Module.compHom (Layer M n) (RingEquiv.opOp Aₘ).symm.toRingHom
    have : SMulCommClass Aₘᵐᵒᵖᵐᵒᵖ Aₘᵐᵒᵖ (Layer M n) :=
      ⟨fun a b x => smul_comm ((RingEquiv.opOp Aₘ).symm a) b x⟩
    obtain ⟨e⟩ := equiv_regular_of_no_pair
      (FPFSimpleBimoduleRank.exists_pi_equiv_regular (R := Aₘᵐᵒᵖ) (X := Layer M n)) (by
        intro x y h
        obtain ⟨u, rfl⟩ := mk_surjective M n x
        obtain ⟨v, rfl⟩ := mk_surjective M n y
        exact not_rightIndependent M hsep hproj u v fun a b he =>
          ⟨op_injective (h _ _ he).1, op_injective (h _ _ he).2⟩)
    exact ⟨e.symm⟩

end Localized

end DartLean.FPFAdicLayers

/-! ## Leading parameters in separated ideal filtrations -/


namespace DartLean.FPFAdicLayers

open MulOpposite
open FPFAdicLeading

variable {R : Type*} [Ring R] (M : Ideal R) [M.IsTwoSided]
variable {x : R} (hx : x ∈ M)

private def leftGradeMul (n : ℕ) : Layer M n →ₗ[(Residue M)ᵐᵒᵖ] Layer M (n + 1) where
  toFun z := Quotient.liftOn' z
    (fun y : (M ^ n : Ideal R) =>
      mk M (n + 1) ⟨x * (y : R), by
        simpa only [Nat.add_comm] using mul_mem_pow_add M (i := 1)
          (by simpa only [Submodule.pow_one] using hx) y.property⟩)
    (by
      intro a b he
      have hab : (a : R) - b ∈ M ^ (n + 1) := (mk_eq_mk_iff M n).mp (Quotient.sound' he)
      apply (mk_eq_mk_iff M (n + 1)).mpr
      change x * (a : R) - x * (b : R) ∈ M ^ (n + 1 + 1)
      rw [← mul_sub]
      simpa only [Nat.add_comm] using mul_mem_pow_add M (i := 1)
        (by simpa only [Submodule.pow_one] using hx) hab)
  map_add' a b := by
    obtain ⟨u, rfl⟩ := mk_surjective M n a
    obtain ⟨v, rfl⟩ := mk_surjective M n b
    rw [← map_add]
    change mk M (n + 1) _ = mk M (n + 1) _ + mk M (n + 1) _
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp only [Submodule.coe_add, mul_add])
  map_smul' a b := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := M) a.unop
    have ha : a = op (Ideal.Quotient.mk M r) := by rw [hr, op_unop]
    subst a
    obtain ⟨y, rfl⟩ := mk_surjective M n b
    rw [residue_op_smul_mk]
    change mk M (n + 1) _ = op (Ideal.Quotient.mk M r) • mk M (n + 1) _
    rw [residue_op_smul_mk]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _).symm

private def rightGradeMul (n : ℕ) : Layer M n →ₗ[Residue M] Layer M (n + 1) where
  toFun z := Quotient.liftOn' z
    (fun y : (M ^ n : Ideal R) =>
      mk M (n + 1) ⟨(y : R) * x, mul_mem_pow_add M y.property
        (by simpa only [Submodule.pow_one] using hx)⟩)
    (by
      intro a b he
      have hab : (a : R) - b ∈ M ^ (n + 1) := (mk_eq_mk_iff M n).mp (Quotient.sound' he)
      apply (mk_eq_mk_iff M (n + 1)).mpr
      change (a : R) * x - (b : R) * x ∈ M ^ (n + 1 + 1)
      rw [← sub_mul]
      exact mul_mem_pow_add M hab (by simpa only [Submodule.pow_one] using hx))
  map_add' a b := by
    obtain ⟨u, rfl⟩ := mk_surjective M n a
    obtain ⟨v, rfl⟩ := mk_surjective M n b
    rw [← map_add]
    change mk M (n + 1) _ = mk M (n + 1) _ + mk M (n + 1) _
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp only [Submodule.coe_add, add_mul])
  map_smul' a b := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) a
    obtain ⟨y, rfl⟩ := mk_surjective M n b
    rw [residue_smul_mk]
    change mk M (n + 1) _ = Ideal.Quotient.mk M r • mk M (n + 1) _
    rw [residue_smul_mk]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _)

private theorem leftLeadFromGen
    (hgen : ∀ a ∈ M, ∃ b : R, a - x * b ∈ M ^ 2)
    (n : ℕ) {a : R} (ha : a ∈ M ^ (n + 1)) :
    ∃ b ∈ M ^ n, a - x * b ∈ M ^ (n + 1 + 1) := by
  rw [Ideal.IsTwoSided.pow_succ] at ha
  refine Submodule.mul_induction_on ha (fun y hy z hz => ?_) (fun a b ha hb => ?_)
  · obtain ⟨r, hr⟩ := hgen y hy
    refine ⟨r * z, (M ^ n).mul_mem_left _ hz, ?_⟩
    rw [← mul_assoc, ← sub_mul]
    convert mul_mem_pow_add M hr hz using 2
    omega
  · obtain ⟨r, hr, her⟩ := ha
    obtain ⟨s, hs, hes⟩ := hb
    refine ⟨r + s, (M ^ n).add_mem hr hs, ?_⟩
    rw [mul_add, add_sub_add_comm]
    exact (M ^ (n + 1 + 1)).add_mem her hes

private theorem rightLeadFromGen
    (hgen : ∀ a ∈ M, ∃ b : R, a - b * x ∈ M ^ 2)
    (n : ℕ) {a : R} (ha : a ∈ M ^ (n + 1)) :
    ∃ b ∈ M ^ n, a - b * x ∈ M ^ (n + 1 + 1) := by
  rw [Submodule.pow_succ] at ha
  refine Submodule.mul_induction_on ha (fun y hy z hz => ?_) (fun a b ha hb => ?_)
  · obtain ⟨r, hr⟩ := hgen z hz
    refine ⟨y * r, (M ^ n).mul_mem_right _ hy, ?_⟩
    rw [mul_assoc, ← mul_sub]
    simpa only [Nat.add_assoc] using mul_mem_pow_add M hy hr
  · obtain ⟨r, hr, her⟩ := ha
    obtain ⟨s, hs, hes⟩ := hb
    refine ⟨r + s, (M ^ n).add_mem hr hs, ?_⟩
    rw [add_mul, add_sub_add_comm]
    exact (M ^ (n + 1 + 1)).add_mem her hes

include hx in
/-- A common leading generator in degree one yields a good parameter when
every adic layer is free of rank one on each side. -/
theorem good_of_rank_one [IsNoetherianRing (Residue M)] [IsNoetherianRing (Residue M)ᵐᵒᵖ]
    (hl : ∀ n, Nonempty (Layer M n ≃ₗ[Residue M] Residue M))
    (hr : ∀ n, Nonempty (Layer M n ≃ₗ[(Residue M)ᵐᵒᵖ] (Residue M)ᵐᵒᵖ))
    (hlgen : ∀ a ∈ M, ∃ b : R, a - x * b ∈ M ^ 2)
    (hrgen : ∀ a ∈ M, ∃ b : R, a - b * x ∈ M ^ 2) : Good M 1 x := by
  have hlLead := leftLeadFromGen M hlgen
  have hrLead := rightLeadFromGen M hrgen
  have hlsurj (n : ℕ) : Function.Surjective (leftGradeMul M hx n) := by
    intro z
    obtain ⟨a, rfl⟩ := mk_surjective M (n + 1) z
    obtain ⟨b, hb, he⟩ := hlLead n a.property
    refine ⟨mk M n ⟨b, hb⟩, ?_⟩
    symm
    exact (mk_eq_mk_iff M (n + 1)).mpr he
  have hrsurj (n : ℕ) : Function.Surjective (rightGradeMul M hx n) := by
    intro z
    obtain ⟨a, rfl⟩ := mk_surjective M (n + 1) z
    obtain ⟨b, hb, he⟩ := hrLead n a.property
    refine ⟨mk M n ⟨b, hb⟩, ?_⟩
    symm
    exact (mk_eq_mk_iff M (n + 1)).mpr he
  have hlinj (n : ℕ) : Function.Injective (leftGradeMul M hx n) := by
    have : IsNoetherian (Residue M)ᵐᵒᵖ (Layer M (n + 1)) :=
      isNoetherian_of_injective _ (hr (n + 1)).some.injective
    exact IsNoetherian.injective_of_surjective_of_injective
      ((hr n).some.trans (hr (n + 1)).some.symm).toLinearMap _
      ((hr n).some.trans (hr (n + 1)).some.symm).injective (hlsurj n)
  have hrinj (n : ℕ) : Function.Injective (rightGradeMul M hx n) := by
    have : IsNoetherian (Residue M) (Layer M (n + 1)) :=
      isNoetherian_of_injective _ (hl (n + 1)).some.injective
    exact IsNoetherian.injective_of_surjective_of_injective
      ((hl n).some.trans (hl (n + 1)).some.symm).toLinearMap _
      ((hl n).some.trans (hl (n + 1)).some.symm).injective (hrsurj n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a
    rw [Nat.add_comm 1 n]
    constructor
    · induction n with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n ih =>
        intro ha
        have ha0 := ih (Ideal.pow_le_pow_right (by omega) ha)
        apply (mk_eq_zero_iff M n (x := ⟨a, ha0⟩)).mp (hlinj n ?_)
        rw [map_zero]
        exact (mk_eq_zero_iff M (n + 1)).mpr ha
    · exact mul_mem_pow_add M (by simpa only [Submodule.pow_one] using hx)
        |> fun h hb => Nat.add_comm 1 n ▸ h hb
  · intro n a
    rw [Nat.add_comm 1 n]
    constructor
    · induction n with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n ih =>
        intro ha
        have ha0 := ih (Ideal.pow_le_pow_right (by omega) ha)
        apply (mk_eq_zero_iff M n (x := ⟨a, ha0⟩)).mp (hrinj n ?_)
        rw [map_zero]
        exact (mk_eq_zero_iff M (n + 1)).mpr ha
    · exact fun ha => mul_mem_pow_add M ha (by simpa only [Submodule.pow_one] using hx)
  · simpa only [Nat.add_comm 1] using hlLead
  · simpa only [Nat.add_comm 1] using hrLead

/-- When the adic layers are rank one on either side, a right generator in degree one
is also a left generator. Its lift is a good leading parameter. -/
theorem exists_good_of_rank_one [IsNoetherianRing (Residue M)]
    [IsNoetherianRing (Residue M)ᵐᵒᵖ]
    (hl : ∀ n, Nonempty (Layer M n ≃ₗ[Residue M] Residue M))
    (hr : ∀ n, Nonempty (Layer M n ≃ₗ[(Residue M)ᵐᵒᵖ] (Residue M)ᵐᵒᵖ)) :
    ∃ x : R, Good M 1 x := by
  let l := (hl 1).some
  let r := (hr 1).some
  let w := l.symm 1
  let v := r.symm 1
  have hv (z : Layer M 1) : r z • v = z := by
    apply r.injective
    simp [v, smul_eq_mul]
  have hw (z : Layer M 1) : l z • w = z := by
    apply l.injective
    simp [w, smul_eq_mul]
  let a := l v
  let t := r w
  let b := l (t • w)
  have hab : a * b = 1 := by
    change a • l (t • w) = 1
    rw [← map_smul, smul_comm, hw v, hv w]
    simp [w]
  have hba : b * a = 1 := by
    let f := LinearMap.mulRight (Residue M) b
    have hsurj : Function.Surjective f := fun y =>
      ⟨y * a, by change (y * a) * b = y; rw [mul_assoc, hab, mul_one]⟩
    apply IsNoetherian.injective_of_surjective_endomorphism f hsurj
    change (b * a) * b = 1 * b
    rw [mul_assoc, hab, mul_one, one_mul]
  have hlv (z : Layer M 1) : ∃ c : Residue M, c • v = z := by
    refine ⟨l z * b, ?_⟩
    calc
      _ = (l z * b) • (a • w) := by rw [show a • w = v from hw v]
      _ = z := by rw [← mul_smul, mul_assoc, hba, mul_one, hw]
  obtain ⟨x, hx⟩ := mk_surjective M 1 v
  have hxM : (x : R) ∈ M := by simpa only [Submodule.pow_one] using x.property
  refine ⟨x, good_of_rank_one M hxM hl hr ?_ ?_⟩
  · intro y hy
    let y' : (M ^ 1 : Ideal R) := ⟨y, by simpa only [Submodule.pow_one] using hy⟩
    let z := mk M 1 y'
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := M) (r z).unop
    refine ⟨b, ?_⟩
    have he := (hv z).symm
    have hbr : op (Ideal.Quotient.mk M b) = r z := by rw [hb, op_unop]
    rw [← hbr, ← hx, residue_op_smul_mk] at he
    exact (mk_eq_mk_iff M 1).mp he
  · intro y hy
    let y' : (M ^ 1 : Ideal R) := ⟨y, by simpa only [Submodule.pow_one] using hy⟩
    let z := mk M 1 y'
    obtain ⟨c, hc⟩ := hlv z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) c
    refine ⟨b, ?_⟩
    rw [← hx, residue_smul_mk] at hc
    exact (mk_eq_mk_iff M 1).mp hc.symm

end DartLean.FPFAdicLayers

/-! ## Artinian residue from boundedness and simple leading layers -/


namespace DartLean.FPFAdicLayers

open MulOpposite OreLocalization FPFAdicLeading

section UnitTest

variable {A X : Type*} [Ring A] [AddCommGroup X] [Module A X]
variable [IsNoetherian A X] [OreSet (nonZeroDivisors A)]

/-- A regular scalar that acts surjectively on a Noetherian module with a faithful
cyclic submodule is a unit. The successive preimages of its generator give an
ascending chain of cyclic submodules. -/
theorem isUnit_of_smul_surjective {a : A} (ha : a ∈ nonZeroDivisors A)
    (hsurj : Function.Surjective (fun x : X => a • x))
    (x : X) (hx : ∀ b : A, b • x = 0 → b = 0) : IsUnit a := by
  classical
  let pre (y : X) := (hsurj y).choose
  let w : ℕ → X := fun n => n.rec x fun _ y => pre y
  have hw (n : ℕ) : a • w (n + 1) = w n := (hsurj (w n)).choose_spec
  have hfaith (n : ℕ) (b : A) (hb : b • w n = 0) : b = 0 := by
    induction n generalizing b with
    | zero => exact hx b hb
    | succ n ih =>
      obtain ⟨c, s, he⟩ := OreLocalization.oreCondition b ⟨a, ha⟩
      have h0 : c • w n = 0 := by
        rw [← hw n, ← mul_smul, ← he, mul_smul, hb, smul_zero]
      have hc := ih c h0
      rw [hc, zero_mul] at he
      exact (mem_nonZeroDivisors_iff.mp s.property).1 _ he
  let L : ℕ → Submodule A X := fun n => Submodule.span A {w n}
  have hmono : Monotone L := monotone_nat_of_le_succ fun n => by
    apply Submodule.span_le.mpr
    intro y hy
    obtain rfl : y = w n := hy
    rw [← hw n]
    exact (L (n + 1)).smul_mem a (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨L, hmono⟩
  have hm : w (n + 1) ∈ L n := by
    have he : L (n + 1) = L n := (hn (n + 1) (by omega)).symm
    rw [← he]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm
  have hba : b * a = 1 := by
    apply sub_eq_zero.mp
    apply hfaith (n + 1)
    rw [sub_smul, mul_smul, hw n, hb, one_smul, sub_self]
  have hab : a * b = 1 := by
    apply sub_eq_zero.mp
    exact (mem_nonZeroDivisors_iff.mp ha).2 _ (by rw [sub_mul, mul_assoc, hba, mul_one, one_mul, sub_self])
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

end UnitTest

section ResidueTest


variable {R : Type u} [Ring R] (M : Ideal R) [M.IsTwoSided]

/-- Separated powers of an ideal containing a regular element have nonzero layers. -/
theorem nontrivial_layer [Nontrivial R] (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    {c : R} (hc : c ∈ M) (hcReg : c ∈ nonZeroDivisors R) (n : ℕ) :
    Nontrivial (Layer M n) := by
  have hstrict : ¬ M ^ n ≤ M ^ (n + 1) := by
    intro hle
    have he : M ^ n = M ^ (n + 1) :=
      le_antisymm hle (Ideal.pow_le_pow_right (Nat.le_succ n))
    have htail (j : ℕ) : M ^ (n + j) = M ^ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, Ideal.IsTwoSided.pow_succ, ih, ← Ideal.IsTwoSided.pow_succ, ← he]
    have hall (k : ℕ) : M ^ n ≤ M ^ k := by
      rcases le_total k n with h | h
      · exact Ideal.pow_le_pow_right h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        exact (htail j) ▸ le_rfl
    have hbot : M ^ n ≤ (⊥ : Ideal R) := hsep ▸ le_iInf hall
    have hm := hbot (Ideal.pow_mem_pow hc n)
    rw [Submodule.mem_bot] at hm
    exact nonZeroDivisors.ne_zero (pow_mem hcReg n) hm
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ M ^ n, a ∉ M ^ (n + 1) := by
    by_contra! h
    exact hstrict h
  exact ⟨mk M n ⟨a, ha⟩, 0, fun h => hne ((mk_eq_zero_iff M n).mp h)⟩

/-- A multiplication that is injective on every leading layer preserves filtration
membership. This is stated on the right for the left-boundedness argument. -/
theorem mem_pow_of_mul_right_mem_pow (hsep : (⨅ n : ℕ, M ^ n) = ⊥) {c : R}
    (ht : ∀ n (x : Layer M n), op (Ideal.Quotient.mk M c) • x = 0 → x = 0)
    {r : R} {n : ℕ} (hr : r * c ∈ M ^ n) : r ∈ M ^ n := by
  by_contra hn
  have hr0 : r ≠ 0 := fun e => hn (e ▸ (M ^ n : Ideal R).zero_mem)
  obtain ⟨i, hi, _, hi'⟩ := exists_pair_degree M hsep (a := r) (b := 0) (Or.inl hr0)
  have hne : r ∉ M ^ (i + 1) := hi'.resolve_right (fun h => h (M ^ (i + 1) : Ideal R).zero_mem)
  have hil : i < n := lt_of_not_ge fun hh => hn (Ideal.pow_le_pow_right hh hi)
  have hr' : r * c ∈ M ^ (i + 1) := Ideal.pow_le_pow_right (Nat.succ_le_of_lt hil) hr
  let x : (M ^ i : Ideal R) := ⟨r, hi⟩
  have h0 : op (Ideal.Quotient.mk M c) • mk M i x = 0 := by
    rw [residue_op_smul_mk, mk_eq_zero_iff]
    exact hr'
  exact hne ((mk_eq_zero_iff M i).mp (ht i _ h0))

/-- Its left-handed counterpart is used to lift regular elements of the residue. -/
theorem mem_pow_of_mul_left_mem_pow (hsep : (⨅ n : ℕ, M ^ n) = ⊥) {c : R}
    (ht : ∀ n (x : Layer M n), Ideal.Quotient.mk M c • x = 0 → x = 0)
    {r : R} {n : ℕ} (hr : c * r ∈ M ^ n) : r ∈ M ^ n := by
  by_contra hn
  have hr0 : r ≠ 0 := fun e => hn (e ▸ (M ^ n : Ideal R).zero_mem)
  obtain ⟨i, hi, _, hi'⟩ := exists_pair_degree M hsep (a := r) (b := 0) (Or.inl hr0)
  have hne : r ∉ M ^ (i + 1) := hi'.resolve_right (fun h => h (M ^ (i + 1) : Ideal R).zero_mem)
  have hil : i < n := lt_of_not_ge fun hh => hn (Ideal.pow_le_pow_right hh hi)
  have hr' : c * r ∈ M ^ (i + 1) := Ideal.pow_le_pow_right (Nat.succ_le_of_lt hil) hr
  let x : (M ^ i : Ideal R) := ⟨r, hi⟩
  have h0 : Ideal.Quotient.mk M c • mk M i x = 0 := by
    rw [residue_smul_mk, mk_eq_zero_iff]
    exact hr'
  exact hne ((mk_eq_zero_iff M i).mp (ht i _ h0))

/-- A unit in the residue has an invertible action on every leading layer. -/
theorem good_zero_of_isUnit (hsep : (⨅ n : ℕ, M ^ n) = ⊥) {c : R}
    (hc : IsUnit (Ideal.Quotient.mk M c)) : Good M 0 c := by
  have hco : IsUnit (op (Ideal.Quotient.mk M c)) := isUnit_op.mpr hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a
    rw [zero_add]
    exact ⟨mem_pow_of_mul_left_mem_pow M hsep (fun _ _ => hc.smul_eq_zero.mp),
      (M ^ n : Ideal R).mul_mem_left c⟩
  · intro n a
    rw [zero_add]
    exact ⟨mem_pow_of_mul_right_mem_pow M hsep (fun _ _ => hco.smul_eq_zero.mp),
      fun ha => (M ^ n : Ideal R).mul_mem_right c ha⟩
  · intro n a ha
    simp only [zero_add] at ha ⊢
    obtain ⟨y, hy⟩ := hc.smul_bijective.surjective (mk M n ⟨a, ha⟩)
    obtain ⟨b, rfl⟩ := mk_surjective M n y
    dsimp only at hy
    rw [residue_smul_mk] at hy
    exact ⟨b, b.property, (mk_eq_mk_iff M n).mp hy.symm⟩
  · intro n a ha
    simp only [zero_add] at ha ⊢
    obtain ⟨y, hy⟩ := hco.smul_bijective.surjective (mk M n ⟨a, ha⟩)
    obtain ⟨b, rfl⟩ := mk_surjective M n y
    dsimp only at hy
    rw [residue_op_smul_mk] at hy
    exact ⟨b, b.property, (mk_eq_mk_iff M n).mp hy.symm⟩

/-- Left boundedness and simple leading layers force the prime residue to be Artinian.
This uses no identification of the graded ring with a skew polynomial ring. -/
theorem isSemisimpleRing_residue_of_leftBounds [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] [IsNoetherianRing (Residue M)]
    [IsNoetherianRing (Residue M)ᵐᵒᵖ]
    [OreSet (nonZeroDivisors (Residue M)ᵐᵒᵖ)]
    (hsemi : ∀ a : Residue M, (∀ r : Residue M, a * r * a = 0) → a = 0)
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hl : ∀ n (c : Residue M), c ∈ nonZeroDivisors (Residue M) →
      ∀ x : Layer M n, c • x = 0 → x = 0)
    (hr : ∀ n (c : Residue M), c ∈ nonZeroDivisors (Residue M) →
      ∀ x : Layer M n, op c • x = 0 → x = 0)
    (hfull : ∀ (B : Ideal R), B.IsTwoSided → ∀ n,
      B ≤ M ^ n → ¬ B ≤ M ^ (n + 1) → M ^ n ≤ B ⊔ M ^ (n + 1))
    (hbase : ∀ n, ∃ x : Layer M n, ∀ b : (Residue M)ᵐᵒᵖ, b • x = 0 → b = 0)
    (hbound : ∀ c ∈ nonZeroDivisors R, ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧
      ∀ b ∈ B, ∃ r : R, r * c = b) : IsSemisimpleRing (Residue M) := by
  classical
  have hwf : WellFoundedGT (Ideal (Residue M)) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  apply Goldie.isSemisimpleRing_of_forall_isUnit hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance)
    (hasFiniteUniformDimension_of_wellFoundedGT hwf)
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) a
  have hright {n : ℕ} {r : R} := mem_pow_of_mul_right_mem_pow M hsep (fun n => hr n _ ha) (n := n) (r := r)
  have hleft {n : ℕ} {r : R} := mem_pow_of_mul_left_mem_pow M hsep (fun n => hl n _ ha) (n := n) (r := r)
  have hc : c ∈ nonZeroDivisors R := by
    apply mem_nonZeroDivisors_iff.mpr
    constructor
    · intro r he
      have hm : r ∈ ⨅ n : ℕ, M ^ n :=
        (Submodule.mem_iInf _).mpr fun n => hleft (he.symm ▸ (M ^ n : Ideal R).zero_mem)
      rwa [hsep, Submodule.mem_bot] at hm
    · intro r he
      have hm : r ∈ ⨅ n : ℕ, M ^ n :=
        (Submodule.mem_iInf _).mpr fun n => hright (he.symm ▸ (M ^ n : Ideal R).zero_mem)
      rwa [hsep, Submodule.mem_bot] at hm
  obtain ⟨B, hB, hB0, hb⟩ := hbound c hc
  have hex : ∃ n : ℕ, ¬ B ≤ M ^ n := by
    by_contra! h
    have hle := le_iInf h
    rw [hsep] at hle
    exact hB0 (le_antisymm hle bot_le)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.find hex = j + 1 := by
    cases he : Nat.find hex with
    | zero =>
      exfalso
      have h := Nat.find_spec hex
      rw [he, Submodule.pow_zero, Ideal.one_eq_top] at h
      exact h le_top
    | succ j => exact ⟨j, rfl⟩
  have hj' : B ≤ M ^ j := by
    by_contra hn
    have := Nat.find_min' hex hn
    omega
  have hjnext : ¬ B ≤ M ^ (j + 1) := hj ▸ Nat.find_spec hex
  have hF := hfull B hB j hj' hjnext
  have hsurj : Function.Surjective (fun x : Layer M j => op (Ideal.Quotient.mk M c) • x) := by
    intro z
    obtain ⟨u, rfl⟩ := mk_surjective M j z
    obtain ⟨b, hbB, d, hd, he⟩ := Submodule.mem_sup.mp (hF u.property)
    obtain ⟨r, hr⟩ := hb b hbB
    have hb' : b ∈ M ^ j := hj' hbB
    have hr' : r ∈ M ^ j := hright (hr.symm ▸ hb')
    refine ⟨mk M j ⟨r, hr'⟩, ?_⟩
    change op (Ideal.Quotient.mk M c) • mk M j ⟨r, hr'⟩ = mk M j u
    rw [residue_op_smul_mk, mk_eq_mk_iff]
    change r * c - (u : R) ∈ M ^ (j + 1)
    rw [hr, ← he, sub_add_cancel_left]
    exact (M ^ (j + 1) : Ideal R).neg_mem hd
  obtain ⟨x, hx⟩ := hbase j
  have hreg := DartLean.op_mem_nonZeroDivisors ha
  exact isUnit_unop.mpr (isUnit_of_smul_surjective hreg hsurj x hx)

end ResidueTest

end DartLean.FPFAdicLayers
