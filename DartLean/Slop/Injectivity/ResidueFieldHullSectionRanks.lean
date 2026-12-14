module

public import DartLean.Slop.Injectivity.ResidueFieldHullScalars
public import DartLean.Slop.Modules.SemisimpleSectionRanks
public import DartLean.Slop.Modules.SemisimpleSections
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.SimpleModule.Basic

@[expose] public section

/-! # Semisimple section ranks in residue-field hulls -/

/-! ## Semisimple sections of reflexive modules in the scalar tower

Reflexivity survives finite products, submodules and quotients. The quotients defined by
finite hull tests embed in products of cyclic hull submodules. At the bottom of the kernel
filtration, a separate principal-ideal argument gives reflexivity from the retraction.
-/

namespace DartLean.T102199.ScalarHull

open IsLocalRing Function

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}

local notation "𝔪" => maximalIdeal A

/-- Reflexivity for the residue hull ensures every semisimple section is finitely generated. -/
theorem finiteSemisimpleSections_of_eval {M : Type u} [AddCommGroup M] [Module A M]
    (hι : IsInjectiveHull ι)
    (hM : Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E)) :
    FiniteSemisimpleSections A M := by
  intro P Q hs
  have hrad : Ring.jacobson A = 𝔪 := IsLocalRing.ringJacobson_eq_maximalIdeal A
  have hQ : Module.IsTorsionBySet A (P ⧸ Q) (𝔪 : Set A) := fun {x a} =>
    Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator A (P ⧸ Q) (hrad.symm ▸ a.property)) x
  let : Module (A ⧸ 𝔪) (P ⧸ Q) := hQ.module
  let : IsScalarTower A (A ⧸ 𝔪) (P ⧸ Q) := hQ.isScalarTower
  have : Module.Finite (A ⧸ 𝔪) (P ⧸ Q) := finite_residue_section_of_reflexive hι hM P Q hQ
  exact Module.Finite.trans (A ⧸ 𝔪) (P ⧸ Q)

/-- A submodule of a hull-reflexive module is hull-reflexive, expressed for an arbitrary
injective map. -/
theorem surjective_applyₗ_of_injective {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hι : IsInjectiveHull ι)
    (f : M →ₗ[A] N) (hf : Injective f)
    (hN : Surjective (LinearMap.applyₗ : N →ₗ[A] (N →ₗ[A] E) →ₗ[A] E)) :
    Surjective (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E) := by
  intro φ
  let e := LinearEquiv.ofInjective f hf
  let ψ := φ.comp (LinearMap.lcomp A _ e.toLinearMap)
  obtain ⟨y, hy⟩ := (bijective_applyₗ_submodule (LinearMap.range f) hι hN).surjective ψ
  refine ⟨e.symm y, LinearMap.ext fun g => ?_⟩
  have he := LinearMap.congr_fun hy (g.comp e.symm.toLinearMap)
  change g (e.symm y) = φ ((g.comp e.symm.toLinearMap).comp e.toLinearMap) at he
  rw [show (g.comp e.symm.toLinearMap).comp e.toLinearMap = g from
    LinearMap.ext fun x => congrArg g (e.symm_apply_apply x)] at he
  exact he

omit [IsLocalRing A] in
/-- Finite products of modules whose hull evaluation is onto again have onto evaluation. -/
theorem surjective_applyₗ_pi {I : Type u} [Finite I]
    (M : I → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (hM : ∀ i, Surjective (LinearMap.applyₗ : M i →ₗ[A] (M i →ₗ[A] E) →ₗ[A] E)) :
    Surjective (LinearMap.applyₗ :
      (∀ i, M i) →ₗ[A] ((∀ i, M i) →ₗ[A] E) →ₗ[A] E) := by
  classical
  let := Fintype.ofFinite I
  intro φ
  let incl (i : I) := LinearMap.lcomp A E (LinearMap.proj i : (∀ j, M j) →ₗ[A] M i)
  choose x hx using fun i => hM i (φ.comp (incl i))
  refine ⟨x, LinearMap.ext fun g => ?_⟩
  let proj (i : I) := g.comp (LinearMap.single A M i)
  have he : g = ∑ i, incl i (proj i) := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.sum_apply]
    change g z = ∑ i, g (Pi.single i (z i))
    rw [← map_sum, LinearMap.sum_single_apply]
  have hxe (i : I) : g (Pi.single i (x i)) = φ (incl i (proj i)) := by
    have hh := LinearMap.congr_fun (hx i) (proj i)
    exact hh
  change g x = φ g
  conv_lhs => rw [← LinearMap.sum_single_apply M x, map_sum]
  calc
    ∑ i, g (Pi.single i (x i)) = ∑ i, φ (incl i (proj i)) :=
      Finset.sum_congr rfl fun i _ => hxe i
    _ = φ g := by rw [he, map_sum]

/-- A principal ideal is hull-reflexive if multiplying any hull endomorphism by its generator
gives a scalar endomorphism with scalar in the ideal. -/
theorem surjective_applyₗ_principal (hι : IsInjectiveHull ι) (y : A)
    (h : ∀ a : Module.End A E, ∃ d : A, algebraMap A (Module.End A E) y * a =
      algebraMap A (Module.End A E) (y * d)) :
    Surjective (LinearMap.applyₗ : (Ideal.span {y}) →ₗ[A] ((Ideal.span {y}) →ₗ[A] E) →ₗ[A] E) := by
  intro φ
  let P := Ideal.span {y}
  let y₀ : P := ⟨y, Ideal.mem_span_singleton_self y⟩
  let ev : (P →ₗ[A] E) →ₗ[A] E := LinearMap.applyₗ y₀
  have hev : Injective ev := by
    intro f g hfg
    ext z
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp z.property
    have hz : z = a • y₀ := Subtype.ext ha.symm
    rw [hz, map_smul, map_smul]
    exact congrArg (a • ·) hfg
  obtain ⟨a, ha⟩ := hι.injective_module.out ev hev φ
  obtain ⟨d, hd⟩ := h a
  refine ⟨d • y₀, LinearMap.ext fun g => ?_⟩
  obtain ⟨G, hG⟩ := hι.injective_module.out P.subtype P.subtype_injective g
  have hGy : y • G 1 = g y₀ := by
    have hh := hG y₀
    change G y = g y₀ at hh
    calc y • G 1 = G (y • 1) := (G.map_smul y 1).symm
      _ = g y₀ := by simpa only [smul_eq_mul, mul_one] using hh
  have hda : y • a (G 1) = (y * d) • G 1 := LinearMap.congr_fun hd (G 1)
  have hφ : a (g y₀) = φ g := ha g
  change g (d • y₀) = φ g
  rw [map_smul, ← hGy, smul_comm d y, ← mul_smul, ← hda, ← a.map_smul, hGy, hφ]

/-- If the values of an algebra of endomorphisms on the finite test set each lie in
the corresponding cyclic hull submodule, the quotient by the test ideal is hull-reflexive. -/
theorem surjective_applyₗ_testQuotient {B : Type u} [CommRing B] [Algebra A B]
    (hι : IsInjectiveHull ι)
    (hcomm : ∀ f g : Module.End A E, f * g = g * f)
    (F : Finset E) (ρ : B →+* Module.End A E)
    (hscalar : ∀ a z, ρ (algebraMap A B a) z = a • z)
    (hvalues : ∀ b : B, ∀ z ∈ F, ρ b z ∈ A ∙ z) :
    let I := (endAnn F).comap ρ
    Surjective (LinearMap.applyₗ : (B ⧸ I) →ₗ[A] ((B ⧸ I) →ₗ[A] E) →ₗ[A] E) := by
  let I := (endAnn F).comap ρ
  let V (i : F) := A ∙ (i : E)
  let ev : B →ₗ[A] (∀ i, V i) :=
    { toFun := fun b i => ⟨ρ b i, hvalues b i i.property⟩
      map_add' := fun b c => funext fun i => Subtype.ext (by
        change ρ (b + c) i = ρ b i + ρ c i
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun a b => funext fun i => Subtype.ext (by
        rw [RingHom.id_apply]
        change ρ (a • b) i = a • ρ b i
        rw [Algebra.smul_def, map_mul, mul_apply_eq_comp, hscalar]) }
  have hker : LinearMap.ker ev = I.restrictScalars A := by
    ext b
    constructor
    · intro hb z hz
      have h := congrFun (LinearMap.mem_ker.mp hb) (⟨z, hz⟩ : F)
      exact congrArg Subtype.val h
    · intro hb
      apply LinearMap.mem_ker.mpr
      funext i
      exact Subtype.ext (hb i i.property)
  let ψ := (I.restrictScalars A).liftQ ev hker.ge
  let q := Submodule.Quotient.restrictScalarsEquiv A (I : Submodule B B)
  let ψ' := ψ.comp q.symm.toLinearMap
  have hψ : Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  have hprod := surjective_applyₗ_pi (fun i : F => ↥(V i)) fun i =>
    (bijective_applyₗ_of_fg hι hcomm (Submodule.fg_span_singleton (i : E))).surjective
  exact surjective_applyₗ_of_injective hι ψ' (hψ.comp q.symm.injective) hprod

end DartLean.T102199.ScalarHull

/-! ## Filtrations of the scalar retraction kernel -/

namespace DartLean.T102199

open Function

universe u

namespace ScalarHull.Hull

open IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] (E : Hull A)
  [IsMulCommutative E.End] [IsLocalRing E.End]

local instance : CommRing E.End := IsMulCommutative.instCommRing

variable (D : Hull E.End) [IsMulCommutative D.End] [IsLocalRing D.End]

local instance : CommRing D.End := IsMulCommutative.instCommRing

variable (H : Hull D.End) [IsMulCommutative H.End]

local instance : CommRing H.End := IsMulCommutative.instCommRing

variable {p : D.End →+* E.End} {p' : H.End →+* D.End}

omit [IsMulCommutative H.End] in
/-- The lower test ideal gives a quotient whose scalar action comes from the lower hull. -/
theorem KernelTests.lower_filtration (L : KernelTests E D H p p') :
    ∃ U : Ideal D.End, U * U * RingHom.ker p * RingHom.ker p = ⊥ ∧
      ∀ d : D.End, ∃ b : E.End, d - algebraMap E.End D.End b ∈ U := by
  let U := (endAnn L.lowerSet).map L.lowerMap
  let J := RingHom.ker p
  refine ⟨U, le_antisymm ?_ bot_le, ?_⟩
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    let f : D.End →ₗ[D.End] D.End := LinearMap.toSpanSingleton _ _ y
    have h : U * U * J ≤ f.ker := by
      apply Ideal.mul_le.mpr
      intro q hq z hz
      let g : D.End →ₗ[D.End] D.End := LinearMap.toSpanSingleton _ _ (z * y)
      have hg : U * U ≤ g.ker := Ideal.mul_le.mpr fun a ha b hb => by
        change a * b * (z * y) = 0
        rw [← mul_assoc]
        exact L.lower_vanish a ha b hb z y hz hy
      change q * z * y = 0
      rw [mul_assoc]
      exact hg hq
    exact h hx
  · intro d
    obtain ⟨c, rfl⟩ := L.lowerMap_surjective d
    obtain ⟨b, hb⟩ := exists_smul_eq_on_finite_family D.isHull (fun _ _ => mul_comm _ _)
      (fun i : L.lowerSet => (i : D.Carrier)) c
    refine ⟨L.lowerUp b, ?_⟩
    rw [L.lower_natural b, ← map_sub]
    apply Ideal.mem_map_of_mem
    intro z hz
    change c z - b • z = 0
    rw [hb ⟨z, hz⟩, sub_self]

/-- At the higher test, the two upper layers have finite semisimple sections on each
cyclic submodule. The bottom ideal has the same property by the second retraction. -/
theorem KernelTests.upper_filtration (L : KernelTests E D H p p')
    (hp' : LeftInverse p' (algebraMap D.End H.End)) :
    ∃ U : Ideal D.End, FiniteSemisimpleSections D.End (D.End ⧸ U) ∧
      ∀ y ∈ U * U * RingHom.ker p,
        FiniteSemisimpleSections D.End (Ideal.span {y}) := by
  let i := algebraMap D.End H.End
  let V := (endAnn L.upperSet).comap i
  let U := V.map L.upperMap
  let J := RingHom.ker p
  have hV : FiniteSemisimpleSections D.End (D.End ⧸ V) :=
    finiteSemisimpleSections_of_eval H.isHull
      (surjective_applyₗ_testQuotient H.isHull (fun _ _ => mul_comm _ _) L.upperSet i
        (fun _ _ => rfl) (fun d z _ => Submodule.smul_mem _ d (Submodule.mem_span_singleton_self z)))
  let f : (D.End ⧸ V) →ₛₗ[L.upperMap] (D.End ⧸ U) :=
    { toFun := Ideal.quotientMap U L.upperMap (Ideal.le_comap_map)
      map_add' := map_add _
      map_smul' := fun a x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk U (L.upperMap (a * x)) =
          Ideal.Quotient.mk U (L.upperMap a * L.upperMap x)
        rw [map_mul] }
  have hf : Surjective f := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := L.upperMap_surjective x
    exact ⟨Ideal.Quotient.mk V z, rfl⟩
  let : RingHomSurjective L.upperMap := ⟨L.upperMap_surjective⟩
  refine ⟨U, hV.of_surjective_semilinear f hf, fun y hy => ?_⟩
  apply finiteSemisimpleSections_of_eval H.isHull
  apply surjective_applyₗ_principal H.isHull y
  have hkill (z : H.End) (hz : p' z = 0) : i y * z = 0 := by
    let f : D.End →ₗ[D.End] H.End := LinearMap.toSpanSingleton _ _ z
    have h : U * U * J ≤ f.ker := by
      apply Ideal.mul_le.mpr
      intro q hq x hx
      let g : D.End →ₗ[D.End] H.End := LinearMap.toSpanSingleton _ _ (i x * z)
      have hg : U * U ≤ g.ker := Ideal.mul_le.mpr fun a ha b hb => by
        change i (a * b) * (i x * z) = 0
        rw [map_mul, ← mul_assoc]
        exact L.upper_vanish a ha b hb (i x) z (by rw [hp' x]; exact hx)
          (by rw [hz, map_zero])
      change i (q * x) * z = 0
      rw [map_mul, mul_assoc]
      exact hg hq
    exact h hy
  intro z
  refine ⟨p' z, ?_⟩
  have hz : p' (z - i (p' z)) = 0 := by rw [map_sub, hp' (p' z), sub_self]
  have h := hkill _ hz
  rw [mul_sub, sub_eq_zero, ← map_mul] at h
  exact h

end ScalarHull.Hull

end DartLean.T102199

/-! ## Reversing sections under the hull dual and passing to the bidual cokernel -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

section Dual

variable {S : Type u} [Ring S] [Module S E] [SMulCommClass A S E]

omit [IsLocalRing A] in
/-- The hull dual of a subquotient is a subquotient of the hull dual, for any scalar
action on the values commuting with the action on the domain. -/
theorem exists_equiv_dualSection (hinj : Module.Injective A E)
    (C : Submodule A M) (D : Submodule A C) :
    ∃ (P : Submodule S (M →ₗ[A] E)) (Q : Submodule S P),
      Nonempty ((P ⧸ Q) ≃ₗ[S] (C ⧸ D) →ₗ[A] E) := by
  let r := C.subtype.lcomp S E
  let P := (LinearMap.range (D.mkQ.lcomp S E)).comap r
  let q : P →ₗ[S] (C ⧸ D) →ₗ[A] E :=
    (LinearEquiv.ofInjective (D.mkQ.lcomp S E)
      (LinearMap.lcomp_injective_of_surjective D.mkQ D.mkQ_surjective)).symm.toLinearMap.comp
      ((r.domRestrict P).codRestrict _ fun x => x.property)
  have hq : Surjective q := by
    intro g
    obtain ⟨f, hf⟩ := hinj.out C.subtype C.subtype_injective (g.comp D.mkQ)
    have hfg : r f = g.comp D.mkQ := LinearMap.ext hf
    let x : P := ⟨f, ⟨g, hfg.symm⟩⟩
    refine ⟨x, ?_⟩
    let e := LinearEquiv.ofInjective (D.mkQ.lcomp S E)
      (LinearMap.lcomp_injective_of_surjective D.mkQ D.mkQ_surjective)
    have hh : (⟨r f, x.property⟩ : LinearMap.range (D.mkQ.lcomp S E)) = e g :=
      Subtype.ext hfg
    change e.symm ⟨r f, x.property⟩ = g
    rw [hh, e.symm_apply_apply]
  exact ⟨P, q.ker, ⟨q.quotKerEquivOfSurjective hq⟩⟩

end Dual

omit [IsLocalRing A] in
/-- A hull bidual, modulo the image of evaluation. -/
abbrev EvalCokernel (A E M : Type u) [CommRing A] [AddCommGroup E] [Module A E]
    [AddCommGroup M] [Module A M] :=
  ((M →ₗ[A] E) →ₗ[A] E) ⧸ LinearMap.range (LinearMap.applyₗ : M →ₗ[A] (M →ₗ[A] E) →ₗ[A] E)

omit [IsLocalRing A] in
/-- The induced map on hull biduals, modulo evaluation. -/
def evalCokernelMap (f : M →ₗ[A] N) : EvalCokernel A E M →ₗ[A] EvalCokernel A E N := by
  let d := (f.lcomp A E).lcomp A E
  refine Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ d) ?_
  rintro ψ ⟨m, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨f m, rfl⟩

omit [IsLocalRing A] in
/-- The bidual cokernel map is surjective when the original map is surjective. -/
theorem evalCokernelMap_surjective (hE : Module.Injective A E) (f : M →ₗ[A] N)
    (hf : Surjective f) : Surjective (evalCokernelMap (E := E) f) := by
  intro x
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨ψ, hψ⟩ := hE.out (f.lcomp A E)
    (LinearMap.lcomp_injective_of_surjective f hf) φ
  exact ⟨Submodule.mkQ _ ψ, congrArg (Submodule.mkQ _) (LinearMap.ext hψ)⟩

/-- The bidual cokernel map is injective when the original map is injective. -/
theorem evalCokernelMap_injective (hι : IsInjectiveHull ι) (f : M →ₗ[A] N)
    (hf : Injective f) : Injective (evalCokernelMap (E := E) f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ x
  have hx' : (f.lcomp A E).lcomp A E ψ ∈ LinearMap.range (LinearMap.applyₗ : N →ₗ[A] (N →ₗ[A] E) →ₗ[A] E) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨n, hn⟩ := hx'
  let : Module.Injective A E := hι.injective_module
  have hn' : n ∈ f.range := by
    by_contra hn'
    obtain ⟨g, hg, hz⟩ := TauCeti.exists_apply_ne_zero_of_notMem
      (TauCeti.nontrivial_quotient_linearMap_of_injective hι.injective_map) hn'
    have hgz : g.comp f = 0 := LinearMap.ext fun m => hz (f m) (LinearMap.mem_range_self f m)
    have h := LinearMap.congr_fun hn g
    change g n = ψ (g.comp f) at h
    rw [hgz, map_zero] at h
    exact hg h
  obtain ⟨m, rfl⟩ := hn'
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨m, LinearMap.ext fun g => ?_⟩
  obtain ⟨G, hG⟩ := hι.injective_module.out f hf g
  have hcomp : G.comp f = g := LinearMap.ext hG
  have h := LinearMap.congr_fun hn G
  change G (f m) = ψ (G.comp f) at h
  rwa [hcomp, hG m] at h

/-- If a module is a subquotient of another, the same is true of their bidual cokernels. -/
theorem exists_equiv_evalCokernelSection (hι : IsInjectiveHull ι)
    (C : Submodule A M) (D : Submodule A C) :
    ∃ (P : Submodule A (EvalCokernel A E M)) (Q : Submodule A P),
      Nonempty ((P ⧸ Q) ≃ₗ[A] EvalCokernel A E (C ⧸ D)) := by
  let i := evalCokernelMap (E := E) C.subtype
  let h := evalCokernelMap_injective hι C.subtype C.subtype_injective
  let q := (evalCokernelMap (E := E) D.mkQ).comp
    (LinearEquiv.ofInjective i h).symm.toLinearMap
  have hq : Surjective q := (evalCokernelMap_surjective hι.injective_module D.mkQ
    D.mkQ_surjective).comp (LinearEquiv.ofInjective i h).symm.surjective
  exact ⟨i.range, q.ker, ⟨q.quotKerEquivOfSurjective hq⟩⟩

end DartLean.T102199.ScalarHull

/-! ## Growth of infinite residue dimension under hull duality -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}
  {M : Type u} [AddCommGroup M] [Module A M]

local notation "𝔪" => maximalIdeal A
local notation "K" => A ⧸ 𝔪

omit [IsLocalRing A] in
/-- An ideal annihilating the domain also annihilates its hull dual. -/
theorem torsion_dual {I : Ideal A} (h : Module.IsTorsionBySet A M (I : Set A)) :
    Module.IsTorsionBySet A (M →ₗ[A] E) (I : Set A) := by
  intro f a
  ext x
  change (a : A) • f x = 0
  rw [← map_smul, h (x := x) (a := a), map_zero]

omit [IsLocalRing A] in
/-- An ideal annihilating a module also annihilates its hull bidual modulo evaluation. -/
theorem torsion_evalCokernel {I : Ideal A} (h : Module.IsTorsionBySet A M (I : Set A)) :
    Module.IsTorsionBySet A (EvalCokernel A E M) (I : Set A) := by
  intro q a
  obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ q
  have hd := torsion_dual (E := E) (torsion_dual (E := E) h)
  have hz : (a : A) • ψ = 0 := hd (x := ψ) (a := a)
  rw [← (Submodule.mkQ _).map_smul, hz, map_zero]

/-- The hull dual strictly increases every infinite residue dimension. -/
theorem rank_lt_rank_hullDual (hι : IsInjectiveHull ι)
    (h : Module.IsTorsionBySet A M (𝔪 : Set A)) :
    letI := h.module
    letI := (torsion_dual (E := E) h).module
    Cardinal.aleph0 ≤ Module.rank K M → Module.rank K M < Module.rank K (M →ₗ[A] E) := by
  let : Module K M := h.module
  let : IsScalarTower A K M := h.isScalarTower
  let h' := torsion_dual (E := E) h
  let : Module K (M →ₗ[A] E) := h'.module
  let : IsScalarTower A K (M →ₗ[A] E) := h'.isScalarTower
  let : Field K := Ideal.Quotient.field 𝔪
  let e := (residueDualEquiv hι (M := M)).extendScalarsOfSurjective
    (Ideal.Quotient.mk_surjective (I := 𝔪))
  intro hi
  rw [e.rank_eq]
  exact rank_lt_rank_dual hi

/-- The cokernel of hull evaluation strictly increases every infinite residue dimension. -/
theorem rank_lt_rank_evalCokernel (hι : IsInjectiveHull ι)
    (h : Module.IsTorsionBySet A M (𝔪 : Set A)) :
    letI := h.module
    letI := (torsion_evalCokernel (E := E) h).module
    Cardinal.aleph0 ≤ Module.rank K M →
      Module.rank K M < Module.rank K (EvalCokernel A E M) := by
  let : Module K M := h.module
  let : IsScalarTower A K M := h.isScalarTower
  let h₁ := torsion_dual (E := E) h
  let : Module K (M →ₗ[A] E) := h₁.module
  let h₂ := torsion_dual (E := E) h₁
  let : Module K ((M →ₗ[A] E) →ₗ[A] E) := h₂.module
  let : IsScalarTower A K ((M →ₗ[A] E) →ₗ[A] E) := h₂.isScalarTower
  let h₃ := torsion_evalCokernel (E := E) h
  let : Module K (EvalCokernel A E M) := h₃.module
  let : IsScalarTower A K (EvalCokernel A E M) := h₃.isScalarTower
  let : Field K := Ideal.Quotient.field 𝔪
  intro hi
  have hfirst : Module.rank K M < Module.rank K (M →ₗ[A] E) :=
    rank_lt_rank_hullDual hι h hi
  let B := (M →ₗ[A] E) →ₗ[A] E
  have hsecond : Module.rank K (M →ₗ[A] E) < Module.rank K B :=
    rank_lt_rank_hullDual hι h₁ (hi.trans hfirst.le)
  have hlt := hfirst.trans hsecond
  let evA : M →ₗ[A] B := LinearMap.applyₗ
  let ev : M →ₗ[K] B := evA.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := 𝔪))
  let q : B →ₗ[K] EvalCokernel A E M :=
    evA.range.mkQ.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := 𝔪))
  have hq : Surjective q := by
    intro x
    obtain ⟨y, hy⟩ := evA.range.mkQ_surjective x
    exact ⟨y, by
      change evA.range.mkQ y = x
      exact hy⟩
  have hker : q.ker = ev.range := by
    ext x
    change (evA.range.mkQ x = 0) ↔ x ∈ evA.range
    exact Submodule.Quotient.mk_eq_zero evA.range
  have hrq : Module.rank K (B ⧸ q.ker) = Module.rank K (EvalCokernel A E M) :=
    (q.quotKerEquivOfSurjective hq).rank_eq
  have hrker : Module.rank K q.ker = Module.rank K ev.range :=
    congrArg (fun P : Submodule K B => Module.rank K P) hker
  have hsum : Module.rank K (EvalCokernel A E M) + Module.rank K ev.range = Module.rank K B :=
    (congrArg₂ (· + ·) hrq.symm hrker.symm).trans
      (rank_quotient_add_rank_of_divisionRing q.ker)
  by_contra hn
  have hle : Module.rank K (EvalCokernel A E M) + Module.rank K ev.range ≤
      Module.rank K M + Module.rank K M :=
    add_le_add (not_lt.mp hn) (rank_range_le _)
  rw [hsum, Cardinal.add_eq_max hi, max_self] at hle
  exact hlt.not_ge hle

/-- For the regular module, the evaluation cokernel is the kernel of any ring
retraction of its hull scalar map. -/
noncomputable def evalCokernelRegularEquiv
    (p : Module.End A E →+* A) (hp : LeftInverse p (algebraMap A (Module.End A E))) :
    EvalCokernel A E A ≃ₗ[A] (RingHom.ker p).restrictScalars A := by
  let i := algebraMap A (Module.End A E)
  let d := LinearMap.ringLmapEquivSelf A A E
  let e : ((A →ₗ[A] E) →ₗ[A] E) ≃ₗ[A] Module.End A E :=
    d.arrowCongr (LinearEquiv.refl A E)
  let f : Module.End A E →ₗ[A] (RingHom.ker p).restrictScalars A :=
    { toFun := fun z => ⟨z - i (p z), by
        change p (z - i (p z)) = 0
        rw [map_sub, hp (p z), sub_self]⟩
      map_add' := fun x y => Subtype.ext (by
        change x + y - i (p (x + y)) = (x - i (p x)) + (y - i (p y))
        rw [map_add, map_add, add_sub_add_comm])
      map_smul' := fun a z => Subtype.ext (by
        change a • z - i (p (a • z)) = a • (z - i (p z))
        simp only [Algebra.smul_def, map_mul, hp a, mul_sub, i]) }
  let g := f.comp e.toLinearMap
  have he (a : A) : e (LinearMap.applyₗ a) = i a := by
    ext z
    change d.symm z a = a • z
    rfl
  have hk : g.ker = LinearMap.range (LinearMap.applyₗ : A →ₗ[A] (A →ₗ[A] E) →ₗ[A] E) := by
    ext x
    constructor
    · intro hx
      refine ⟨p (e x), e.injective ?_⟩
      rw [he]
      exact (sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx))).symm
    · rintro ⟨a, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change e (LinearMap.applyₗ a) - i (p (e (LinearMap.applyₗ a))) = 0
      rw [he, hp a, sub_self]
  have hg : Surjective g := by
    intro x
    refine ⟨e.symm x, Subtype.ext ?_⟩
    change e (e.symm x) - i (p (e (e.symm x))) = x
    rw [e.apply_symm_apply, show p x = 0 from x.property, map_zero, sub_zero]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (g.quotKerEquivOfSurjective hg)

end DartLean.T102199.ScalarHull

/-! ## Rank comparison for compatible local scalar actions -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing

universe u

variable {A B M N : Type u} [CommRing A] [IsLocalRing A]
  [CommRing B] [IsLocalRing B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

/-- Local rings admit the section-rank definition over their usual residue field. -/
theorem sectionRank_iff_residue (κ : Cardinal.{u}) :
    SectionRank A M κ ↔
      ∃ (C : Submodule A M) (D : Submodule A C)
        (h : Module.IsTorsionBySet A (C ⧸ D) (maximalIdeal A : Set A)),
        letI := h.module
        Module.rank (A ⧸ maximalIdeal A) (C ⧸ D) = κ := by
  let P (I : Ideal A) : Prop :=
    ∃ (C : Submodule A M) (D : Submodule A C)
      (h : Module.IsTorsionBySet A (C ⧸ D) (I : Set A)),
      letI := h.module
      Module.rank (A ⧸ I) (C ⧸ D) = κ
  exact iff_of_eq (congrArg P (ringJacobson_eq_maximalIdeal A))

/-- Compare residue ranks of modules related by a compatible additive equivalence. -/
theorem rank_eq_of_compatible_equiv (f : A →+* B) [IsLocalHom f]
    (hf : Surjective (ResidueField.map f))
    (hM : Module.IsTorsionBySet A M (maximalIdeal A : Set A))
    (hN : Module.IsTorsionBySet B N (maximalIdeal B : Set B))
    (e : M ≃+ N) (he : ∀ a x, e (a • x) = f a • e x) :
    letI := hM.module
    letI := hN.module
    Module.rank (A ⧸ maximalIdeal A) M = Module.rank (B ⧸ maximalIdeal B) N := by
  let : Module (A ⧸ maximalIdeal A) M := hM.module
  let : Module (B ⧸ maximalIdeal B) N := hN.module
  let : IsScalarTower A (A ⧸ maximalIdeal A) M := hM.isScalarTower
  let : IsScalarTower B (B ⧸ maximalIdeal B) N := hN.isScalarTower
  let τ : (A ⧸ maximalIdeal A) → (B ⧸ maximalIdeal B) := ResidueField.map f
  refine rank_eq_of_equiv_equiv τ e ⟨(ResidueField.map f).injective, hf⟩ ?_
  intro r x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (b := r)
  change e (Ideal.Quotient.mk _ a • x) = Ideal.Quotient.mk _ (f a) • e x
  rw [TauCeti.quotient_mk_smul_of_isScalarTower, TauCeti.quotient_mk_smul_of_isScalarTower]
  exact he a x

/-- A surjective local homomorphism induces a surjection on residue fields. -/
theorem residueMap_surjective_of_surjective (f : A →+* B) [IsLocalHom f]
    (hf : Surjective f) : Surjective (ResidueField.map f) := by
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- Residue rank descends through a surjective semilinear map of modules. -/
theorem sectionRank_of_surjective_semilinear (σ : A →+* B) (hσ : Surjective σ)
    (f : M →ₛₗ[σ] N) (hf : Surjective f) {κ : Cardinal.{u}} (h : SectionRank B N κ) :
    SectionRank A M κ := by
  let : RingHomSurjective σ := ⟨hσ⟩
  let : IsLocalHom σ := hσ.isLocalHom σ
  obtain ⟨C, D, hD, hr⟩ := (sectionRank_iff_residue κ).mp h
  let L := C.comap f
  let g : L →ₛₗ[σ] C := LinearMap.codRestrict C (f.domRestrict L) fun x => x.property
  have hg : Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf (x : N)
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change f y ∈ C
    rw [hy]
    exact x.property
  let q := D.mkQ.comp g
  let e := q.ker.liftQ q le_rfl
  have he : Bijective e := ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), by
    intro x
    obtain ⟨y, hy⟩ := D.mkQ_surjective.comp hg x
    exact ⟨q.ker.mkQ y, hy⟩⟩
  have ht : Module.IsTorsionBySet A (L ⧸ q.ker) (maximalIdeal A : Set A) := by
    intro x a
    apply he.injective
    rw [map_smulₛₗ, map_zero]
    exact hD (x := e x) (a := ⟨σ a, map_nonunit σ a a.property⟩)
  refine (sectionRank_iff_residue κ).mpr ⟨L, q.ker, ht, ?_⟩
  exact (rank_eq_of_compatible_equiv σ (residueMap_surjective_of_surjective σ hσ)
    ht hD (AddEquiv.ofBijective e.toAddMonoidHom he) e.map_smulₛₗ).trans hr

section SameAction

variable {X : Type u} [AddCommGroup X] [Module A X] [Module B X]

/-- If the scalar actions agree, annihilation by the smaller radical implies
annihilation by the larger radical. -/
theorem torsion_of_same_action (σ : A →+* B)
    (hcompat : ∀ a : A, ∀ x : X, σ a • x = a • x)
    (hspan : ∀ b : B, ∃ a : A, ∀ x : X, b • x = a • x)
    (h : Module.IsTorsionBySet A X (maximalIdeal A : Set A)) :
    Module.IsTorsionBySet B X (maximalIdeal B : Set B) := by
  intro x b
  obtain ⟨a, ha⟩ := hspan b
  by_cases hn : a ∈ maximalIdeal A
  · rw [ha]
    exact h (x := x) (a := ⟨a, hn⟩)
  · have hau : IsUnit a := by
      simpa only [mem_maximalIdeal, mem_nonunits_iff, not_not] using hn
    have hu : IsUnit (σ a - b) := by
      by_contra hb
      have hmem : σ a - b ∈ maximalIdeal B := hb
      have hsum := (maximalIdeal B).add_mem hmem b.property
      rw [sub_add_cancel] at hsum
      exact hsum (hau.map σ)
    have hz : (σ a - b) • x = 0 := by rw [sub_smul, hcompat, ha, sub_self]
    rw [hu.smul_eq_zero.mp hz, smul_zero]

/-- Every section for the smaller ring is a section for the larger ring, with
the same rank, when the two scalar actions have the same image. -/
theorem sectionRank_of_same_action (σ : A →+* B) [IsLocalHom σ]
    (hσ : Surjective (ResidueField.map σ))
    (hcompat : ∀ a : A, ∀ x : X, σ a • x = a • x)
    (hspan : ∀ b : B, ∃ a : A, ∀ x : X, b • x = a • x)
    {κ : Cardinal.{u}} (h : SectionRank A X κ) : SectionRank B X κ := by
  obtain ⟨C, D, hD, hr⟩ := (sectionRank_iff_residue κ).mp h
  let C' : Submodule B X :=
    { carrier := C
      add_mem' := C.add_mem
      zero_mem' := C.zero_mem
      smul_mem' := fun b {x} hx => by
        obtain ⟨a, ha⟩ := hspan b
        change b • x ∈ C
        rw [ha]
        exact C.smul_mem a hx }
  let D' : Submodule B C' :=
    { carrier := (D : Set C)
      add_mem' := D.add_mem
      zero_mem' := D.zero_mem
      smul_mem' := fun b {x} hx => by
        obtain ⟨a, ha⟩ := hspan b
        have he : (b • x : C') = (a • (x : C) : C) := Subtype.ext (ha x)
        change b • x ∈ D
        rw [he]
        exact D.smul_mem a hx }
  let i : C →ₛₗ[σ] C' :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => Subtype.ext (hcompat a x).symm }
  let e : (C ⧸ D) →ₛₗ[σ] (C' ⧸ D') :=
    D.liftQ (D'.mkQ.comp i) fun x hx => (Submodule.Quotient.mk_eq_zero D').mpr hx
  have he : Bijective e := ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => (Submodule.Quotient.mk_eq_zero D').mp hx), by
    intro x
    obtain ⟨y, rfl⟩ := D'.mkQ_surjective x
    exact ⟨D.mkQ y, rfl⟩⟩
  have ht : Module.IsTorsionBySet B (C' ⧸ D') (maximalIdeal B : Set B) := by
    intro x b
    obtain ⟨a, ha⟩ := hspan b
    obtain ⟨y, rfl⟩ := D.mkQ_surjective x
    change (b : B) • D'.mkQ (i y) = 0
    rw [← map_smul, show (b : B) • i y = i (a • y) from Subtype.ext (ha y)]
    by_cases hzero : (Submodule.Quotient.mk y : C ⧸ D) = 0
    · have hzero' : (Submodule.Quotient.mk (i y) : C' ⧸ D') = 0 :=
        (Submodule.Quotient.mk_eq_zero D').mpr ((Submodule.Quotient.mk_eq_zero D).mp hzero)
      change D'.mkQ (i y) = 0 at hzero'
      rw [i.map_smulₛₗ, map_smul, hzero', smul_zero]
    · have hnonunit : a ∈ maximalIdeal A := by
        by_contra hn
        have haunit : IsUnit a := by
          simpa only [mem_maximalIdeal, mem_nonunits_iff, not_not] using hn
        have hu : IsUnit (σ a - b) := by
          by_contra hb
          have hmem : σ a - b ∈ maximalIdeal B := hb
          have hsum := (maximalIdeal B).add_mem hmem b.property
          rw [sub_add_cancel] at hsum
          exact hsum (haunit.map σ)
        have hz : (σ a - b) • (i y : C') = 0 := Subtype.ext (by
          change (σ a - b) • (y : X) = 0
          rw [sub_smul, hcompat, ha y, sub_self])
        exact hzero (congrArg (fun z : C' => D.mkQ (z : C)) (hu.smul_eq_zero.mp hz))
      apply (Submodule.Quotient.mk_eq_zero D').mpr
      change a • y ∈ D
      apply (Submodule.Quotient.mk_eq_zero D).mp
      rw [Submodule.Quotient.mk_smul]
      exact hD (x := D.mkQ y) (a := ⟨a, hnonunit⟩)
  exact (sectionRank_iff_residue κ).mpr ⟨C', D', ht,
    (rank_eq_of_compatible_equiv σ hσ hD ht
      (AddEquiv.ofBijective e.toAddMonoidHom he) e.map_smulₛₗ).symm.trans hr⟩

end SameAction

end DartLean.T102199.ScalarHull

/-! ## Growth of semisimple section ranks along the scalar tower -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing _root_.Cardinal

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A residue vector space appearing as a section contributes its rank to the ambient module. -/
theorem sectionRank_of_residueSection
    (hN : Module.IsTorsionBySet A N (maximalIdeal A : Set A))
    (h : IsModuleSection A N M) :
    letI := hN.module
    SectionRank A M (Module.rank (A ⧸ maximalIdeal A) N) := by
  obtain ⟨C, D, ⟨e⟩⟩ := h
  have ht : Module.IsTorsionBySet A (C ⧸ D) (maximalIdeal A : Set A) := by
    intro x a
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [← map_smul, hN (x := z) (a := a), map_zero]
  let : Module (A ⧸ maximalIdeal A) N := hN.module
  let : Module (A ⧸ maximalIdeal A) (C ⧸ D) := ht.module
  refine (sectionRank_iff_residue _).mpr ⟨C, D, ht, ?_⟩
  have hf : Surjective (ResidueField.map (RingHom.id A)) := by
    rw [ResidueField.map_id]
    exact surjective_id
  exact (rank_eq_of_compatible_equiv (RingHom.id A) hf hN ht e.toAddEquiv e.map_smul).symm

/-- Precomposition gives a larger semisimple section in the dual of the ambient module. -/
theorem exists_sectionRank_dual_gt (hι : IsInjectiveHull ι)
    {κ : Cardinal.{u}} (hκ : SectionRank A M κ) (hi : ℵ₀ ≤ κ) :
    ∃ l > κ, SectionRank A (M →ₗ[A] E) l := by
  obtain ⟨C, D, hD, hr⟩ := (sectionRank_iff_residue κ).mp hκ
  let h := torsion_dual (E := E) hD
  let : Module (A ⧸ maximalIdeal A) (C ⧸ D) := hD.module
  let : Module (A ⧸ maximalIdeal A) ((C ⧸ D) →ₗ[A] E) := h.module
  obtain ⟨P, Q, ⟨e⟩⟩ := exists_equiv_dualSection (S := A) hι.injective_module C D
  refine ⟨_, ?_, sectionRank_of_residueSection h ⟨P, Q, ⟨e.symm⟩⟩⟩
  rw [← hr] at hi ⊢
  exact rank_lt_rank_hullDual hι hD hi

/-- The eval cokernel of the regular module has cofinal larger ranks in the split kernel. -/
theorem exists_sectionRank_retractionKer_gt (hι : IsInjectiveHull ι)
    (p : Module.End A E →+* A) (hp : LeftInverse p (algebraMap A (Module.End A E)))
    {κ : Cardinal.{u}} (hκ : SectionRank A A κ) (hi : ℵ₀ ≤ κ) :
    ∃ l > κ, SectionRank A ((RingHom.ker p).restrictScalars A) l := by
  obtain ⟨C, D, hD, hr⟩ := (sectionRank_iff_residue κ).mp hκ
  let h := torsion_evalCokernel (E := E) hD
  let : Module (A ⧸ maximalIdeal A) (C ⧸ D) := hD.module
  let : Module (A ⧸ maximalIdeal A) (EvalCokernel A E (C ⧸ D)) := h.module
  obtain ⟨P, Q, ⟨e⟩⟩ := exists_equiv_evalCokernelSection hι C D
  let L := evalCokernelRegularEquiv p hp
  have hsection := isModuleSection_of_injective_surjective (L.toLinearMap.comp P.subtype)
    (L.injective.comp P.subtype_injective) (e.toLinearMap.comp Q.mkQ)
    (e.surjective.comp Q.mkQ_surjective)
  refine ⟨_, ?_, sectionRank_of_residueSection h hsection⟩
  rw [← hr] at hi ⊢
  exact rank_lt_rank_evalCokernel hι hD hi

section EndRing

variable [IsMulCommutative (Module.End A E)] [IsLocalRing (Module.End A E)]

local notation "B" => Module.End A E

local instance : CommRing B := IsMulCommutative.instCommRing

omit [IsMulCommutative B] [IsLocalRing B] in
/-- The canonical scalar map on a residue hull is local. -/
theorem algebraMap_end_isLocalHom (hι : IsInjectiveHull ι) :
    IsLocalHom (algebraMap A B) where
  map_nonunit a hu := by
    by_contra ha
    have hn : ι 1 ≠ 0 := fun h => one_ne_zero (hι.injective_map (h.trans (map_zero _).symm))
    have ha' : a • (1 : ResidueField A) = 0 := by
      change (Ideal.Quotient.mk _ a : A ⧸ maximalIdeal A) * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    apply hn
    apply hu.smul_eq_zero.mp
    change a • ι 1 = 0
    rw [← map_smul, ha', map_zero]

omit [IsLocalRing B] in
/-- On the socle each endomorphism acts by a single scalar. -/
theorem exists_scalar_on_socle (hι : IsInjectiveHull ι) (b : B) :
    ∃ a : A, ∀ z ∈ Submodule.torsionBySet A E (maximalIdeal A : Set A), b z = a • z := by
  have hb : b (ι 1) ∈ A ∙ (ι 1) := end_apply_mem hι (fun x y => mul_comm x y) b
    (Submodule.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨a, ?_⟩
  intro z hz
  obtain ⟨t, ht⟩ := (residueEquivTorsion hι).surjective ⟨z, hz⟩
  have htz : ι (t : ResidueField A) = z := by
    simpa only [coe_residueEquivTorsion_apply] using congrArg Subtype.val ht
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective t
  have hrt : (r • (1 : ResidueField A)) = t := by
    change (Ideal.Quotient.mk _ r : A ⧸ maximalIdeal A) * 1 = t
    rwa [mul_one]
  calc
    b z = r • b (ι 1) := by rw [← htz, ← hrt, map_smul, map_smul]
    _ = a • z := by rw [← ha, smul_comm, ← map_smul, hrt, htz]

/-- The scalar map is surjective on residue fields even if it is only dense in the endomorphism
ring for the finite topology. -/
theorem residueMap_end_surjective (hι : IsInjectiveHull ι) :
    letI := algebraMap_end_isLocalHom hι
    Surjective (ResidueField.map (algebraMap A B)) := by
  let : IsLocalHom (algebraMap A B) := algebraMap_end_isLocalHom hι
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := exists_scalar_on_socle hι b
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  change Ideal.Quotient.mk _ (algebraMap A B a) = Ideal.Quotient.mk _ b
  apply Ideal.Quotient.eq.mpr
  intro hu
  have hn : ι 1 ≠ 0 := fun h => one_ne_zero (hι.injective_map (h.trans (map_zero _).symm))
  apply hn
  apply hu.smul_eq_zero.mp
  have hmem : ι 1 ∈ Submodule.torsionBySet A E (maximalIdeal A : Set A) := by
    exact (coe_residueEquivTorsion_apply hι 1) ▸ ((residueEquivTorsion hι) 1).property
  change a • ι 1 - b (ι 1) = 0
  rw [ha (ι 1) hmem, sub_self]

/-- The section rank also grows for the full endomorphism action on the values of the dual. -/
theorem exists_sectionRank_endDual_gt (hι : IsInjectiveHull ι)
    {κ : Cardinal.{u}} (hκ : SectionRank A M κ) (hi : ℵ₀ ≤ κ) :
    ∃ l > κ, SectionRank B (M →ₗ[A] E) l := by
  obtain ⟨C, D, hD, hr⟩ := (sectionRank_iff_residue κ).mp hκ
  let h := torsion_dual (E := E) hD
  let : Module (A ⧸ maximalIdeal A) (C ⧸ D) := hD.module
  let : Module (A ⧸ maximalIdeal A) ((C ⧸ D) →ₗ[A] E) := h.module
  let : IsLocalHom (algebraMap A B) := algebraMap_end_isLocalHom hι
  have hspan (b : B) : ∃ a : A, ∀ f : (C ⧸ D) →ₗ[A] E, b • f = a • f := by
    obtain ⟨a, ha⟩ := exists_scalar_on_socle hι b
    refine ⟨a, fun f => LinearMap.ext fun x => ha (f x) ?_⟩
    exact (Submodule.mem_torsionBySet_iff _ _).mpr fun r => by
      rw [← map_smul, hD (x := x) (a := r), map_zero]
  obtain ⟨P, Q, ⟨e⟩⟩ := exists_equiv_dualSection (S := B) hι.injective_module C D
  let ht := torsion_of_same_action (algebraMap A B) (fun _ _ => rfl) hspan h
  let : Module (B ⧸ maximalIdeal B) ((C ⧸ D) →ₗ[A] E) := ht.module
  have hr' := rank_eq_of_compatible_equiv (algebraMap A B) (residueMap_end_surjective hι)
    h ht (AddEquiv.refl _) (fun _ _ => rfl)
  refine ⟨_, ?_, sectionRank_of_residueSection ht ⟨P, Q, ⟨e.symm⟩⟩⟩
  rw [← hr', ← hr] at ⊢
  rw [← hr] at hi
  exact rank_lt_rank_hullDual hι hD hi

end EndRing

end DartLean.T102199.ScalarHull

/-! ## Cofinality under finite filtrations -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing _root_.Cardinal

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every infinite rank in the reference set is bounded by an attained rank. -/
def SectionRanksCofinal (reference : Cardinal.{u} → Prop) (R M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ c, reference c → ℵ₀ ≤ c → ∃ d ≥ c, SectionRank R M d

/-- Finiteness of the semisimple sections follows if all attained ranks are finite. -/
theorem finiteSemisimpleSections_of_no_infinite_rank
    (h : ∀ c, SectionRank R M c → c < ℵ₀) : FiniteSemisimpleSections R M := by
  intro C D hs
  have ht : Module.IsTorsionBySet R (C ⧸ D) (maximalIdeal R : Set R) := by
    intro x a
    apply Module.mem_annihilator.mp
    apply IsSemisimpleModule.jacobson_le_annihilator
    rw [ringJacobson_eq_maximalIdeal]
    exact a.property
  let : Module (R ⧸ maximalIdeal R) (C ⧸ D) := ht.module
  let : IsScalarTower R (R ⧸ maximalIdeal R) (C ⧸ D) := ht.isScalarTower
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have hr := h _ ((sectionRank_iff_residue _).mpr ⟨C, D, ht, rfl⟩)
  let k := R ⧸ maximalIdeal R
  let : Finite (Module.Basis.ofVectorSpaceIndex k (C ⧸ D)) :=
    (Module.Basis.finite_ofVectorSpaceIndex_of_rank_lt_aleph0 hr).to_subtype
  let : Module.Finite k (C ⧸ D) := Module.Finite.of_basis (Module.Basis.ofVectorSpace k (C ⧸ D))
  exact Module.Finite.trans (R ⧸ maximalIdeal R) (C ⧸ D)

/-- An injective linear map preserves attained ranks. -/
theorem sectionRank_of_injective (f : M →ₗ[R] N) (hf : Injective f)
    {c : Cardinal.{u}} (h : SectionRank R M c) : SectionRank R N c := by
  obtain ⟨C, D, ht, hr⟩ := (sectionRank_iff_residue c).mp h
  let : Module (R ⧸ maximalIdeal R) (C ⧸ D) := ht.module
  rw [← hr]
  exact sectionRank_of_residueSection ht
    (isModuleSection_of_injective_surjective (f.comp C.subtype)
      (hf.comp C.subtype_injective) D.mkQ D.mkQ_surjective)

/-- A rank in a quotient was already attained in the original module. -/
theorem sectionRank_of_surjective (f : M →ₗ[R] N) (hf : Surjective f)
    {c : Cardinal.{u}} (h : SectionRank R N c) : SectionRank R M c :=
  sectionRank_of_surjective_semilinear (RingHom.id R) surjective_id f hf h

theorem isDivisionRing_radical_quotient (R : Type u) [CommRing R] [IsLocalRing R] :
    IsDivisionRing (R ⧸ Ring.jacobson R) := by
  let T (I : Ideal R) : Prop := IsDivisionRing (R ⧸ I)
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  exact (congrArg T (ringJacobson_eq_maximalIdeal R)).mpr
    ⟨inferInstance, fun _ h => isUnit_iff_ne_zero.mpr h⟩

/-- Cutting a cofinal module along a submodule leaves one cofinal side. -/
theorem SectionRanksCofinal.cut {reference : Cardinal.{u} → Prop}
    (h : SectionRanksCofinal reference R M) (P : Submodule R M) :
    SectionRanksCofinal reference R P ∨ SectionRanksCofinal reference R (M ⧸ P) := by
  let : IsDivisionRing (R ⧸ Ring.jacobson R) := isDivisionRing_radical_quotient R
  by_contra hn
  push Not at hn
  have hP := hn.1
  have hQ := hn.2
  unfold SectionRanksCofinal at hP hQ
  push Not at hP hQ
  obtain ⟨a, ha, hai, hPa⟩ := hP
  obtain ⟨b, hb, hbi, hQb⟩ := hQ
  have href : reference (max a b) := by
    rcases le_total a b with hab | hba
    · simpa only [max_eq_right hab] using hb
    · simpa only [max_eq_left hba] using ha
  have hi : ℵ₀ ≤ max a b := hai.trans (le_max_left a b)
  obtain ⟨c, hc, hcr⟩ := h _ href hi
  obtain ⟨x, y, hx, hy, hxy⟩ := hcr.cut P
  have hxl : x < max a b :=
    (lt_of_not_ge fun hxa => hPa x hxa hx).trans_le (le_max_left a b)
  have hyl : y < max a b :=
    (lt_of_not_ge fun hyb => hQb y hyb hy).trans_le (le_max_right a b)
  exact (hxy ▸ add_lt_of_lt hi hxl hyl).not_ge hc

omit [IsLocalRing R] in
/-- Cyclic quotients of a scalar-ring quotient have finite semisimple sections. -/
theorem cyclic_finiteSemisimpleSections_of_annihilated (U : Ideal R)
    (hU : FiniteSemisimpleSections R (R ⧸ U))
    (h : Module.IsTorsionBySet R M (U : Set R)) :
    ∀ z : M, FiniteSemisimpleSections R (R ∙ z) := by
  intro z
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M z
  let g : (R ⧸ U) →ₗ[R] (R ∙ z) :=
    U.liftQ (f.codRestrict _ fun x => Submodule.smul_mem _ x (Submodule.mem_span_singleton_self z))
      fun a ha => Subtype.ext (h (x := z) (a := ⟨a, ha⟩))
  apply hU.of_surjective g
  intro x
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
  exact ⟨Ideal.Quotient.mk U r, Subtype.ext hr⟩

end DartLean.T102199.ScalarHull

/-! ## The three layers of a scalar kernel filtration -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing _root_.Cardinal

universe u

variable {B : Type u} [CommRing B] [IsLocalRing B]

/-- The submodule of the retraction kernel obtained by multiplying by the test ideal. -/
def middleLayer (U J : Ideal B) : Submodule B J :=
  Submodule.comap J.subtype (U * J : Ideal B)

/-- After multiplying by the test ideal twice, view the result inside the previous layer. -/
def bottomLayer (U J : Ideal B) : Submodule B (middleLayer U J) :=
  Submodule.comap (J.subtype.comp (middleLayer U J).subtype) (U * U * J : Ideal B)

omit [IsLocalRing B] in
/-- The test ideal annihilates the top layer. -/
theorem torsion_topLayer (U J : Ideal B) :
    Module.IsTorsionBySet B (J ⧸ middleLayer U J) (U : Set B) := by
  intro x a
  obtain ⟨y, rfl⟩ := (middleLayer U J).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_mul a.property y.property)

omit [IsLocalRing B] in
/-- The test ideal annihilates the middle quotient. -/
theorem torsion_middleLayer (U J : Ideal B) :
    Module.IsTorsionBySet B (middleLayer U J ⧸ bottomLayer U J) (U : Set B) := by
  intro x a
  obtain ⟨y, rfl⟩ := (bottomLayer U J).mkQ_surjective x
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (a : B) * (y : J).val ∈ U * U * J
  rw [mul_assoc]
  exact Ideal.mul_mem_mul a.property y.property

omit [IsLocalRing B] in
/-- The original kernel annihilates the bottom when the fourfold product vanishes. -/
theorem torsion_bottomLayer (U J : Ideal B) (h : U * U * J * J = ⊥) :
    Module.IsTorsionBySet B (bottomLayer U J) (J : Set B) := by
  intro x a
  have hm := Ideal.mul_mem_mul (I := U * U * J) (J := J) x.property a.property
  rw [h] at hm
  have hz : ((x : middleLayer U J) : J).val * (a : B) = 0 := hm
  exact Subtype.ext (Subtype.ext (Subtype.ext (by
    change (a : B) * ((x : middleLayer U J) : J).val = 0
    rw [mul_comm, hz])))

omit [IsLocalRing B] in
/-- Representatives of all scalar actions lift through a ring map approximating modulo
an annihilating ideal. -/
theorem exists_same_action_of_annihilated {A X : Type u} [CommRing A] [AddCommGroup X]
    [Module B X] (i : A →+* B) (U : Ideal B)
    (hi : ∀ b : B, ∃ a : A, b - i a ∈ U)
    (hX : Module.IsTorsionBySet B X (U : Set B)) :
    ∀ b : B, ∃ a : A, ∀ x : X, b • x = i a • x := by
  intro b
  obtain ⟨a, ha⟩ := hi b
  exact ⟨a, fun x => sub_eq_zero.mp (by
    rw [← sub_smul]
    exact hX (x := x) (a := ⟨_, ha⟩))⟩

private theorem sectionRank_of_annihilated {A X : Type u} [CommRing A] [IsLocalRing A]
    [AddCommGroup X] [Module A X] [Module B X] [Algebra A B]
    [IsLocalHom (algebraMap A B)] (hp : Surjective (ResidueField.map (algebraMap A B)))
    (hcompat : ∀ (a : A) (x : X), algebraMap A B a • x = a • x)
    (U : Ideal B) (hU : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ U)
    (hX : Module.IsTorsionBySet B X (U : Set B)) {c : Cardinal.{u}} (hc : SectionRank A X c) :
    SectionRank B X c := by
  refine sectionRank_of_same_action (algebraMap A B) hp hcompat (fun b => ?_) hc
  obtain ⟨a, ha⟩ := exists_same_action_of_annihilated (algebraMap A B) U hU hX b
  exact ⟨a, fun x => (ha x).trans (hcompat a x)⟩

/-- Transfer large ranks along the lower filtration, when the test ideal and the
retraction kernel both leave only the lower scalar action on their respective layers. -/
theorem sectionRank_ge_of_lower_filtration {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hp : Surjective (ResidueField.map (algebraMap A B))) (U J : Ideal B)
    (hU : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ U)
    (hJ : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ J)
    (hmul : U * U * J * J = ⊥) {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hr : SectionRank A (J.restrictScalars A) c) : ∃ d ≥ c, SectionRank B J d := by
  let : IsDivisionRing (A ⧸ Ring.jacobson A) := isDivisionRing_radical_quotient A
  let L := middleLayer U J
  let K := bottomLayer U J
  let LA : Submodule A (J.restrictScalars A) := L.restrictScalars A
  let : AddCommGroup LA := Submodule.addCommGroup LA
  let : Module A LA := Submodule.module LA
  let KA : Submodule A LA := K.restrictScalars A
  let : AddCommGroup KA := Submodule.addCommGroup KA
  let : Module A KA := Submodule.module KA
  obtain ⟨x, y, hx, hy, hxy⟩ := hr.cut LA
  obtain ⟨a, b, ha, hb, hab⟩ := hx.cut KA
  have hcover : c ≤ a ∨ c ≤ b ∨ c ≤ y := by
    by_contra hn
    push Not at hn
    have hh := add_lt_of_lt hc (add_lt_of_lt hc hn.1 hn.2.1) hn.2.2
    exact (by rw [hab, hxy] at hh; exact lt_irrefl _ hh)
  rcases hcover with hca | hcb | hcy
  · let : Module A K := Submodule.module KA
    change SectionRank A K a at ha
    have hcompat (r : A) (x : K) : algebraMap A B r • x = r • x :=
      Subtype.ext (Subtype.ext (Subtype.ext (by
        change algebraMap A B r * ((x : L) : J).val = r • ((x : L) : J).val
        exact (Algebra.smul_def _ _).symm)))
    have hh : SectionRank B K a := sectionRank_of_annihilated (X := ↥K) hp hcompat J hJ
      (torsion_bottomLayer U J hmul) ha
    exact ⟨a, hca, sectionRank_of_injective (L.subtype.comp K.subtype)
      (L.subtype_injective.comp K.subtype_injective) hh⟩
  · have hh : SectionRank A (L ⧸ K) b := sectionRank_of_injective
      (Submodule.Quotient.restrictScalarsEquiv A K).toLinearMap
      (Submodule.Quotient.restrictScalarsEquiv A K).injective hb
    have hh' : SectionRank B (L ⧸ K) b := sectionRank_of_annihilated hp
      (IsScalarTower.algebraMap_smul B) U hU
      (torsion_middleLayer U J) hh
    exact ⟨b, hcb, sectionRank_of_injective L.subtype L.subtype_injective
      (sectionRank_of_surjective K.mkQ K.mkQ_surjective hh')⟩
  · have hh : SectionRank A (J ⧸ L) y := sectionRank_of_injective
      (Submodule.Quotient.restrictScalarsEquiv A L).toLinearMap
      (Submodule.Quotient.restrictScalarsEquiv A L).injective hy
    have hh' : SectionRank B (J ⧸ L) y := sectionRank_of_annihilated hp
      (IsScalarTower.algebraMap_smul B) U hU
      (torsion_topLayer U J) hh
    exact ⟨y, hcy, sectionRank_of_surjective L.mkQ L.mkQ_surjective hh'⟩

omit [IsLocalRing B] in
/-- Finiteness of semisimple sections of principal ideals in the bottom layer gives
the same finiteness on its cyclic submodules. -/
theorem cyclic_finiteSemisimpleSections_bottomLayer (U J : Ideal B)
    (h : ∀ y ∈ U * U * J, FiniteSemisimpleSections B (Ideal.span {y})) :
    letI : AddCommGroup (bottomLayer U J) := Submodule.addCommGroup _
    letI : Module B (bottomLayer U J) := Submodule.module _
    ∀ z : bottomLayer U J, FiniteSemisimpleSections B (B ∙ z) := by
  let : AddCommGroup (bottomLayer U J) := Submodule.addCommGroup _
  let : Module B (bottomLayer U J) := Submodule.module _
  intro z
  let f := J.subtype.comp ((middleLayer U J).subtype.comp (bottomLayer U J).subtype)
  have hf : Injective f :=
    J.subtype_injective.comp ((middleLayer U J).subtype_injective.comp
      (bottomLayer U J).subtype_injective)
  have hmap : (B ∙ z).map f = Ideal.span {f z} := by
    rw [Submodule.map_span, Set.image_singleton]
  let g : (B ∙ z) →ₗ[B] Ideal.span {f z} :=
    LinearMap.codRestrict _ (f.domRestrict (B ∙ z)) fun x =>
      hmap ▸ Submodule.mem_map_of_mem x.property
  exact (h (f z) z.property).of_injective g fun x y hxy =>
    Subtype.ext (hf (congrArg (fun z : Ideal.span {f z} => (z : B)) hxy))

end DartLean.T102199.ScalarHull

/-! ## The scalar surjection theorem -/

namespace DartLean.T102199.ScalarHull

open Function IsLocalRing _root_.Cardinal

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E] {ι : ResidueField A →ₗ[A] E}
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

omit [IsLocalRing A] in
private theorem cyclicSections_of_section
    (hN : ∀ z : N, FiniteSemisimpleSections A (A ∙ z))
    (h : IsModuleSection A M N) (z : M) : FiniteSemisimpleSections A (A ∙ z) := by
  obtain ⟨C, D, ⟨e⟩⟩ := h
  obtain ⟨x, hx⟩ := D.mkQ_surjective (e z)
  let f : (A ∙ x) →ₗ[A] (A ∙ (x : N)) :=
    LinearMap.codRestrict _ (C.subtype.domRestrict (A ∙ x)) fun y => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
      exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hf : Injective f := fun y y' hyy' =>
    Subtype.ext (C.subtype_injective (congrArg (fun z : A ∙ (x : N) => (z : N)) hyy'))
  let hC := (hN (x : N)).of_injective f hf
  let q := e.symm.toLinearMap.comp D.mkQ
  have hqx : q x = z := by
    change e.symm (D.mkQ x) = z
    rw [hx, e.symm_apply_apply]
  let g : (A ∙ x) →ₗ[A] (A ∙ z) :=
    LinearMap.codRestrict _ (q.domRestrict (A ∙ x)) fun y => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
      refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
      change a • z = q y
      rw [← hqx, ← map_smul, ha]
  apply hC.of_surjective g
  intro y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
  refine ⟨⟨a • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)⟩,
    Subtype.ext ?_⟩
  change q (a • x) = y
  rw [map_smul, hqx, ha]

private theorem sectionRank_of_moduleSection {c : Cardinal.{u}} (hc : SectionRank A M c)
    (h : IsModuleSection A M N) : SectionRank A N c := by
  obtain ⟨C, D, ⟨e⟩⟩ := h
  exact sectionRank_of_injective C.subtype C.subtype_injective
    (sectionRank_of_surjective D.mkQ D.mkQ_surjective
      (sectionRank_of_injective e.toLinearMap e.injective hc))

private theorem isModuleSection_dual_regular (hι : IsInjectiveHull ι)
    (h : IsModuleSection A M A) : IsModuleSection A (M →ₗ[A] E) E := by
  obtain ⟨C, D, ⟨e⟩⟩ := h
  obtain ⟨P, Q, ⟨f⟩⟩ := exists_equiv_dualSection (S := A) hι.injective_module C D
  let d := LinearMap.ringLmapEquivSelf A A E
  let eD : (M →ₗ[A] E) ≃ₗ[A] (C ⧸ D) →ₗ[A] E :=
    e.arrowCongr (LinearEquiv.refl A E)
  exact isModuleSection_of_injective_surjective (d.toLinearMap.comp P.subtype)
    (d.injective.comp P.subtype_injective)
    (eD.symm.toLinearMap.comp (f.toLinearMap.comp Q.mkQ))
    (eD.symm.surjective.comp (f.surjective.comp Q.mkQ_surjective))

private theorem dual_rank_lower (hι : IsInjectiveHull ι)
    (I : Ideal A) (hI : I = maximalIdeal A)
    (V : Type u) [AddCommGroup V] [Module A V] [Module (A ⧸ I) V] [IsScalarTower A (A ⧸ I) V] :
    ∃ h : Module.IsTorsionBySet A (V →ₗ[A] E) (I : Set A),
      letI := h.module
      Module.rank (A ⧸ I) V ≤ Module.rank (A ⧸ I) (V →ₗ[A] E) := by
  subst I
  let K := A ⧸ maximalIdeal A
  let h := torsion_dual (E := E) (Ideal.isTorsionBySet_of_isScalarTower (maximalIdeal A) V)
  let : Module K (V →ₗ[A] E) := h.module
  let : IsScalarTower A K (V →ₗ[A] E) := h.isScalarTower
  let : Field K := Ideal.Quotient.field _
  let d := (residueDualEquiv hι (M := V)).extendScalarsOfSurjective
    (Ideal.Quotient.mk_surjective (I := maximalIdeal A))
  refine ⟨h, ?_⟩
  rw [d.rank_eq]
  let b := Module.Basis.ofVectorSpace K V
  rw [← b.mk_eq_rank'']
  exact b.linearIndependent_coord.cardinal_le_rank

/-- A cofinal layer whose cyclic submodules and cyclic dual submodules have finite
semisimple sections contradicts strict growth from the dual back to the reference ranks. -/
private theorem not_cofinal_of_cyclic (hι : IsInjectiveHull ι)
    {reference : Cardinal.{u} → Prop}
    (href : ∃ c, reference c ∧ ℵ₀ ≤ c)
    (hback : ∀ c, SectionRank A E c → ℵ₀ ≤ c → ∃ d > c, reference d)
    (hfirst : ∀ c, reference c → ℵ₀ ≤ c → ∃ d > c, reference d)
    (hM : IsModuleSection A M A)
    (hcyc : ∀ x : M, FiniteSemisimpleSections A (A ∙ x))
    (hcomm : ∀ f g : Module.End A E, f * g = g * f) :
    ¬ SectionRanksCofinal reference A M := by
  intro hcofinal
  let : IsDivisionRing (A ⧸ Ring.jacobson A) := isDivisionRing_radical_quotient A
  have hdual := isModuleSection_dual_regular hι hM
  have hE (z : E) : FiniteSemisimpleSections A (A ∙ z) :=
    finiteSemisimpleSections_of_eval hι
      (bijective_applyₗ_of_fg hι hcomm (Submodule.fg_span_singleton z)).surjective
  obtain ⟨c, hc, hbound⟩ := exists_sectionRank_dual_bound (S := A)
    hι.injective_module hcyc (cyclicSections_of_section hE hdual)
    (dual_rank_lower hι _ (ringJacobson_eq_maximalIdeal A))
  have hgrow : ∃ d > max ℵ₀ c, reference d := by
    by_cases h : ℵ₀ ≤ c
    · rw [max_eq_right h]
      exact hback c (sectionRank_of_moduleSection hc hdual) h
    · rw [max_eq_left (le_of_not_ge h)]
      obtain ⟨d, hd, hdi⟩ := href
      obtain ⟨a, ha, har⟩ := hfirst d hd hdi
      exact ⟨a, hdi.trans_lt ha, har⟩
  obtain ⟨d, hd, hdr⟩ := hgrow
  obtain ⟨r, hr, hrr⟩ := hcofinal d hdr ((le_max_left ℵ₀ c).trans hd.le)
  exact hd.not_ge (hr.trans (hbound r hrr))

namespace Hull

variable (E₀ : Hull A) [IsMulCommutative E₀.End] [IsLocalRing E₀.End]

local instance : CommRing E₀.End := IsMulCommutative.instCommRing

variable (D : Hull E₀.End) [IsMulCommutative D.End] [IsLocalRing D.End]

local instance : CommRing D.End := IsMulCommutative.instCommRing

variable (H : Hull D.End) [IsMulCommutative H.End] [IsLocalRing H.End]

local instance : CommRing H.End := IsMulCommutative.instCommRing

/-- The lower test transfers cofinal ranks to the kernel with the higher scalar action.
The upper test then gives a layer to which the maximal-block bound applies. -/
theorem finiteSemisimpleSections_of_kernelTests
    (β : A →+* E₀.End) (hβ : Surjective β)
    (γ : A →+* H.End) (hγ : Surjective γ)
    {p : D.End →+* E₀.End} {p' : H.End →+* D.End}
    (hp : LeftInverse p (algebraMap E₀.End D.End))
    (hp' : LeftInverse p' (algebraMap D.End H.End))
    (tests : KernelTests E₀ D H p p') :
    FiniteSemisimpleSections A A := by
  apply finiteSemisimpleSections_of_no_infinite_rank
  intro c hc
  by_contra hn
  have hci : ℵ₀ ≤ c := le_of_not_gt hn
  let J := RingHom.ker p
  let reference : Cardinal.{u} → Prop := SectionRank A A
  have hforward (k : Cardinal.{u}) (hk : reference k) (hki : ℵ₀ ≤ k) :
      ∃ l > k, SectionRank E₀.End E₀.End l := by
    obtain ⟨a, ha, har⟩ := exists_sectionRank_dual_gt E₀.isHull hk hki
    let d := LinearMap.ringLmapEquivSelf A A E₀.Carrier
    have hr : SectionRank A E₀.Carrier a := sectionRank_of_injective d.toLinearMap d.injective har
    obtain ⟨b, hb, hbr⟩ := exists_sectionRank_endDual_gt E₀.isHull hr (hki.trans ha.le)
    exact ⟨b, ha.trans hb, hbr⟩
  have hfirst (k : Cardinal.{u}) (hk : reference k) (hki : ℵ₀ ≤ k) :
      ∃ l > k, reference l := by
    obtain ⟨l, hl, hlr⟩ := hforward k hk hki
    exact ⟨l, hl, sectionRank_of_surjective_semilinear β hβ β.toSemilinearMap hβ hlr⟩
  have hback (k : Cardinal.{u}) (hk : SectionRank D.End H.Carrier k) (hki : ℵ₀ ≤ k) :
      ∃ l > k, reference l := by
    obtain ⟨l, hl, hlr⟩ := exists_sectionRank_endDual_gt H.isHull hk hki
    exact ⟨l, hl, sectionRank_of_surjective_semilinear γ hγ γ.toSemilinearMap hγ hlr⟩
  obtain ⟨Ul, hUl, hUls⟩ := tests.lower_filtration E₀ D H
  have hJ (d : D.End) : ∃ b : E₀.End, d - algebraMap E₀.End D.End b ∈ J := by
    refine ⟨p d, ?_⟩
    change p (d - algebraMap E₀.End D.End (p d)) = 0
    rw [map_sub, hp (p d), sub_self]
  let : IsLocalHom (algebraMap E₀.End D.End) := algebraMap_end_isLocalHom D.isHull
  have hJcof : SectionRanksCofinal reference D.End J := by
    intro k hk hki
    obtain ⟨a, ha, har⟩ := hforward k hk hki
    obtain ⟨b, hb, hbr⟩ := exists_sectionRank_retractionKer_gt D.isHull p hp har
      (hki.trans ha.le)
    obtain ⟨d, hd, hdr⟩ := sectionRank_ge_of_lower_filtration
      (residueMap_end_surjective D.isHull) Ul J hUls hJ hUl
      ((hki.trans ha.le).trans hb.le) hbr
    exact ⟨d, (ha.le.trans hb.le).trans hd, hdr⟩
  obtain ⟨U, hU, hbottom⟩ := tests.upper_filtration E₀ D H hp'
  let L := middleLayer U J
  let K := bottomLayer U J
  let : AddCommGroup K := Submodule.addCommGroup K
  let : Module D.End K := Submodule.module K
  rcases hJcof.cut L with hL | ht
  · rcases hL.cut K with hb | hm
    · exact (not_cofinal_of_cyclic H.isHull ⟨c, hc, hci⟩ hback hfirst
        (isModuleSection_of_injective_surjective
          (J.subtype.comp (L.subtype.comp K.subtype))
          (J.subtype_injective.comp (L.subtype_injective.comp K.subtype_injective))
          LinearMap.id surjective_id)
        (cyclic_finiteSemisimpleSections_bottomLayer U J hbottom) mul_comm) hb
    · exact (not_cofinal_of_cyclic H.isHull ⟨c, hc, hci⟩ hback hfirst
        (isModuleSection_of_injective_surjective (J.subtype.comp L.subtype)
          (J.subtype_injective.comp L.subtype_injective) K.mkQ K.mkQ_surjective)
        (cyclic_finiteSemisimpleSections_of_annihilated U hU (torsion_middleLayer U J))
        mul_comm) hm
  · exact (not_cofinal_of_cyclic H.isHull ⟨c, hc, hci⟩ hback hfirst
      (isModuleSection_of_injective_surjective J.subtype J.subtype_injective L.mkQ L.mkQ_surjective)
      (cyclic_finiteSemisimpleSections_of_annihilated U hU (torsion_topLayer U J))
      mul_comm) ht

end Hull

/-- A commutative local ring surjecting onto the endomorphism ring of its residue-field
injective hull has finite semisimple sections. -/
theorem finiteSemisimpleSections_of_end_surjection (hι : IsInjectiveHull ι)
    (β : A →+* Module.End A E) (hβ : Surjective β) :
    FiniteSemisimpleSections A A := by
  let E₀ : Hull A := ⟨E, ι, hι⟩
  let : Nontrivial E₀.Carrier := hι.injective_map.nontrivial
  let : IsMulCommutative E₀.End := E₀.end_comm β hβ
  let : CommRing E₀.End := IsMulCommutative.instCommRing
  let : IsLocalRing E₀.End := IsLocalRing.of_surjective' β hβ
  let D := Hull.choose E₀.End
  let t := Hull.Twist.choose E₀ D β hβ
  let q := t.mapEnd hβ
  have hq : Surjective q := t.mapEnd_surjective hβ
  let : IsMulCommutative D.End := D.end_comm q hq
  let : CommRing D.End := IsMulCommutative.instCommRing
  let : IsLocalRing D.End := IsLocalRing.of_surjective' q hq
  let H := Hull.choose D.End
  let s := Hull.Twist.choose D H q hq
  let r := s.mapEnd hq
  have hr : Surjective r := s.mapEnd_surjective hq
  let : IsMulCommutative H.End := H.end_comm r hr
  let : CommRing H.End := IsMulCommutative.instCommRing
  let : IsLocalRing H.End := IsLocalRing.of_surjective' r hr
  obtain ⟨j, hj⟩ := E₀.exists_endLinearEmbedding D
  obtain ⟨j', hj'⟩ := D.exists_endLinearEmbedding H
  obtain ⟨tests⟩ := E₀.exists_kernelTests D H j hj j' hj' β hβ
  exact E₀.finiteSemisimpleSections_of_kernelTests D H β hβ (r.comp (q.comp β))
    (hr.comp (hq.comp hβ)) (E₀.retraction_algebraMap j hj) (D.retraction_algebraMap j' hj') tests

end DartLean.T102199.ScalarHull
