module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.Modules.SemisimpleSections
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Semisimple section ranks and duality -/

/-! ## Assembling irredundant families of dual maps

A block supplies maps supported beyond the earlier domains, with independent
restrictions modulo the earlier maps. Such blocks can be combined without
choosing a cofinal sequence of cardinals.
-/

namespace DartLean.T102199

universe u v w a

variable {R : Type u} [Ring R] {S : Type*} [Ring S]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {E : Type w} [AddCommGroup E] [Module R E]

/-- Restricting a map to a smaller domain as a linear map on the dual. -/
def restrictDual (A : Submodule R M) (f : M →ₗ[R] E) : A →ₗ[R] E :=
  f.comp A.subtype

/-- A family is irredundant if none of its members belongs to the span of
the remaining members. -/
def IsIrredundant {N : Type*} [AddCommGroup N] [Module R N] (S : Set N) : Prop :=
  ∀ x ∈ S, x ∉ Submodule.span R (S \ {x})

/-- Radical multiples cannot make an irredundant generator redundant.
The coefficient of the selected generator moves to the left as a unit. -/
theorem IsIrredundant.not_mem_span_diff_sup_radical {X : Set M}
    (hX : IsIrredundant (R := R) X) {x : M} (hx : x ∈ X) :
    x ∉ Submodule.span R (X \ {x}) ⊔ Ring.jacobson R • Submodule.span R X := by
  let C := Submodule.span R (X \ {x})
  let J := Ring.jacobson R
  have hspan : Submodule.span R X ≤ C ⊔ Submodule.span R {x} := by
    refine Submodule.span_le.mpr fun y hy => ?_
    by_cases h : y = x
    · subst y
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hy, h⟩)
  have hmul : J • Submodule.span R X ≤ C ⊔ J • Submodule.span R {x} := by
    refine Submodule.smul_le.mpr fun r hr y hy => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hspan hy)
    rw [smul_add]
    exact Submodule.add_mem_sup (C.smul_mem r ha) (Submodule.smul_mem_smul hr hb)
  intro h
  have h' := (sup_le le_sup_left hmul) h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h'
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_smul_span_singleton.mp hb
  have hmem : (1 - r) • x ∈ C := by
    rwa [sub_smul, one_smul, show x - r • x = a from (eq_sub_of_add_eq hab).symm]
  obtain ⟨u, hu⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hr).exists_left_inv
  apply hX x hx
  have := C.smul_mem u hmem
  rwa [← mul_smul, hu, one_smul] at this

/-- Every irredundant family gives an independent family in the radical top
of its span, over the residue division ring. -/
theorem IsIrredundant.linearIndependent_in_radical_top
    [IsDivisionRing (R ⧸ Ring.jacobson R)] {X : Set M}
    (hX : IsIrredundant (R := R) X) :
    let C := Submodule.span R X
    let D : Submodule R C := Ring.jacobson R • ⊤
    let hD : Module.IsTorsionBySet R (C ⧸ D) (Ring.jacobson R : Set R) := by
      rintro q ⟨r, hr⟩
      induction q using Submodule.Quotient.induction_on with
      | H a =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
    letI := hD.module
    LinearIndependent (R ⧸ Ring.jacobson R)
      (fun x : X => D.mkQ ⟨x, Submodule.subset_span x.property⟩) := by
  intro C D hD
  let _ := (inferInstance : IsDivisionRing (R ⧸ Ring.jacobson R)).toDivisionRing
  let _ := hD.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
  let q := Ring.jacobson R
  let f : (C ⧸ D) →ₛₗ[Ideal.Quotient.mk q] (C ⧸ D) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => (TauCeti.quotient_mk_smul_of_isScalarTower _ _).symm }
  let v (x : X) : C := ⟨x, Submodule.subset_span x.property⟩
  let z (x : X) := D.mkQ (v x)
  rw [linearIndependent_iff_notMem_span]
  intro x hx
  change f (z x) ∈ _ at hx
  let G := Submodule.span R (v '' (Set.univ \ {x}))
  let A := G.map D.mkQ
  have hmap : A.map f = Submodule.span (R ⧸ q) (z '' (Set.univ \ {x})) := by
    change (Submodule.map D.mkQ (Submodule.span R (v '' (Set.univ \ {x})))).map f = _
    rw [Submodule.map_span, Submodule.map_span, ← Set.image_comp, ← Set.image_comp]
    rfl
  have hzx : z x ∈ A := by
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    exact (show y = z x from hyx) ▸ hy
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hzx
  have hyR : (y : M) ∈ Submodule.span R (X \ {(x : M)}) := by
    have hle : G.map C.subtype ≤ Submodule.span R (X \ {(x : M)}) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.property, fun h => ha.2 (Subtype.ext h)⟩
    exact hle (Submodule.mem_map_of_mem hy)
  have hdiff : v x - y ∈ D := by
    rw [← D.ker_mkQ, LinearMap.mem_ker, map_sub, hyx, sub_self]
  have hdiffR := (Submodule.mem_smul_top_iff q C (v x - y)).mp hdiff
  have hmem := Submodule.add_mem_sup hyR hdiffR
  exact hX.not_mem_span_diff_sup_radical x.property
    (by simpa only [Submodule.coe_sub, v, add_sub_cancel] using hmem)

/-- A domain extension with a set of generators and a set of new dual maps.
The injection bounds the number of new generators by the number of maps. -/
structure DualBlock where
  domain : Submodule R M
  generators : Set M
  maps : Set (M →ₗ[R] E)
  generators_mem : generators ⊆ domain
  count : Nonempty (generators ↪ maps)

namespace DualBlock

variable [Module S E] [SMulCommClass R S E]

variable (R M E S)

/-- A chain of dual blocks. Each block is generated over the preceding domains
by its designated generators. -/
structure IsAdmissible (B : Set (DualBlock (R := R) (M := M) (E := E))) : Prop where
  chain : IsChain (fun X Y => X.domain < Y.domain) B
  generated : ∀ X ∈ B, X.domain ≤ Submodule.span R
    (⋃ Y : {Y // Y ∈ B ∧ Y.domain ≤ X.domain}, Y.val.generators)
  vanish : ∀ X ∈ B, ∀ Y ∈ B, X.domain < Y.domain →
    ∀ g ∈ Y.maps, restrictDual X.domain g = 0
  independent : ∀ X ∈ B, ∀ f ∈ X.maps, restrictDual X.domain f ∉ Submodule.span S
    (restrictDual X.domain '' ((⋃ Y : {Y // Y ∈ B ∧ Y.domain < X.domain}, Y.val.maps) ∪
      (X.maps \ {f})))

variable {R M E S}

theorem exists_maximal :
    ∃ B, Maximal (IsAdmissible (R := R) (M := M) (E := E) (S := S)) B := by
  classical
  refine zorn_subset {B | IsAdmissible (R := R) (S := S) (M := M) (E := E) B} ?_
  intro C hC hchain
  refine ⟨⋃₀ C, ?_, fun B hB => Set.subset_sUnion_of_mem hB⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX Y hY hne
    obtain ⟨A, hA, hXA⟩ := Set.mem_sUnion.mp hX
    obtain ⟨B, hB, hYB⟩ := Set.mem_sUnion.mp hY
    rcases hchain.total hA hB with h | h
    · exact (hC hB).chain (h hXA) hYB hne
    · exact (hC hA).chain hXA (h hYB) hne
  · intro X hX
    obtain ⟨A, hA, hXA⟩ := Set.mem_sUnion.mp hX
    refine ((hC hA).generated X hXA).trans (Submodule.span_mono ?_)
    rintro x hx
    obtain ⟨Y, hy⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨Y.val, Set.mem_sUnion_of_mem Y.property.1 hA, Y.property.2⟩, hy⟩
  · intro X hX Y hY hXY
    obtain ⟨A, hA, hXA⟩ := Set.mem_sUnion.mp hX
    obtain ⟨B, hB, hYB⟩ := Set.mem_sUnion.mp hY
    rcases hchain.total hA hB with h | h
    · exact (hC hB).vanish X (h hXA) Y hYB hXY
    · exact (hC hA).vanish X hXA Y (h hYB) hXY
  · intro X hX f hf hspan
    obtain ⟨A, hA, hXA⟩ := Set.mem_sUnion.mp hX
    let s (B : C) : Set (X.domain →ₗ[R] E) :=
      restrictDual X.domain '' ((⋃ Y : {Y // Y ∈ B.val ∧ Y.domain < X.domain}, Y.val.maps) ∪
        (X.maps \ {f}))
    have hsle {A B : C} (hAB : A.val ⊆ B.val) : s A ⊆ s B := by
      apply Set.image_mono
      intro g hg
      rcases hg with hg | hg
      · obtain ⟨Y, hY⟩ := Set.mem_iUnion.mp hg
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨Y.val, hAB Y.property.1, Y.property.2⟩, hY⟩)
      · exact Or.inr hg
    have hdir : Directed (· ≤ ·) fun B : C => Submodule.span S (s B) := fun A B => by
      rcases hchain.total A.property B.property with h | h
      · exact ⟨B, Submodule.span_mono (hsle h), le_rfl⟩
      · exact ⟨A, le_rfl, Submodule.span_mono (hsle h)⟩
    have hsubset :
        restrictDual X.domain '' ((⋃ Y : {Y // Y ∈ ⋃₀ C ∧ Y.domain < X.domain}, Y.val.maps) ∪
          (X.maps \ {f})) ⊆ ⋃ B : C, s B := by
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with hg | hg
      · obtain ⟨Y, hY⟩ := Set.mem_iUnion.mp hg
        obtain ⟨B, hB, hYB⟩ := Set.mem_sUnion.mp Y.property.1
        exact Set.mem_iUnion.mpr ⟨⟨B, hB⟩, ⟨g,
          Or.inl (Set.mem_iUnion.mpr ⟨⟨Y.val, hYB, Y.property.2⟩, hY⟩), rfl⟩⟩
      · exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, ⟨g, Or.inr hg, rfl⟩⟩
    have hm := Submodule.span_mono hsubset hspan
    rw [Submodule.span_iUnion] at hm
    have : Nonempty C := ⟨⟨A, hA⟩⟩
    obtain ⟨B, hB⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hm
    rcases hchain.total hA B.property with h | h
    · exact (hC B.property).independent X (h hXA) f hf hB
    · have hle : Submodule.span S (s B) ≤ Submodule.span S (s ⟨A, hA⟩) :=
        Submodule.span_mono (hsle (A := B) (B := ⟨A, hA⟩) h)
      have h' : restrictDual X.domain f ∈ Submodule.span S (s ⟨A, hA⟩) := hle hB
      exact (hC hA).independent X hXA f hf h'

variable {B : Set (DualBlock (R := R) (M := M) (E := E))}

theorem IsAdmissible.irredundant (hB : IsAdmissible R S M E B) :
    IsIrredundant (R := S) (⋃ X : B, X.val.maps) := by
  intro f hf hfspan
  obtain ⟨X, hfX⟩ := Set.mem_iUnion.mp hf
  let Z := (⋃ Y : {Y // Y ∈ B ∧ Y.domain < X.val.domain}, Y.val.maps) ∪
    (X.val.maps \ {f})
  let P := Submodule.span S (restrictDual X.val.domain '' Z)
  apply hB.independent X.val X.property f hfX
  change restrictDual X.val.domain f ∈ P
  refine Submodule.span_induction (p := fun g _ => restrictDual X.val.domain g ∈ P)
    ?_ ?_ ?_ ?_ hfspan
  · intro g hg
    obtain ⟨Y, hgY⟩ := Set.mem_iUnion.mp hg.1
    by_cases h : Y.val = X.val
    · exact Submodule.subset_span ⟨g, Or.inr ⟨h ▸ hgY, hg.2⟩, rfl⟩
    · rcases hB.chain Y.property X.property h with h | h
      · exact Submodule.subset_span ⟨g,
          Or.inl (Set.mem_iUnion.mpr ⟨⟨Y.val, Y.property, h⟩, hgY⟩), rfl⟩
      · rw [hB.vanish X.val X.property Y.val Y.property h g hgY]
        exact zero_mem _
  · exact zero_mem _
  · intro g h _ _ hg hh
    exact P.add_mem hg hh
  · intro a g _ hg
    exact P.smul_mem a hg

theorem IsAdmissible.maps_disjoint (hB : IsAdmissible R S M E B)
    {X Y : DualBlock (R := R) (M := M) (E := E)}
    (hX : X ∈ B) (hY : Y ∈ B) (hne : X ≠ Y) : Disjoint X.maps Y.maps := by
  rw [Set.disjoint_left]
  intro f hfX hfY
  rcases hB.chain hX hY hne with h | h
  · apply hB.independent X hX f hfX
    rw [hB.vanish X hX Y hY h f hfY]
    exact zero_mem _
  · apply hB.independent Y hY f hfY
    rw [hB.vanish Y hY X hX h f hfX]
    exact zero_mem _

theorem IsAdmissible.generator_card_le (hB : IsAdmissible R S M E B) :
    Cardinal.lift.{w} (Cardinal.mk (↥(⋃ X : B, X.val.generators))) ≤
      Cardinal.mk (↥(⋃ X : B, X.val.maps)) := by
  classical
  let Z : Set M := ⋃ X : B, X.val.generators
  let F : Set (M →ₗ[R] E) := ⋃ X : B, X.val.maps
  choose b hb using fun z : Z => Set.mem_iUnion.mp z.property
  let inj (X : B) : X.val.generators ↪ X.val.maps := X.val.count.some
  let f (z : Z) : F :=
    ⟨(inj (b z) ⟨z.val, hb z⟩).val,
      Set.mem_iUnion.mpr ⟨b z, (inj (b z) ⟨z.val, hb z⟩).property⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    have hb' : b x = b y := by
      apply Subtype.ext
      by_contra hn
      exact (Set.disjoint_left.mp (hB.maps_disjoint (b x).property (b y).property hn))
        (inj (b x) ⟨x.val, hb x⟩).property
        ((congrArg Subtype.val he).symm ▸ (inj (b y) ⟨y.val, hb y⟩).property)
    apply Subtype.ext
    have key {U V : B} (h : U = V) (x : U.val.generators) (y : V.val.generators)
        (he : (inj U x).val = (inj V y).val) : x.val = y.val := by
      subst V
      exact congrArg Subtype.val ((inj U).injective (Subtype.ext he))
    exact key hb' ⟨x.val, hb x⟩ ⟨y.val, hb y⟩ (congrArg Subtype.val he)
  rw [← Cardinal.lift_umax.{v, w}, ← Cardinal.lift_id'.{v, w} (Cardinal.mk (↥F))]
  exact Cardinal.lift_mk_le_lift_mk_of_injective hf

theorem IsAdmissible.insert_after (hB : IsAdmissible R S M E B)
    {X : DualBlock (R := R) (M := M) (E := E)}
    (hafter : ∀ Y ∈ B, Y.domain < X.domain)
    (hgen : X.domain ≤ Submodule.span R ((⋃ Y : B, Y.val.generators) ∪ X.generators))
    (hvan : ∀ Y ∈ B, ∀ f ∈ X.maps, restrictDual Y.domain f = 0)
    (hind : ∀ f ∈ X.maps, restrictDual X.domain f ∉ Submodule.span S
      (restrictDual X.domain '' ((⋃ Y : B, Y.val.maps) ∪ (X.maps \ {f})))) :
    IsAdmissible R S M E (insert X B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y hY Z hZ hne
    rcases Set.mem_insert_iff.mp hY with rfl | hy
    · rcases Set.mem_insert_iff.mp hZ with rfl | hz
      · exact (hne rfl).elim
      · exact Or.inr (hafter Z hz)
    · rcases Set.mem_insert_iff.mp hZ with rfl | hz
      · exact Or.inl (hafter Y hy)
      · exact hB.chain hy hz hne
  · intro Y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · refine hgen.trans (Submodule.span_mono ?_)
      intro y hy
      rcases hy with hy | hy
      · obtain ⟨Z, hz⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨⟨Z.val, Set.mem_insert_of_mem _ Z.property,
          (hafter Z.val Z.property).le⟩, hz⟩
      · exact Set.mem_iUnion.mpr ⟨⟨_, Set.mem_insert _ _, le_rfl⟩, hy⟩
    · refine (hB.generated Y hy).trans (Submodule.span_mono ?_)
      intro y hy
      obtain ⟨Z, hz⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨⟨Z.val, Set.mem_insert_of_mem _ Z.property.1, Z.property.2⟩, hz⟩
  · intro Y hY Z hZ hyz f hf
    rcases Set.mem_insert_iff.mp hY with rfl | hy
    · rcases Set.mem_insert_iff.mp hZ with rfl | hz
      · exact (lt_irrefl _ hyz).elim
      · exact (not_lt_of_ge (hafter Z hz).le hyz).elim
    · rcases Set.mem_insert_iff.mp hZ with rfl | hz
      · exact hvan Y hy f hf
      · exact hB.vanish Y hy Z hz hyz f hf
  · intro Y hY f hf hspan
    rcases Set.mem_insert_iff.mp hY with rfl | hy
    · apply hind f hf
      refine (Submodule.span_mono (Set.image_mono ?_)) hspan
      intro g hg
      rcases hg with hg | hg
      · obtain ⟨Z, hz⟩ := Set.mem_iUnion.mp hg
        obtain hZ | hZ := Set.mem_insert_iff.mp Z.property.1
        · exact ((ne_of_lt Z.property.2) (congrArg DualBlock.domain hZ)).elim
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨Z.val, hZ⟩, hz⟩)
      · exact Or.inr hg
    · apply hB.independent Y hy f hf
      refine (Submodule.span_mono (Set.image_mono ?_)) hspan
      intro g hg
      rcases hg with hg | hg
      · obtain ⟨Z, hz⟩ := Set.mem_iUnion.mp hg
        obtain hZ | hZ := Set.mem_insert_iff.mp Z.property.1
        · exact (not_lt_of_ge (hafter Y hy).le (hZ ▸ Z.property.2)).elim
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨Z.val, hZ, Z.property.2⟩, hz⟩)
      · exact Or.inr hg

end DualBlock

open _root_.Cardinal

/-- A rank attained by a subquotient annihilated by the Jacobson radical. -/
def SectionRank (R : Type u) (M : Type u) [Ring R] [AddCommGroup M] [Module R M]
    (κ : Cardinal.{u}) : Prop :=
  ∃ (C : Submodule R M) (D : Submodule R C)
    (h : Module.IsTorsionBySet R (C ⧸ D) (Ring.jacobson R : Set R)),
    letI := h.module
    Module.rank (R ⧸ Ring.jacobson R) (C ⧸ D) = κ

section SectionRanks

variable {A M₀ N₀ : Type u} [Ring A]
  [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]

local notation "k" => A ⧸ Ring.jacobson A

/-- Every submodule stable under the original scalars is stable under the
quotient scalars as well. -/
def submoduleOverRadicalQuotient [Module k N₀] [IsScalarTower A k N₀]
    (L : Submodule A N₀) : Submodule k N₀ where
  carrier := L
  add_mem' := L.add_mem
  zero_mem' := L.zero_mem
  smul_mem' := by
    rintro a x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
    rw [TauCeti.quotient_mk_smul_of_isScalarTower]
    exact L.smul_mem r hx

theorem sectionRank_of_isModuleSection [Module k N₀] [IsScalarTower A k N₀]
    (h : IsModuleSection A N₀ M₀) : SectionRank A M₀ (Module.rank k N₀) := by
  obtain ⟨C, D, ⟨e⟩⟩ := h
  have hD : Module.IsTorsionBySet A (C ⧸ D) (Ring.jacobson A : Set A) := by
    intro x r
    obtain ⟨y, rfl⟩ := e.surjective x
    change (r : A) • e y = 0
    rw [← map_smul, ← TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A),
      (Ideal.Quotient.eq_zero_iff_mem).mpr r.property, zero_smul, map_zero]
  refine ⟨C, D, hD, ?_⟩
  let _ := hD.module
  let _ : IsScalarTower A k (C ⧸ D) := hD.isScalarTower
  let e' : N₀ ≃ₗ[k] (C ⧸ D) :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := by
        intro a x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
        change e (Ideal.Quotient.mk _ r • x) = Ideal.Quotient.mk _ r • e x
        rw [TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A),
          TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A), map_smul] }
  exact e'.rank_eq.symm

/-- Cutting a semisimple section along a submodule splits its rank. -/
theorem SectionRank.cut [IsDivisionRing k] {κ : Cardinal.{u}} (hκ : SectionRank A M₀ κ)
    (U : Submodule A M₀) :
    ∃ l m, SectionRank A U l ∧ SectionRank A (M₀ ⧸ U) m ∧ l + m = κ := by
  obtain ⟨C, D, hD, hr⟩ := hκ
  let _ := hD.module
  let _ : IsScalarTower A k (C ⧸ D) := hD.isScalarTower
  let _ := (inferInstance : IsDivisionRing k).toDivisionRing
  obtain ⟨E, h₁, h₂⟩ := exists_moduleSection_cut U C D
  let E' := submoduleOverRadicalQuotient E
  change IsModuleSection A E' U at h₁
  change IsModuleSection A ((C ⧸ D) ⧸ E') (M₀ ⧸ U) at h₂
  exact ⟨_, _, sectionRank_of_isModuleSection h₁, sectionRank_of_isModuleSection h₂,
    (add_comm _ _).trans ((rank_quotient_add_rank_of_divisionRing E').trans hr)⟩

end SectionRanks

/-- A sum of finite-dimensional subspaces has rank bounded by the number of
subspaces, up to a countable factor. -/
theorem rank_le_max_aleph0_of_finite_cover {K V ι : Type u} [DivisionRing K]
    [AddCommGroup V] [Module K V] (L : ι → Submodule K V)
    (hL : ∀ i, Module.Finite K (L i)) (htop : ⨆ i, L i = ⊤) :
    Module.rank K V ≤ max ℵ₀ (#ι) := by
  classical
  let _ (i : ι) := hL i
  let b (i : ι) := Module.finBasis K (L i)
  let τ := Σ i : ι, Fin (Module.finrank K (L i))
  let g (p : τ) : V := b p.1 p.2
  have hg : Submodule.span K (Set.range g) = ⊤ := by
    rw [← htop]
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · apply Submodule.span_le.mpr
      rintro v ⟨⟨i, j⟩, rfl⟩
      exact le_iSup L i (b i j).property
    · have hmap : (Submodule.span K (Set.range (b i))).map (L i).subtype = L i := by
        rw [(b i).span_eq, Submodule.map_subtype_top]
      rw [← hmap, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨i, j⟩, rfl⟩
  have hτ : #τ ≤ #ι * ℵ₀ := by
    have e : τ ↪ ι × ℕ := ⟨fun p => (p.1, p.2.val), fun ⟨i, j⟩ ⟨i', j'⟩ h => by
      have h₁ := congrArg Prod.fst h
      dsimp at h₁
      subst i'
      have h₂ : j = j' := Fin.ext (congrArg Prod.snd h)
      subst j'
      rfl⟩
    simpa only [mk_prod, mk_nat, lift_id', lift_aleph0] using mk_le_of_injective e.injective
  calc
    Module.rank K V = Module.rank K (Submodule.span K (Set.range g)) := by
      rw [hg, ← Submodule.topEquiv.rank_eq]
    _ ≤ #(Set.range g) := rank_span_le _
    _ ≤ #τ := mk_range_le
    _ ≤ #ι * ℵ₀ := hτ
    _ ≤ max ℵ₀ (#ι) := by simpa [max_comm] using mul_le_max_of_aleph0_le_right (a := #ι) le_rfl

/-- In a module with finite semisimple sections on cyclic submodules, the
rank of a semisimple section in a span is bounded by the size of the span's
generating set, up to a countable factor. -/
theorem section_rank_le_of_le_span {A N : Type u} [Ring A] [AddCommGroup N] [Module A N]
    [IsDivisionRing (A ⧸ Ring.jacobson A)]
    (hN : ∀ x : N, FiniteSemisimpleSections A (Submodule.span A {x})) {X : Set N}
    (C : Submodule A N) (hC : C ≤ Submodule.span A X) (D : Submodule A C)
    (hD : Module.IsTorsionBySet A (C ⧸ D) (Ring.jacobson A : Set A)) :
    letI := hD.module
    Module.rank (A ⧸ Ring.jacobson A) (C ⧸ D) ≤ max ℵ₀ (#X) := by
  classical
  let k := A ⧸ Ring.jacobson A
  let _ := (inferInstance : IsDivisionRing k).toDivisionRing
  let _ := hD.module
  let _ : IsScalarTower A k (C ⧸ D) := hD.isScalarTower
  let V (t : Finset X) : Submodule A N := Submodule.span A (Subtype.val '' (t : Set X))
  let P (t : Finset X) : Submodule A C := (V t).comap C.subtype
  let U (t : Finset X) := (P t).map D.mkQ
  let L (t : Finset X) : Submodule k (C ⧸ D) := submoduleOverRadicalQuotient (U t)
  have hL (t : Finset X) : Module.Finite k (L t) := by
    have hV : FiniteSemisimpleSections A (V t) := by
      change FiniteSemisimpleSections A (Submodule.span A (Subtype.val '' (t : Set X)))
      rw [← Finset.coe_image]
      exact FiniteSemisimpleSections.span_finset hN _
    let i : P t →ₗ[A] V t :=
      LinearMap.codRestrict _ (C.subtype.domRestrict (P t)) fun x => x.property
    have hi : Function.Injective i := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : V t => (z : N)) h))
    let p : P t →ₗ[A] L t :=
      LinearMap.codRestrict ((L t).restrictScalars A) (D.mkQ.domRestrict (P t)) fun x =>
        Submodule.mem_map_of_mem x.property
    have hp : Function.Surjective p := by
      intro y
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp (show y.val ∈ U t from y.property)
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have : IsSemisimpleModule A (L t) :=
      ((Ideal.Quotient.mk (Ring.jacobson A)).isSemisimpleModule_iff_of_surjective
        Ideal.Quotient.mk_surjective
        (fun a x => TauCeti.quotient_mk_smul_of_isScalarTower a x)).mpr inferInstance
    have : Module.Finite A (L t) :=
      ((hV.of_injective i hi).of_surjective p hp).finite_of_isSemisimpleModule
    exact Module.Finite.of_restrictScalars_finite A k _
  have htop : ⨆ t, L t = ⊤ := by
    refine le_antisymm le_top fun x _ => ?_
    obtain ⟨y, rfl⟩ := D.mkQ_surjective x
    obtain ⟨t, htX, hyt⟩ := Submodule.mem_span_finite_of_mem_span (hC y.property)
    let e : (↥t) ↪ X := ⟨fun z => ⟨z, htX z.property⟩,
      fun z w hzw => Subtype.ext (congrArg (fun y : X => (y : N)) hzw)⟩
    let t' : Finset X := t.attach.map e
    have hyt' : y ∈ P t' := by
      apply (Submodule.span_mono ?_) hyt
      intro b hb
      refine ⟨e ⟨b, hb⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    exact le_iSup L t' (Submodule.mem_map_of_mem hyt')
  have hcard : max ℵ₀ (#(Finset X)) ≤ max ℵ₀ (#X) := by
    cases finite_or_infinite X with
    | inl h => exact max_le le_sup_left ((lt_aleph0_of_finite (Finset X)).le.trans le_sup_left)
    | inr h => rw [mk_finset_of_infinite]
  exact (rank_le_max_aleph0_of_finite_cover L hL htop).trans hcard

theorem sectionRank_le_of_section_span {A N Q : Type u} [Ring A]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q]
    [IsDivisionRing (A ⧸ Ring.jacobson A)]
    [Module (A ⧸ Ring.jacobson A) Q] [IsScalarTower A (A ⧸ Ring.jacobson A) Q]
    (hN : ∀ x : N, FiniteSemisimpleSections A (Submodule.span A {x})) {X : Set N}
    (hQ : IsModuleSection A Q (Submodule.span A X)) :
    Module.rank (A ⧸ Ring.jacobson A) Q ≤ max ℵ₀ (#X) := by
  obtain ⟨C, D, ⟨e⟩⟩ := hQ
  let f := (Submodule.span A X).subtype.comp C.subtype
  let g := e.symm.toLinearMap.comp D.mkQ
  have hg : Function.Surjective g := e.symm.surjective.comp D.mkQ_surjective
  let i := LinearEquiv.ofInjective f ((Submodule.span A X).subtype_injective.comp C.subtype_injective)
  have hi : f.range ≤ Submodule.span A X := by
    rintro _ ⟨x, rfl⟩
    exact x.val.property
  let D' := LinearMap.ker (g.comp i.symm.toLinearMap)
  let e' := ((g.comp i.symm.toLinearMap).quotKerEquivOfSurjective
    (hg.comp i.symm.surjective)).symm
  have hD' : Module.IsTorsionBySet A (f.range ⧸ D') (Ring.jacobson A : Set A) := by
    intro x r
    obtain ⟨y, rfl⟩ := e'.surjective x
    change (r : A) • e' y = 0
    rw [← map_smul, ← TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A),
      (Ideal.Quotient.eq_zero_iff_mem).mpr r.property, zero_smul, map_zero]
  let _ := hD'.module
  let _ : IsScalarTower A (A ⧸ Ring.jacobson A) (f.range ⧸ D') := hD'.isScalarTower
  let j : Q ≃ₗ[A ⧸ Ring.jacobson A] (f.range ⧸ D') :=
    { toEquiv := e'.toEquiv
      map_add' := e'.map_add
      map_smul' := by
        intro a x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
        change e' (Ideal.Quotient.mk _ r • x) = Ideal.Quotient.mk _ r • e' x
        rw [TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A),
          TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson A), map_smul] }
  rw [j.rank_eq]
  exact section_rank_le_of_le_span hN _ hi D' hD'

end DartLean.T102199

/-! ## A rank bound from a maximal family of dual blocks -/

namespace DartLean.T102199

open _root_.Cardinal

universe u

variable {R S M E : Type u} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E] [Module S E] [SMulCommClass R S E]

local notation "kS" => S ⧸ Ring.jacobson S
local notation "kR" => R ⧸ Ring.jacobson R

private theorem sectionRank_of_irredundant [IsDivisionRing kS]
    {F : Set (M →ₗ[R] E)} (hF : IsIrredundant (R := S) F) :
    ∃ κ, #F ≤ κ ∧ SectionRank S (M →ₗ[R] E) κ := by
  let C := Submodule.span S F
  let D : Submodule S C := Ring.jacobson S • ⊤
  have hD : Module.IsTorsionBySet S (C ⧸ D) (Ring.jacobson S : Set S) := by
    rintro q ⟨r, hr⟩
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := hD.module
  let _ := (inferInstance : IsDivisionRing kS).toDivisionRing
  have hi := hF.linearIndependent_in_radical_top
  exact ⟨_, hi.cardinal_le_rank, ⟨C, D, hD, rfl⟩⟩

private theorem extend_dual_block [IsDivisionRing kS] (hinj : Module.Injective R E)
    (hE : ∀ f : M →ₗ[R] E, FiniteSemisimpleSections S (Submodule.span S {f}))
    {D : Submodule R M} {Q : Type u} [AddCommGroup Q] [Module R Q]
    (p : D →ₗ[R] Q) (hp : Function.Surjective p)
    (hJ : Module.IsTorsionBySet S (Q →ₗ[R] E) (Ring.jacobson S : Set S))
    (F : Set (M →ₗ[R] E)) (X : Set M)
    (hr : letI := hJ.module; max ℵ₀ (#F) < Module.rank kS (Q →ₗ[R] E))
    (hX : letI := hJ.module; #X ≤ Module.rank kS (Q →ₗ[R] E)) :
    ∃ G : Set (M →ₗ[R] E), Nonempty (X ↪ G) ∧
      (∀ g ∈ G, ∃ d : Q →ₗ[R] E, restrictDual D g = d.comp p) ∧
      ∀ g ∈ G, restrictDual D g ∉
        Submodule.span S (restrictDual D '' (F ∪ (G \ {g}))) := by
  classical
  let _ := (inferInstance : IsDivisionRing kS).toDivisionRing
  let _ := hJ.module
  let _ : IsScalarTower S kS (Q →ₗ[R] E) := hJ.isScalarTower
  let r := LinearMap.lcomp S E D.subtype
  let i := LinearMap.lcomp S E p
  let V := (Submodule.span S F).map r
  let T := V.comap i
  let T' := submoduleOverRadicalQuotient T
  have hi : Function.Injective i := LinearMap.lcomp_injective_of_surjective p hp
  let L := (T.map i).comap r ⊓ Submodule.span S F
  let f : L →ₗ[S] Submodule.span S F :=
    Submodule.inclusion inf_le_right
  have hf : Function.Injective f := Submodule.inclusion_injective _
  let g : L →ₗ[S] T.map i :=
    LinearMap.codRestrict _ (r.domRestrict L) fun x => x.property.1
  have hg : Function.Surjective g := by
    intro x
    have hx : x.val ∈ V := by
      obtain ⟨a, ha, hax⟩ := Submodule.mem_map.mp x.property
      exact hax ▸ ha
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    refine ⟨⟨y, ⟨?_, hy⟩⟩, Subtype.ext hyx⟩
    change r y ∈ T.map i
    rw [hyx]
    exact x.property
  let e := T.equivMapOfInjective i hi
  have hT : IsModuleSection S T' (Submodule.span S F) :=
    isModuleSection_of_injective_surjective f hf (e.symm.toLinearMap.comp g)
      (e.symm.surjective.comp hg)
  have hsmall := sectionRank_le_of_section_span hE hT
  let H := (Q →ₗ[R] E) ⧸ T'
  have hsum : Module.rank kS H + Module.rank kS T' = Module.rank kS (Q →ₗ[R] E) :=
    rank_quotient_add_rank_of_divisionRing T'
  have hlarge : max ℵ₀ (#F) < Module.rank kS H := by
    by_contra! h
    exact hr.not_ge (hsum ▸ add_le_of_le le_sup_left h hsmall)
  have hrH : Module.rank kS (Q →ₗ[R] E) = Module.rank kS H := by
    rw [← hsum, add_eq_left (le_sup_left.trans hlarge.le) (hsmall.trans hlarge.le)]
  let b := Module.Free.chooseBasis kS H
  choose q hq using fun j => T'.mkQ_surjective (b j)
  choose ext hext using fun j => hinj.out D.subtype D.subtype_injective (i (q j))
  have hre j : r (ext j) = i (q j) := LinearMap.ext (hext j)
  have hextinj : Function.Injective ext := by
    intro j l h
    apply b.injective
    rw [← hq, ← hq]
    apply congrArg T'.mkQ
    apply hi
    rw [← hre, ← hre, h]
  let G := Set.range ext
  refine ⟨G, ⟨((Cardinal.le_def _ _).mp ?_).some.trans
    (Equiv.ofInjective ext hextinj).toEmbedding⟩, ?_, ?_⟩
  · rw [← Module.Free.rank_eq_card_chooseBasisIndex kS H, ← hrH]
    exact hX
  · rintro _ ⟨j, rfl⟩
    exact ⟨q j, hre j⟩
  · rintro _ ⟨j, rfl⟩ hmem
    let W := Submodule.span S (Set.range fun l : {l // l ≠ j} => q l.val)
    have hspan : Submodule.span S (restrictDual D '' (F ∪ (G \ {ext j}))) ≤
        V ⊔ W.map i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha | ha, rfl⟩
      · exact Submodule.mem_sup_left ⟨a, Submodule.subset_span ha, rfl⟩
      · obtain ⟨⟨l, rfl⟩, hne⟩ := ha
        have hlj : l ≠ j := fun h => hne (Set.mem_singleton_iff.mpr (congrArg ext h))
        rw [show restrictDual D (ext l) = i (q l) from hre l]
        exact Submodule.mem_sup_right ⟨_, Submodule.subset_span ⟨⟨l, hlj⟩, rfl⟩, rfl⟩
    obtain ⟨v, hv, _, ⟨w, hw, rfl⟩, heq⟩ := Submodule.mem_sup.mp (hspan hmem)
    have ht : q j - w ∈ T := by
      change i (q j - w) ∈ V
      change v + i w = r (ext j) at heq
      rw [map_sub, ← hre, ← heq, add_sub_cancel_right]
      exact hv
    have hqw : T'.mkQ (q j) = T'.mkQ w := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero T').mpr ht
    have hm : T'.mkQ w ∈ Submodule.span kS (b '' (Set.univ \ {j})) := by
      clear hqw ht heq
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        rw [hq]
        exact Submodule.subset_span ⟨l.val, ⟨Set.mem_univ _, l.property⟩, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [← TauCeti.quotient_mk_smul_of_isScalarTower (I := Ring.jacobson S), map_smul]
        exact Submodule.smul_mem _ _ hx
    exact (linearIndependent_iff_notMem_span.mp b.linearIndependent j) (hq j ▸ hqw.symm ▸ hm)


private theorem exists_strict_extension [IsDivisionRing kR] [IsDivisionRing kS]
    (hinj : Module.Injective R E)
    (hE : ∀ f : M →ₗ[R] E, FiniteSemisimpleSections S (Submodule.span S {f}))
    (hdual : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module kR Q]
      [IsScalarTower R kR Q], ∃ hJ : Module.IsTorsionBySet S (Q →ₗ[R] E) (Ring.jacobson S : Set S),
        letI := hJ.module; Module.rank kR Q ≤ Module.rank kS (Q →ₗ[R] E))
    {B : Set (DualBlock (R := R) (M := M) (E := E))} (hB : DualBlock.IsAdmissible R S M E B)
    {κ : Cardinal.{u}} (hκ : SectionRank R (M ⧸ Submodule.span R (⋃ Y : B, Y.val.generators)) κ)
    (hr : max ℵ₀ (#(↥(⋃ Y : B, Y.val.maps))) < κ) :
    ∃ Z ∉ B, DualBlock.IsAdmissible R S M E (insert Z B) := by
  classical
  let _ := (inferInstance : IsDivisionRing kR).toDivisionRing
  let A : Set M := ⋃ Y : B, Y.val.generators
  let U := Submodule.span R A
  let F : Set (M →ₗ[R] E) := ⋃ Y : B, Y.val.maps
  obtain ⟨C, K, hK, hrK⟩ := hκ
  let Q := C ⧸ K
  let _ : Module kR Q := hK.module
  let _ : IsScalarTower R kR Q := hK.isScalarTower
  let b := Module.Free.chooseBasis kR Q
  choose z hz using fun j => K.mkQ_surjective (b j)
  choose x hx using fun j => U.mkQ_surjective (z j : M ⧸ U)
  let X := Set.range x
  let D := U ⊔ Submodule.span R X
  have hxD : X ⊆ D := fun _ h => Submodule.mem_sup_right (Submodule.subset_span h)
  have hc : D ≤ C.comap U.mkQ := by
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro a ha
      change U.mkQ a ∈ C
      rw [show U.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero U).mpr ha]
      exact C.zero_mem
    · rintro _ ⟨j, rfl⟩
      change U.mkQ (x j) ∈ C
      rw [hx]
      exact (z j).property
  let p₀ := LinearMap.codRestrict C (U.mkQ.domRestrict D) fun d => hc d.property
  let p := K.mkQ.comp p₀
  have hp_x j : p ⟨x j, hxD ⟨j, rfl⟩⟩ = b j := by
    change K.mkQ (p₀ ⟨x j, hxD ⟨j, rfl⟩⟩) = b j
    rw [show p₀ ⟨x j, hxD ⟨j, rfl⟩⟩ = z j from Subtype.ext (hx j), hz]
  have hp_U (a : D) (ha : (a : M) ∈ U) : p a = 0 := by
    change K.mkQ (p₀ a) = 0
    rw [show p₀ a = 0 from Subtype.ext ((Submodule.Quotient.mk_eq_zero U).mpr ha), map_zero]
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    let V := submoduleOverRadicalQuotient p.range
    have hV : V = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← b.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, hp_x j⟩
    exact le_antisymm le_top fun a _ => show a ∈ V from hV ▸ Submodule.mem_top
  have hUD : U < D := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hz' : Module.rank kR Q ≠ 0 := by
      change Module.rank kR Q = κ at hrK
      rw [hrK]
      exact (lt_of_le_of_lt zero_le hr).ne'
    have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp
      (fun h => hz' (Module.rank_zero_iff_of_free.mpr h))
    obtain ⟨q, hq⟩ := exists_ne (0 : Q)
    obtain ⟨d, rfl⟩ := hp q
    exact hq (hp_U d (by rw [h]; exact d.property))
  have hrX : #X ≤ Module.rank kR Q := by
    rw [Module.Free.rank_eq_card_chooseBasisIndex]
    exact Cardinal.mk_range_le
  obtain ⟨hJ, hrJ⟩ := hdual Q
  obtain ⟨G, hcount, hg, hind⟩ := extend_dual_block hinj hE p hp hJ F X
    (hr.trans_le (hrK ▸ hrJ)) (hrX.trans hrJ)
  let Z : DualBlock (R := R) (M := M) (E := E) := ⟨D, X, G, hxD, hcount⟩
  have hYU (Y) (hY : Y ∈ B) : Y.domain ≤ U := by
    refine (hB.generated Y hY).trans (Submodule.span_mono ?_)
    intro a ha
    obtain ⟨Y', hy⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨⟨Y'.val, Y'.property.1⟩, hy⟩
  have hafter (Y) (hY : Y ∈ B) : Y.domain < Z.domain :=
    (hYU Y hY).trans_lt hUD
  refine ⟨Z, fun hZ => (lt_irrefl _ (hafter Z hZ)), hB.insert_after hafter ?_ ?_ hind⟩
  · exact (Submodule.span_union _ _).ge
  · intro Y hY f hf
    obtain ⟨g, hg'⟩ := hg f hf
    ext y
    have hyD : (y : M) ∈ D := (hafter Y hY).le y.property
    have he := DFunLike.congr_fun hg' ⟨y.val, hyD⟩
    change f y.val = 0
    change f y.val = g (p ⟨y.val, hyD⟩) at he
    rw [he, hp_U _ (hYU Y hY y.property), map_zero]

/-- If cyclic submodules on both sides have finite semisimple sections, the
ranks attained in the original module are bounded by a countable rank or
by a rank attained in the dual module. -/
theorem exists_sectionRank_dual_bound [IsDivisionRing kR] [IsDivisionRing kS]
    (hinj : Module.Injective R E)
    (hM : ∀ x : M, FiniteSemisimpleSections R (Submodule.span R {x}))
    (hE : ∀ f : M →ₗ[R] E, FiniteSemisimpleSections S (Submodule.span S {f}))
    (hdual : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module kR Q]
      [IsScalarTower R kR Q], ∃ hJ : Module.IsTorsionBySet S (Q →ₗ[R] E) (Ring.jacobson S : Set S),
        letI := hJ.module; Module.rank kR Q ≤ Module.rank kS (Q →ₗ[R] E)) :
    ∃ ν : Cardinal.{u}, SectionRank S (M →ₗ[R] E) ν ∧
      ∀ κ, SectionRank R M κ → κ ≤ max ℵ₀ ν := by
  classical
  obtain ⟨B, hB⟩ := DualBlock.exists_maximal (R := R) (S := S) (M := M) (E := E)
  let A : Set M := ⋃ Y : B, Y.val.generators
  let F : Set (M →ₗ[R] E) := ⋃ Y : B, Y.val.maps
  have hAF : #A ≤ #F := by simpa [A, F] using hB.1.generator_card_le
  obtain ⟨ν, hν, hE'⟩ := sectionRank_of_irredundant hB.1.irredundant
  refine ⟨ν, hE', fun κ hκ => ?_⟩
  obtain ⟨l, m, hl, hm, hsum⟩ := hκ.cut (Submodule.span R A)
  obtain ⟨C, D, hD, hr⟩ := hl
  let _ := hD.module
  let _ : IsScalarTower R kR (C ⧸ D) := hD.isScalarTower
  have hl' : l ≤ max ℵ₀ (#F) := by
    rw [← hr]
    exact (sectionRank_le_of_section_span hM
      (show IsModuleSection R (C ⧸ D) (Submodule.span R A) from ⟨C, D, ⟨LinearEquiv.refl _ _⟩⟩)).trans
      (max_le_max le_rfl hAF)
  have hm' : m ≤ max ℵ₀ (#F) := by
    by_contra! h
    obtain ⟨Z, hZ, had⟩ := exists_strict_extension hinj hE hdual hB.1 hm h
    exact hZ ((hB.2 had (Set.subset_insert Z B)) (Set.mem_insert Z B))
  exact (hsum ▸ add_le_of_le le_sup_left hl' hm').trans (max_le_max le_rfl hν)

end DartLean.T102199

/-! ## Transport of section ranks along linear maps -/

namespace DartLean.T102199

open _root_.Cardinal

universe u

variable {R : Type u} [Ring R]

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem SectionRank.of_injective {κ : Cardinal.{u}} (hκ : SectionRank R M κ)
    (f : M →ₗ[R] N) (hf : Function.Injective f) : SectionRank R N κ := by
  obtain ⟨C, D, hD, rfl⟩ := hκ
  let _ := hD.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
  exact sectionRank_of_isModuleSection
    (isModuleSection_of_injective_surjective (f.comp C.subtype)
      (hf.comp C.subtype_injective) D.mkQ D.mkQ_surjective)

theorem SectionRank.of_surjective {κ : Cardinal.{u}} (hκ : SectionRank R N κ)
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : SectionRank R M κ := by
  obtain ⟨C, D, hD, rfl⟩ := hκ
  let _ := hD.module
  let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
  let P := Submodule.comap f C
  let g := (f.comp P.subtype).codRestrict C fun p => p.property
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf x.val
    exact ⟨⟨y, by change f y ∈ C; rw [hy]; exact x.property⟩, Subtype.ext hy⟩
  exact sectionRank_of_isModuleSection
    (isModuleSection_of_injective_surjective P.subtype P.subtype_injective
      (D.mkQ.comp g) (D.mkQ_surjective.comp hg))

theorem finiteSemisimpleSections_iff_sectionRank_lt_aleph0 [IsLocalRing R] :
    FiniteSemisimpleSections R M ↔ ∀ κ, SectionRank R M κ → κ < ℵ₀ := by
  constructor
  · intro hM κ hκ
    obtain ⟨C, D, hD, rfl⟩ := hκ
    let _ := hD.module
    let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
    have := hM C D ((isSemisimpleModule_quotient_iff (J := Ring.jacobson R) (M := C ⧸ D)).mp inferInstance)
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ring.jacobson R) (C ⧸ D)
    exact Module.rank_lt_aleph0 _ _
  · intro hM C D hs
    let _ := hs
    have hD : Module.IsTorsionBySet R (C ⧸ D) (Ring.jacobson R : Set R) := fun x r =>
      Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R _ r.property) x
    let _ := hD.module
    let _ : IsScalarTower R (R ⧸ Ring.jacobson R) (C ⧸ D) := hD.isScalarTower
    have := Module.rank_lt_aleph0_iff.mp (hM _ ⟨C, D, hD, rfl⟩)
    exact Module.Finite.trans (R ⧸ Ring.jacobson R) (C ⧸ D)

theorem SectionRank.of_moduleSection {R M N : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {κ : Cardinal.{u}} (h : SectionRank R N κ)
    (hN : IsModuleSection R N M) : SectionRank R M κ := by
  obtain ⟨C, D, ⟨e⟩⟩ := hN
  exact ((h.of_injective e.toLinearMap e.injective).of_surjective D.mkQ D.mkQ_surjective)
    |>.of_injective C.subtype C.subtype_injective

end DartLean.T102199

/-! ## Transport of ranks over surjective homomorphisms of local rings -/

namespace DartLean.T102199

open _root_.Cardinal

universe u

variable {A B M N : Type u} [Ring A] [Ring B] [IsLocalRing A] [IsLocalRing B]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

private theorem preimage_radical (σ : A →+* B) (a : A)
    (ha : σ a ∈ Ring.jacobson B) : a ∈ Ring.jacobson A :=
  TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun h =>
    (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp ha) (h.map σ)

omit [IsLocalRing A] [IsLocalRing B] in
private theorem image_radical_le (σ : A →+* B) [RingHomSurjective σ] (a : A)
    (ha : a ∈ Ring.jacobson A) : σ a ∈ Ring.jacobson B :=
  Ring.le_comap_jacobson (f := σ) ha

private def residueHom (σ : A →+* B) [RingHomSurjective σ] :
    A ⧸ Ring.jacobson A →+* B ⧸ Ring.jacobson B :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp σ) fun a ha =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr (image_radical_le σ a ha)

omit [IsLocalRing A] [IsLocalRing B] in
private theorem residueHom_mk (σ : A →+* B) [RingHomSurjective σ] (a : A) :
    residueHom σ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (σ a) := rfl

private theorem residueHom_bijective (σ : A →+* B) (hσ : Function.Surjective σ) :
    letI : RingHomSurjective σ := ⟨hσ⟩
    Function.Bijective (residueHom σ) := by
  let _ : RingHomSurjective σ := ⟨hσ⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (preimage_radical σ a ((Ideal.Quotient.eq_zero_iff_mem).mp hx))
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := hσ b
    exact ⟨Ideal.Quotient.mk _ a, residueHom_mk σ a⟩

private theorem rank_eq_of_torsion_semilinear_bijective (σ : A →+* B) (hσ : Function.Surjective σ)
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f)
    (hM : Module.IsTorsionBySet A M (Ring.jacobson A : Set A))
    (hN : Module.IsTorsionBySet B N (Ring.jacobson B : Set B)) :
    letI := hM.module
    letI := hN.module
    Module.rank (A ⧸ Ring.jacobson A) M = Module.rank (B ⧸ Ring.jacobson B) N := by
  let _ : RingHomSurjective σ := ⟨hσ⟩
  let _ := hM.module
  let _ := hN.module
  let _ : IsScalarTower A (A ⧸ Ring.jacobson A) M := hM.isScalarTower
  let _ : IsScalarTower B (B ⧸ Ring.jacobson B) N := hN.isScalarTower
  refine rank_eq_of_equiv_equiv (residueHom σ)
    (AddEquiv.ofBijective f.toAddMonoidHom hf) (residueHom_bijective σ hσ) ?_
  intro r m
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change f (Ideal.Quotient.mk _ a • m) = residueHom σ (Ideal.Quotient.mk _ a) • f m
  rw [residueHom_mk, TauCeti.quotient_mk_smul_of_isScalarTower,
    TauCeti.quotient_mk_smul_of_isScalarTower, map_smulₛₗ]

theorem SectionRank.of_surjective_local_semilinear {σ : A →+* B} (hσ : Function.Surjective σ)
    (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) {κ : Cardinal.{u}} (h : SectionRank B N κ) :
    SectionRank A M κ := by
  let _ : RingHomSurjective σ := ⟨hσ⟩
  obtain ⟨C, D, hD, hr⟩ := h
  let L := C.comap f
  let g : L →ₛₗ[σ] C := LinearMap.codRestrict C (f.domRestrict L) fun x => x.property
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hf x.val
    exact ⟨⟨y, show f y ∈ C from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  let p := D.mkQ.comp g
  let e := p.ker.liftQ p le_rfl
  have he : Function.Bijective e := ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), by
    intro x
    obtain ⟨y, hy⟩ := D.mkQ_surjective.comp hg x
    exact ⟨p.ker.mkQ y, hy⟩⟩
  have ht : Module.IsTorsionBySet A (L ⧸ p.ker) (Ring.jacobson A : Set A) := by
    intro x a
    apply he.injective
    rw [map_smulₛₗ, map_zero]
    exact hD (x := e x) (a := ⟨σ a, image_radical_le σ a a.property⟩)
  exact ⟨L, p.ker, ht, (rank_eq_of_torsion_semilinear_bijective σ hσ e he ht hD).trans hr⟩

theorem SectionRank.of_bijective_local_semilinear {σ : A →+* B} (hσ : Function.Surjective σ)
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) {κ : Cardinal.{u}} (h : SectionRank A M κ) :
    SectionRank B N κ := by
  let _ : RingHomSurjective σ := ⟨hσ⟩
  obtain ⟨C, D, hD, hr⟩ := h
  let C' := C.map f
  let g : C →ₛₗ[σ] C' := LinearMap.codRestrict C' (f.comp C.subtype)
    fun x => Submodule.mem_map_of_mem x.property
  have hg : Function.Bijective g := ⟨fun x y hxy =>
    Subtype.ext (hf.injective (congrArg (fun z : C' => z.val) hxy)), by
    intro x
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩⟩
  let D' := D.map g
  let e : (C ⧸ D) →ₛₗ[σ] (C' ⧸ D') := D.mapQ D' g fun x hx => Submodule.mem_map_of_mem hx
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := D.mkQ_surjective x
      have hy : g y ∈ D' := (Submodule.Quotient.mk_eq_zero D').mp hx
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy
      exact (Submodule.Quotient.mk_eq_zero D).mpr (hg.injective hzy ▸ hz)
    · intro x
      obtain ⟨y, rfl⟩ := D'.mkQ_surjective x
      obtain ⟨z, rfl⟩ := hg.surjective y
      exact ⟨D.mkQ z, rfl⟩
  have ht : Module.IsTorsionBySet B (C' ⧸ D') (Ring.jacobson B : Set B) := by
    intro x b
    obtain ⟨a, ha⟩ := hσ b.val
    obtain ⟨y, rfl⟩ := he.surjective x
    change b.val • e y = 0
    rw [← ha, ← map_smulₛₗ, hD (x := y) (a := ⟨a, preimage_radical σ a (ha ▸ b.property)⟩),
      map_zero]
  exact ⟨C', D', ht, (rank_eq_of_torsion_semilinear_bijective σ hσ e he hD ht).symm.trans hr⟩


/-- Restricting a section of the regular module along a surjective ring map
gives a section of the original regular module. -/
theorem IsModuleSection.of_ringHom_surjective {A B N : Type u} [Ring A] [Ring B]
    [AddCommGroup N] [Module B N] (σ : A →+* B) (hσ : Function.Surjective σ)
    (h : IsModuleSection B N B) :
    letI : Module A N := Module.compHom N σ
    IsModuleSection A N A := by
  let _ : Module A N := Module.compHom N σ
  obtain ⟨C, D, ⟨e⟩⟩ := h
  let P := Ideal.comap σ C
  let g : P →ₛₗ[σ] C := LinearMap.codRestrict _ (σ.toSemilinearMap.comp P.subtype)
    fun x => x.property
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hσ x.val
    exact ⟨⟨y, show σ y ∈ C from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  let p := e.symm.toLinearMap.comp (D.mkQ.comp g)
  let p' : P →ₗ[A] N :=
    { toFun := p
      map_add' := p.map_add
      map_smul' := fun a x => p.map_smulₛₗ a x }
  exact isModuleSection_of_injective_surjective P.subtype P.subtype_injective p'
    (e.symm.surjective.comp (D.mkQ_surjective.comp hg))

/-- The identity on a module with scalars restricted along a ring map,
viewed as a semilinear map. -/
def scalarRestrictionMap {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M] [Module B M]
    (f : A →+* B) :
    letI : Module A M := Module.compHom M f
    M →ₛₗ[f] M := by
  let _ := Module.compHom M f
  exact { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

end DartLean.T102199
