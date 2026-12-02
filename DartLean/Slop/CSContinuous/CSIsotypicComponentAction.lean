module

public import DartLean.Slop.Matrix.SimpleModuleCornerAction
public import DartLean.Slop.RingTheorems.T_101678
public import DartLean.Slop.FPF.FPFKaschFiniteTypes
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

/-! # The simple types supporting the right action on a finite left socle

The right annihilators of distinct isotypic components are comaximal in a
left CS ring. A summand containing one component essentially has a projection
that kills the other component. With finitely many simple types and the left
Kasch property,
each component accounts for exactly one primitive ideal over its right
annihilator.
-/

namespace DartLean.KaschCSPI

open FPFKaschFT SimpleModuleCorner

universe u

variable {R : Type u} [Ring R]

abbrev Components (R : Type u) [Ring R] := isotypicComponents R R

instance componentTwoSided (c : Components R) : Ideal.IsTwoSided c.val :=
  isFullyInvariant_iff_isTwoSided.mp (.of_mem_isotypicComponents c.property)

def actionKernel (c : Components R) : Ideal R := rightAnnihilatorIdeal c.val

instance actionKernelTwoSided (c : Components R) : (actionKernel c).IsTwoSided :=
  ⟨fun r ha x hx => by rw [← mul_assoc, ha x hx, zero_mul]⟩

theorem actionKernel_ne_top (c : Components R) : actionKernel c ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ actionKernel c := h.symm ▸ Submodule.mem_top
  exact (bot_lt_isotypicComponents c.property).ne' ((Submodule.eq_bot_iff _).mpr fun x hx => by
    simpa only [mul_one] using h1 x hx)

/-- The projections onto direct summands containing an isotypic component
separate it from all disjoint components, since right multiplication
preserves each isotypic component. -/
theorem actionKernel_sup_eq_top (hCS : IsCSRing R) {c d : Components R} (hne : c ≠ d) :
    actionKernel c ⊔ actionKernel d = ⊤ := by
  have hd : Disjoint c.val d.val := ((sSupIndep_iff _).mp
    (sSupIndep_isotypicComponents R R)).pairwiseDisjoint hne
  obtain ⟨A, ⟨B, hAB⟩, hA⟩ := hCS c.val
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hAB
  have hd' : Disjoint (Ideal.span {e} : Ideal R) d.val :=
    disjoint_of_isEssentialIn hA ⟨le_rfl, fun X hX hn => by rwa [inf_eq_right.mpr hX]⟩ hd
  refine (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨1 - e, ?_, e, ?_, sub_add_cancel _ _⟩)
  · intro x hx
    have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hA.1 hx)
    rw [mul_sub, mul_one, hxe, sub_self]
  · intro x hx
    have hm : x * e ∈ (Ideal.span {e} : Ideal R) ⊓ d.val :=
      ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), Ideal.mul_mem_right e d.val hx⟩
    rwa [hd'.eq_bot, Submodule.mem_bot] at hm

/-- A simple left ideal representing an isotypic component. -/
noncomputable def simpleRep (c : Components R) : Ideal R := c.property.choose

instance simpleRep_simple (c : Components R) : IsSimpleModule R (simpleRep c) :=
  c.property.choose_spec.1

theorem component_eq_isotypic (c : Components R) :
    c.val = isotypicComponent R R (simpleRep c) := c.property.choose_spec.2

private theorem primitive_ne_top (P : primSet R) : (P : Ideal R) ≠ ⊤ := by
  obtain ⟨V, hV, hVann⟩ := P.property
  let : Nontrivial V := IsSimpleModule.nontrivial R V
  intro htop
  have hz : (1 : R) ∈ Module.annihilator R V := (hVann.trans htop).symm ▸ Submodule.mem_top
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (by simpa only [one_smul] using Module.mem_annihilator.mp hz v)

theorem finite_components (hK : P_81.left R) (hCS : P_110.left R) :
    Finite (Components R) := by
  classical
  obtain ⟨l, S, -, -, -, hS, hclass⟩ :=
    KaschCSQuasiDuo.exists_primitive_simple_representatives hK hCS
  have hfin : (isotypicComponents R R).Finite := by
    refine (Set.finite_range fun i : Fin l.length => isotypicComponent R R (S i)).subset ?_
    rintro I ⟨T, hT, rfl⟩
    obtain ⟨i, ⟨g⟩⟩ := hclass T hT
    exact ⟨i, g.symm.isotypicComponent_eq⟩
  exact hfin.to_subtype

/-- The primitive ideals obtained from the right action on the isotypic
components permute the simple left types. -/
theorem exists_primitive_match (hK : P_81.left R) (hCS : P_110.left R) :
    ∃ σ : Components R ≃ Components R,
      (∀ c, actionKernel c ≤ Module.annihilator R (simpleRep (σ c))) ∧
      (∀ P : primSet R, ∃ c, Module.annihilator R (simpleRep (σ c)) = P.val) := by
  classical
  let f (P : primSet R) : Components R :=
    ⟨_, P.property.choose, P.property.choose_spec.1, rfl⟩
  have hf_ann (P : primSet R) : Module.annihilator R (simpleRep (f P)) = P.val := by
    let V := P.property.choose
    let : IsSimpleModule R V := P.property.choose_spec.1
    have hV : V ≤ (f P).val := V.le_isotypicComponent
    rw [component_eq_isotypic (f P)] at hV
    obtain ⟨eqv⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent R R (simpleRep (f P))) V hV
    exact eqv.annihilator_eq.symm.trans P.property.choose_spec.2
  have hf : Function.Injective f := by
    intro P Q h
    exact Subtype.ext ((hf_ann P).symm.trans ((congrArg (fun c => Module.annihilator R (simpleRep c)) h).trans (hf_ann Q)))
  let : Finite (Components R) := finite_components hK hCS
  let : Finite (primSet R) := Finite.of_injective f hf
  have hex (c : Components R) : ∃ P : primSet R, actionKernel c ≤ (P : Ideal R) := by
    obtain ⟨M, hM, hm⟩ := Ideal.exists_le_maximal _ (actionKernel_ne_top c)
    refine ⟨⟨_, annihilator_mem_primSet hK hM⟩, ?_⟩
    intro a ha
    exact mem_annihilator_quot_iff.mpr fun r => hm ((actionKernel c).mul_mem_right r ha)
  choose g hg using hex
  have hg_inj : Function.Injective g := by
    intro c d h
    by_contra hne
    have hle : actionKernel c ⊔ actionKernel d ≤ (g c).val :=
      sup_le (hg c) (h ▸ hg d)
    rw [actionKernel_sup_eq_top (isCSRing_of_P_110 hCS) hne, top_le_iff] at hle
    exact primitive_ne_top (g c) hle
  have hcomp := Finite.surjective_of_injective (hf.comp hg_inj)
  have hg_surj : Function.Surjective g := by
    intro P
    obtain ⟨c, hc⟩ := hcomp (f P)
    exact ⟨c, hf hc⟩
  refine ⟨Equiv.ofBijective (f ∘ g) ⟨hf.comp hg_inj, hcomp⟩, ?_, ?_⟩
  · intro c
    change actionKernel c ≤ Module.annihilator R (simpleRep (f (g c)))
    rw [hf_ann]
    exact hg c
  · intro P
    obtain ⟨c, hc⟩ := hg_surj P
    refine ⟨c, ?_⟩
    change Module.annihilator R (simpleRep (f (g c))) = P.val
    rw [hf_ann, hc]


/-- Two simple submodules of a uniform submodule are equal. -/
theorem eq_of_simple_le_uniform {U T S : Ideal R} (hU : IsUniformSubmodule U)
    (hT : IsSimpleModule R T) (hS : IsSimpleModule R S) (hleT : T ≤ U) (hleS : S ≤ U) :
    T = S := by
  have ht := isSimpleModule_iff_isAtom.mp hT
  have hs := isSimpleModule_iff_isAtom.mp hS
  have hn := hU.2 _ _ hleT hleS ht.ne_bot hs.ne_bot
  exact ((ht.le_iff.mp inf_le_left).resolve_left hn).symm.trans
    ((hs.le_iff.mp inf_le_right).resolve_left hn)

/-- The regular summand of a primitive idempotent meets the given isotypic
component in its unique simple submodule, and misses all other components. -/
theorem inf_component_eq {e : R} {S : Ideal R} [IsSimpleModule R S]
    (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R)) (hS : S ≤ Ideal.span {e})
    (c : Components R) :
    c.val ⊓ Ideal.span {e} = if c.val = isotypicComponent R R S then S else ⊥ := by
  classical
  let U : Ideal R := c.val ⊓ Ideal.span {e}
  have : IsSemisimpleModule R U := IsSemisimpleModule.of_injective
    (Submodule.inclusion (inf_le_left : U ≤ c.val)) (Submodule.inclusion_injective _)
  have heq (T : Ideal R) (hT : IsSimpleModule R T) (hle : T ≤ U) : T = S :=
    eq_of_simple_le_uniform hU hT inferInstance (hle.trans inf_le_right) hS
  have hcomp (T : Ideal R) [IsSimpleModule R T] (hle : T ≤ U) :
      c.val = isotypicComponent R R T := eq_isotypicComponent_of_le c.property (hle.trans inf_le_left)
  by_cases hc : c.val = isotypicComponent R R S
  · rw [ite_eq_left hc]
    refine le_antisymm ?_ (le_inf (hc ▸ S.le_isotypicComponent) hS)
    let f : U →ₗ[R] R := U.subtype
    have htop : (⊤ : Submodule R U) ≤ Submodule.comap f S := by
      rw [← IsSemisimpleModule.sSup_simples_le (⊤ : Submodule R U)]
      apply sSup_le
      rintro V ⟨hV, -⟩
      have hinj : Function.Injective f := U.injective_subtype
      have hTV : IsSimpleModule R (V.map f) :=
        .congr (V.equivMapOfInjective f hinj).symm
      have hmap : V.map f ≤ U := by
        rintro _ ⟨v, _, rfl⟩
        exact v.property
      exact Submodule.map_le_iff_le_comap.mp ((heq _ hTV hmap).le)
    exact fun x hx => htop (show (⟨x, hx⟩ : U) ∈ (⊤ : Submodule R U) from Submodule.mem_top)
  · rw [ite_eq_right hc]
    by_contra hne
    obtain ⟨T, hle, hT⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le U).resolve_left hne
    exact hc (heq T hT hle ▸ hcomp T hle)

theorem mul_mem_span_of_mul_eq {e x : R} (h : x * e = x) : x ∈ Ideal.span {e} :=
  Ideal.mem_span_singleton'.mpr ⟨x, h⟩

theorem mem_actionKernel_of_ne {e : R} (he : IsIdempotentElem e) {S : Ideal R}
    [IsSimpleModule R S] (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R))
    (hS : S ≤ Ideal.span {e}) (d : Components R)
    (hd : d.val ≠ isotypicComponent R R S) : e ∈ actionKernel d := by
  intro x hx
  have hm : x * e ∈ d.val ⊓ Ideal.span {e} :=
    ⟨Ideal.mul_mem_right e d.val hx, mul_mem_span_of_mul_eq (by rw [mul_assoc, he.eq])⟩
  rw [inf_component_eq hU hS d, ite_eq_right hd] at hm
  exact hm

/-- Restrict right multiplication by a corner element to the simple socle
of the corresponding uniform regular summand. -/
def rightAction {e : R} (he : IsIdempotentElem e) {S : Ideal R}
    [IsSimpleModule R S] (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R))
    (hS : S ≤ Ideal.span {e}) :
    he.Corner →+* Schur R S where
  toFun x := MulOpposite.op
    { toFun := fun v => ⟨v.val * x.val, by
        let c : Components R := ⟨_, S, inferInstance, rfl⟩
        let : Ideal.IsTwoSided c.val := componentTwoSided c
        have hm : v.val * x.val ∈ c.val ⊓ Ideal.span {e} :=
          ⟨Ideal.mul_mem_right x.val c.val (S.le_isotypicComponent v.property),
            mul_mem_span_of_mul_eq (by rw [mul_assoc, Corner.val_mul he x])⟩
        rwa [inf_component_eq hU hS c, ite_eq_left rfl] at hm⟩
      map_add' a b := Subtype.ext (add_mul _ _ _)
      map_smul' a b := Subtype.ext (mul_assoc _ _ _) }
  map_one' := MulOpposite.unop_injective (LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hS v.property)
    change v.val * e = v.val
    rw [← hr, mul_assoc, he.eq]))
  map_zero' := MulOpposite.unop_injective (LinearMap.ext fun v => Subtype.ext (mul_zero _))
  map_add' a b := MulOpposite.unop_injective (LinearMap.ext fun v => Subtype.ext (mul_add _ _ _))
  map_mul' a b := MulOpposite.unop_injective (LinearMap.ext fun v => Subtype.ext (mul_assoc _ _ _).symm)

theorem rightAction_ker {e : R} (he : IsIdempotentElem e) {S : Ideal R}
    [IsSimpleModule R S] (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R))
    (hS : S ≤ Ideal.span {e}) (c : Components R)
    (hc : c.val = isotypicComponent R R S) (x : he.Corner) :
    rightAction he hU hS x = 0 ↔ x.val ∈ actionKernel c := by
  constructor
  · intro h a ha
    have hm : a * e ∈ c.val ⊓ Ideal.span {e} :=
      ⟨Ideal.mul_mem_right e c.val ha, mul_mem_span_of_mul_eq (by rw [mul_assoc, he.eq])⟩
    rw [inf_component_eq hU hS c, ite_eq_left hc] at hm
    have hz := congrArg (fun f : Schur R S => (f.unop ⟨a * e, hm⟩).val) h
    change (a * e) * x.val = 0 at hz
    rwa [mul_assoc, Corner.mul_val he x] at hz
  · intro h
    apply MulOpposite.unop_injective
    ext v
    change v.val * x.val = 0
    exact h v.val (hc ▸ S.le_isotypicComponent v.property)

end DartLean.KaschCSPI
