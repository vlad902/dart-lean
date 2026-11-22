module

public import DartLean.Slop.CommutativeAlgebra.GenericSmoothness
public import DartLean.Slop.CommutativeAlgebra.RegularityDescent
public import DartLean.Slop.Excellence.CompleteLocalJ0
public import DartLean.Slop.Fields.InseparableDiagram
public import DartLean.Slop.Excellence.JOneCriterion
public import DartLean.Slop.Excellence.CompleteNagata

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2): a Noetherian complete local
ring is J-2

This file runs Nagata's criterion (Stacks [07PC](https://stacks.math.columbia.edu/tag/07PC)) for a
Noetherian complete local ring `A`.  Concretely it proves the hypothesis of
`DartLean.isJ2_of_forall_finiteType_domain_isJ0` (= 07PC (2) ⟹ (1)): *every finite-type
`A`-algebra which is a domain is J-0*, which is condition (2) of 07PC.

Stacks' route for (4) ⟹ (2), specialised to a complete local base:

* replace `A` by `A ⧸ ker(A → S)`, a complete local **domain** with `A ⊆ S`;
* rectify the finitely generated field extension `Frac S / Frac A` by a finite purely inseparable
  base change (Algebra Lemma 10.42.4 = Stacks [04KM](https://stacks.math.columbia.edu/tag/04KM)):
  `K'/K` and `F'/F` finite purely inseparable with `F'/K'` separably generated;
* take `R'` = the integral closure of `A` in `K'`; it is module-finite over `A` because a
  Noetherian complete local domain is N-2 (`DartLean.isN2_of_isAdicComplete`, Stacks 032W), and it
  is J-0 because a domain module-finite over a Noetherian complete local domain is J-0
  (Stacks [07PI](https://stacks.math.columbia.edu/tag/07PI));
* `S' := S[R'] ⊆ F'` is a finite-type `R'`-algebra with `Frac S' = F'`, so it is J-0 by Stacks
  [07PB](https://stacks.math.columbia.edu/tag/07PB) (`isJ0_of_isJ0_of_formallySmooth`);
* `S ⊆ S'` is module-finite, so `S` is J-0 by Stacks
  [07PA](https://stacks.math.columbia.edu/tag/07PA).

The argument uses completeness only in the choice of `R'`, so it is stated for any Noetherian
domain `A` with `HasFiniteJ0Models A` (for every finite extension `K'` of `Frac A`, a J-0
subring `R' ⊆ K'` module-finite over `A` with fraction field `K'`; Stacks 07PC (4) asks this only
for purely inseparable `K'`) as `isJ0_of_finiteType_of_hasFiniteJ0Models_domain`, and
`hasFiniteJ0Models_of_isAdicComplete` supplies the hypothesis for complete local domains.
-/

section Fractions

/-- A domain sitting inside a field all of whose elements are fractions from it is a fraction
ring of it. -/
theorem isFractionRing_of_forall_exists {T L : Type u} [CommRing T] [IsDomain T] [Field L]
    [Algebra T L] (hinj : Function.Injective (algebraMap T L))
    (h : ∀ x : L, ∃ a : T, ∃ b : T, b ≠ 0 ∧ x * algebraMap T L b = algebraMap T L a) :
    IsFractionRing T L := by
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, ?_⟩⟩
  · refine isUnit_iff_exists_inv.mpr ⟨(algebraMap T L y)⁻¹, mul_inv_cancel₀ ?_⟩
    exact fun hy ↦ (mem_nonZeroDivisors_iff_ne_zero.mp y.property) (hinj (by simpa using hy))
  · obtain ⟨a, b, hb, hab⟩ := h z
    exact ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, hab⟩
  · simpa using hinj hxy

end Fractions

/-- **Condition (4) of Stacks [07PC](https://stacks.math.columbia.edu/tag/07PC)** for a domain
`A`, asked for every finite extension of `Frac A` (not only purely inseparable ones): every
finite extension `K'` of `Frac A` contains a module-finite `A`-subalgebra with fraction field `K'`
which is J-0. -/
def HasFiniteJ0Models (A : Type u) [CommRing A] [IsDomain A] : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra (FractionRing A) K'] [Algebra A K']
    [IsScalarTower A (FractionRing A) K'], Module.Finite (FractionRing A) K' →
      ∃ R' : Subalgebra A K', Module.Finite A R' ∧ IsFractionRing R' K' ∧ IsJ0 R'

section Criterion

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
variable (S : Type u) [CommRing S] [IsDomain S] [Algebra A S] [Algebra.FiniteType A S]

/-- **Stacks [07PC](https://stacks.math.columbia.edu/tag/07PC), `(4) ⟹ (2)`, domain form**: if
`A` is a Noetherian domain with `HasFiniteJ0Models A`, then every finite-type `A`-algebra which is
a domain containing `A` is J-0. -/
theorem isJ0_of_finiteType_of_hasFiniteJ0Models_domain (hA : HasFiniteJ0Models A)
    (hinj : Function.Injective (algebraMap A S)) : IsJ0 S := by
  classical
  have hNoethS : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing A S
  set K := FractionRing A with hK
  set F := FractionRing S with hF
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    ((IsFractionRing.injective S F).comp hinj)
  let : Algebra K F := FractionRing.liftAlgebra A F
  have : IsScalarTower A K F := FractionRing.isScalarTower_liftAlgebra A F
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.comp A S F
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp (R := A) (S := K) (T := F)
  -- Stacks 04KM: rectify `F / K` by a finite base change
  obtain ⟨K', F', _, _, _, _, _, _, _, _, hKK', hFF', hgen, hsm⟩ :=
    exists_purelyInseparable_formallySmooth K F
  let : Algebra A K' := ((algebraMap K K').comp (algebraMap A K)).toAlgebra
  have htowAKK' : IsScalarTower A K K' := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨R', hfinAR', hfracR', hJ0R'⟩ := hA K' hKK'
  have hinjAK' : Function.Injective (algebraMap A K') := by
    rw [IsScalarTower.algebraMap_eq A K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective A K)
  have hinjAR' : Function.Injective (algebraMap A R') := by
    intro x y hxy
    exact hinjAK' (congrArg (Subtype.val) hxy)
  have hnoethR' : IsNoetherianRing R' := IsNoetherianRing.of_finite A R'
  -- the compositum `S' = S[R'] ⊆ F'`
  let : Algebra S F' := ((algebraMap F F').comp (algebraMap S F)).toAlgebra
  have htowSFF' : IsScalarTower S F F' := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A F' := ((algebraMap S F').comp (algebraMap A S)).toAlgebra
  have htowASF' : IsScalarTower A S F' := IsScalarTower.of_algebraMap_eq' rfl
  have htowAK'F' : IsScalarTower A K' F' := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    change algebraMap S F' (algebraMap A S x) = _
    rw [show algebraMap A K' x = algebraMap K K' (algebraMap A K x) from rfl,
      ← IsScalarTower.algebraMap_apply K K' F']
    change algebraMap F F' (algebraMap S F (algebraMap A S x)) = _
    rw [← IsScalarTower.algebraMap_apply A S F, IsScalarTower.algebraMap_apply A K F,
      ← IsScalarTower.algebraMap_apply K F F']
  have htowR'K'F' : IsScalarTower R' K' F' := inferInstance
  have htowAR'F' : IsScalarTower A R' F' := inferInstance
  obtain ⟨gen, hgenspan⟩ : ∃ gen : Finset R', Submodule.span A (gen : Set R') = ⊤ :=
    Module.finite_def.mp hfinAR'
  set T : Set F' := (algebraMap R' F') '' (gen : Set R') with hT
  have hTfin : T.Finite := (gen.finite_toSet).image _
  have hTint : ∀ x ∈ T, IsIntegral S x := by
    rintro _ ⟨r, -, rfl⟩
    have h0 : IsIntegral A (r : K') := (Algebra.IsIntegral.isIntegral (R := A) r).map R'.val
    have h1 : IsIntegral A (algebraMap K' F' (r : K')) :=
      h0.map (IsScalarTower.toAlgHom A K' F')
    have h2 : algebraMap R' F' r = algebraMap K' F' (r : K') := by
      rw [IsScalarTower.algebraMap_apply R' K' F']; rfl
    rw [h2]
    exact h1.tower_top
  set S' := Algebra.adjoin S T with hS'
  have hrange : ∀ r : R', algebraMap R' F' r ∈ S' := by
    intro r
    have hr : r ∈ Submodule.span A (gen : Set R') := hgenspan ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add] using Subalgebra.add_mem _ hx hy
    | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul]
        refine Subalgebra.mul_mem _ ?_ hx
        rw [← IsScalarTower.algebraMap_apply A R' F', IsScalarTower.algebraMap_apply A S F']
        exact Subalgebra.algebraMap_mem _ _
  have hfinSS' : Module.Finite S S' := Algebra.finite_adjoin_of_finite_of_isIntegral hTfin hTint
  let : Algebra R' S' := ((algebraMap R' F').codRestrict S' hrange).toAlgebra
  have htowR'S'F' : IsScalarTower R' S' F' := IsScalarTower.of_algebraMap_eq' rfl
  have hinjS'F' : Function.Injective (algebraMap S' F') := Subtype.val_injective
  have hinjR'F' : Function.Injective (algebraMap R' F') := by
    intro x y hxy
    rw [IsScalarTower.algebraMap_apply R' K' F'] at hxy
    exact Subtype.val_injective ((algebraMap K' F').injective hxy)
  have hinjR'S' : Function.Injective (algebraMap R' S') := by
    intro x y hxy
    refine hinjR'F' ?_
    rw [IsScalarTower.algebraMap_apply R' S' F', IsScalarTower.algebraMap_apply R' S' F', hxy]
  -- `Frac S' = F'`: `F'` is generated by `F` and `K'`, both fraction fields of subrings of `S'`
  have hfracS' : IsFractionRing S' F' := by
    refine isFractionRing_of_forall_exists hinjS'F' fun x ↦ ?_
    have hx : x ∈ Algebra.adjoin F (Set.range (algebraMap K' F')) := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        obtain ⟨r, d, hd, hrd⟩ := IsFractionRing.div_surjective (A := R') (K := K') k
        have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
        have hdK : algebraMap R' K' d ≠ 0 := fun h ↦ hd0 (Subtype.ext h)
        refine ⟨algebraMap R' S' r, algebraMap R' S' d, ?_, ?_⟩
        · intro h0
          exact hd0 (hinjR'S' (by rw [map_zero]; exact h0))
        · rw [← IsScalarTower.algebraMap_apply R' S' F',
            ← IsScalarTower.algebraMap_apply R' S' F',
            IsScalarTower.algebraMap_apply R' K' F', IsScalarTower.algebraMap_apply R' K' F',
            ← map_mul, ← hrd, div_mul_cancel₀ _ hdK]
    | algebraMap y =>
        obtain ⟨s, t, ht, hst⟩ := IsFractionRing.div_surjective (A := S) (K := F) y
        have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
        have htF : algebraMap S F t ≠ 0 := fun h ↦ ht0 (IsFractionRing.to_map_eq_zero_iff.mp h)
        refine ⟨algebraMap S S' s, algebraMap S S' t, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (algebraMap S' F') h0
          rw [← IsScalarTower.algebraMap_apply S S' F', map_zero,
            IsScalarTower.algebraMap_apply S F F'] at h1
          exact htF ((algebraMap F F').injective (by rw [h1, map_zero]))
        · rw [← IsScalarTower.algebraMap_apply S S' F',
            ← IsScalarTower.algebraMap_apply S S' F',
            IsScalarTower.algebraMap_apply S F F', IsScalarTower.algebraMap_apply S F F',
            ← map_mul, ← hst, div_mul_cancel₀ _ htF]
    | add u v _ _ hu hv =>
        obtain ⟨a, b, hb, hab⟩ := hu
        obtain ⟨c, d, hd, hcd⟩ := hv
        refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, add_mul, ← mul_assoc u,
          hab, mul_comm (algebraMap S' F' b), ← mul_assoc v, hcd]
    | mul u v _ _ hu hv =>
        obtain ⟨a, b, hb, hab⟩ := hu
        obtain ⟨c, d, hd, hcd⟩ := hv
        refine ⟨a * c, b * d, mul_ne_zero hb hd, ?_⟩
        rw [map_mul, map_mul, show u * v * (algebraMap S' F' b * algebraMap S' F' d) =
          (u * algebraMap S' F' b) * (v * algebraMap S' F' d) by ring, hab, hcd]
  -- `S'` is a finite-type `R'`-algebra, and `S ⊆ S'` is module-finite
  have hftSS' : Algebra.FiniteType S S' := Module.Finite.finiteType _
  have hftAS' : Algebra.FiniteType A S' := Algebra.FiniteType.trans ‹_› hftSS'
  have htowAR'S' : IsScalarTower A R' S' := IsScalarTower.of_algebraMap_eq fun a ↦ by
    refine hinjS'F' ?_
    rw [← IsScalarTower.algebraMap_apply A S' F', ← IsScalarTower.algebraMap_apply R' S' F',
      ← IsScalarTower.algebraMap_apply A R' F']
  have hftR'S' : Algebra.FiniteType R' S' :=
    Algebra.FiniteType.of_restrictScalars_finiteType A R' S'
  have hJ0S' : IsJ0 (S' : Subalgebra S F') :=
    isJ0_of_isJ0_of_formallySmooth (R := R') (S := S') hinjR'S' K' F' hJ0R'
  have hinjSS' : Function.Injective (algebraMap S S') := by
    intro x y hxy
    refine (IsFractionRing.injective S F) ((algebraMap F F').injective ?_)
    rw [← IsScalarTower.algebraMap_apply S F F', ← IsScalarTower.algebraMap_apply S F F',
      IsScalarTower.algebraMap_apply S S' F', IsScalarTower.algebraMap_apply S S' F', hxy]
  exact isJ0_of_module_finite_of_isJ0 hinjSS' hJ0S'

end Criterion

section Assembly

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- A Noetherian complete local domain has finite J-0 models: for a finite extension `K'` of
`Frac A`, the integral closure of `A` in `K'` is module-finite over `A` (`A` is N-2, Stacks 032W)
and J-0 (Stacks [07PI](https://stacks.math.columbia.edu/tag/07PI)). -/
theorem hasFiniteJ0Models_of_isAdicComplete : HasFiniteJ0Models A := by
  intro K' _ _ _ _ hKK'
  have : Module.Finite A (integralClosure A K') :=
    isN2_of_isAdicComplete A (FractionRing A) K' hKK'
  have hinjAK' : Function.Injective (algebraMap A K') := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K']
    exact (algebraMap (FractionRing A) K').injective.comp (IsFractionRing.injective A _)
  exact ⟨integralClosure A K', this,
    integralClosure.isFractionRing_of_finite_extension (FractionRing A) K',
    isJ0_of_module_finite_of_isAdicComplete fun x y hxy ↦ hinjAK' (congrArg Subtype.val hxy)⟩

/-- **Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2), the key step**: a finite-type
algebra over a Noetherian complete local **domain** which is a domain and contains it is J-0. -/
theorem isJ0_of_finiteType_of_isAdicComplete_domain
    (S : Type u) [CommRing S] [IsDomain S] [Algebra A S] [Algebra.FiniteType A S]
    (hinj : Function.Injective (algebraMap A S)) : IsJ0 S :=
  isJ0_of_finiteType_of_hasFiniteJ0Models_domain A S (hasFiniteJ0Models_of_isAdicComplete A) hinj

end Assembly

section Main

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- **Condition (2) of Stacks [07PC]** for a Noetherian complete local ring: every finite-type
`A`-algebra which is a domain is J-0.  This is the substance of Stacks
[07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2). -/
theorem isJ0_of_finiteType_of_isAdicComplete
    (S : Type u) [CommRing S] [IsDomain S] [Algebra A S] [Algebra.FiniteType A S] : IsJ0 S := by
  classical
  set p : Ideal A := RingHom.ker (algebraMap A S) with hp
  have hpp : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra (A ⧸ p) S :=
    (Ideal.Quotient.lift p (algebraMap A S) fun _ ha ↦ ha).toAlgebra
  have htow : IsScalarTower A (A ⧸ p) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : IsLocalRing (A ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal (A ⧸ p)) (A ⧸ p) := isAdicComplete_quotient p
  have : Algebra.FiniteType (A ⧸ p) S := Algebra.FiniteType.of_restrictScalars_finiteType A _ S
  have hinj : Function.Injective (algebraMap (A ⧸ p) S) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    change RingHom.ker (Ideal.Quotient.lift p (algebraMap A S) _) = ⊥
    rw [Ideal.ker_quotient_lift, ← hp, Ideal.map_quotient_self]
  exact isJ0_of_finiteType_of_isAdicComplete_domain (A ⧸ p) S hinj

/-- **Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2)**: a Noetherian complete local
ring is J-2. -/
@[stacks 07PJ "(2)"]
theorem IsJ2.of_isAdicComplete : IsJ2 A :=
  isJ2_of_forall_finiteType_domain_isJ0
    (fun S _ _ _ _ ↦ isJ0_of_finiteType_of_isAdicComplete A S)

end Main

end DartLean
