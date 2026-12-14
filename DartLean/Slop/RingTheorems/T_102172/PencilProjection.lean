module

public import DartLean.Slop.RingTheorems.T_102172.SectionSpecialization
public import DartLean.Slop.RingTheorems.T_102172.Certificate

@[expose] public section

/-! # The projection from integral sections to pair relations -/

section

/-! ## Descent of specialized relation coordinates at height one -/

namespace DartLean.J2JapaneseDenominators

variable {A T M : Type*} [CommRing A] [CommRing T] [IsDomain T] [Algebra A T]
  [AddCommGroup M] [Module A M]

private noncomputable abbrev intoFraction : T × T →ₗ[T] FractionRing T × FractionRing T :=
  ((Algebra.ofId T (FractionRing T)).toLinearMap).prodMap
    ((Algebra.ofId T (FractionRing T)).toLinearMap)

/-- A pair of fraction-valued linear coordinates descends to the normal base if both
coordinates belong to each of its height-one orders. -/
@[no_expose] noncomputable def descendPair (hT : IsKrullDomainPred T)
    (f : M →ₗ[A] FractionRing T × FractionRing T)
    (hf : ∀ x (P : KrullSections.HeightOne T),
      (f x).1 ∈ heightOneOrder P ∧ (f x).2 ∈ heightOneOrder P) :
    M →ₗ[A] T × T :=
  let g := intoFraction (T := T)
  let hg : Function.Injective g := fun x y h => Prod.ext
    (IsFractionRing.injective T _ (congrArg Prod.fst h))
    (IsFractionRing.injective T _ (congrArg Prod.snd h))
  ((LinearEquiv.ofInjective g hg).symm.restrictScalars A).toLinearMap.comp
    (f.codRestrict (g.range.restrictScalars A) fun x => by
      obtain ⟨a, ha⟩ := mem_base_range_of_mem_heightOneOrders hT (fun P => (hf x P).1)
      obtain ⟨b, hb⟩ := mem_base_range_of_mem_heightOneOrders hT (fun P => (hf x P).2)
      exact ⟨(a, b), Prod.ext ha hb⟩)

theorem descendPair_map (hT : IsKrullDomainPred T)
    (f : M →ₗ[A] FractionRing T × FractionRing T)
    (hf : ∀ x (P : KrullSections.HeightOne T),
      (f x).1 ∈ heightOneOrder P ∧ (f x).2 ∈ heightOneOrder P) (x : M) :
    let b := descendPair hT f hf x
    (algebraMap T (FractionRing T) b.1, algebraMap T (FractionRing T) b.2) = f x := by
  let g := intoFraction (T := T)
  let hg : Function.Injective g := fun x y h => Prod.ext
    (IsFractionRing.injective T _ (congrArg Prod.fst h))
    (IsFractionRing.injective T _ (congrArg Prod.snd h))
  let e := LinearEquiv.ofInjective g hg
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x, (by
    obtain ⟨a, ha⟩ := mem_base_range_of_mem_heightOneOrders hT (fun P => (hf x P).1)
    obtain ⟨b, hb⟩ := mem_base_range_of_mem_heightOneOrders hT (fun P => (hf x P).2)
    exact ⟨(a, b), Prod.ext ha hb⟩)⟩)

/-- Descend a relation, with the relation over the fraction field certifying membership
in the kernel over the base. -/
noncomputable def descendPairKernel (hT : IsKrullDomainPred T) {a b : T}
    (f : M →ₗ[A] FractionRing T × FractionRing T)
    (hf : ∀ x (P : KrullSections.HeightOne T),
      (f x).1 ∈ heightOneOrder P ∧ (f x).2 ∈ heightOneOrder P)
    (hr : ∀ x, algebraMap T (FractionRing T) a * (f x).1 +
      algebraMap T (FractionRing T) b * (f x).2 = 0) :
    M →ₗ[A] pairKernel a b :=
  (descendPair hT f hf).codRestrict ((pairKernel a b).restrictScalars A) fun x => by
    refine mem_pairKernel.mpr (IsFractionRing.injective T (FractionRing T) ?_)
    rw [map_zero, map_add, map_mul, map_mul, ← hr x, ← descendPair_map hT f hf x]

/-- Any base pair lifting the fraction coordinates is the descended pair. -/
theorem descendPairKernel_eq (hT : IsKrullDomainPred T) {a b : T}
    (f : M →ₗ[A] FractionRing T × FractionRing T)
    (hf : ∀ x (P : KrullSections.HeightOne T),
      (f x).1 ∈ heightOneOrder P ∧ (f x).2 ∈ heightOneOrder P)
    (hr : ∀ x, algebraMap T (FractionRing T) a * (f x).1 +
      algebraMap T (FractionRing T) b * (f x).2 = 0)
    {x : M} {p q : T}
    (hx : f x = (algebraMap T (FractionRing T) p, algebraMap T (FractionRing T) q)) :
    (descendPairKernel hT f hf hr x).val = (p, q) := by
  have he := (descendPair_map hT f hf x).trans hx
  exact Prod.ext (IsFractionRing.injective T _ (congrArg Prod.fst he))
    (IsFractionRing.injective T _ (congrArg Prod.snd he))

end DartLean.J2JapaneseDenominators

end

section

/-! ## The pair projection and integral lifts from a specialized pencil -/

namespace DartLean.J2JapaneseSection

open J2JapaneseDenominators LaurentPolynomial

variable {A T U : Type*} [CommRing A] [CommRing T] [IsDomain T] [Algebra A T]
  [CommRing U] [Algebra A U]

/-- The order map and its finite-order specialization give integral lifts once the
height-one orders certify membership of the two fraction coordinates. -/
theorem exists_pencilProjection (hT : IsKrullDomainPred T)
    (ε : A) (c : LaurentPolynomial A) (hc₀ : c ∈ supported A (Set.Ici 0))
    (hc₁ : c ∈ supported A (Set.Iic 3)) (cuts : List A) (a b : A)
    {n : ℕ} (hn : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0) :
    let s := pencilSection ε c hc₀ hc₁ cuts a b hn
    let f := algebraMap A (FractionRing T)
    let t := s.map f
    letI : Algebra A t.Sections := Algebra.compHom _ f
    letI : IsScalarTower A (FractionRing T) t.Sections := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (_hi : Function.Injective (mulSection s.ε s.c s.g s.h))
      (hj : Function.Injective (mulSection t.ε t.c t.g t.h))
      (embed : s.Sections →ₐ[A] U) (spec : U →ₐ[A] t.Sections),
      (∀ x, spec (embed x) = s.specialize f x) →
      (∀ x, IsIntegral A (embed x)) →
      (∀ x : integralClosure A U, ∀ P : KrullSections.HeightOne T,
        let p := pencilPairCoordinates n (t.coordinates hj (spec x.val))
        p.1 ∈ heightOneOrder P ∧ p.2 ∈ heightOneOrder P) →
      ∃ project : integralClosure A U →ₗ[A] pairKernel (algebraMap A T a) (algebraMap A T b),
        ∀ x z : A, a * x + b * z ∈ Ideal.ofList cuts →
          ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z) := by
  intro s f t hi hj embed spec hcomp hint hlocal
  let : Algebra A t.Sections := Algebra.compHom _ f
  let : IsScalarTower A (FractionRing T) t.Sections := IsScalarTower.of_algebraMap_eq' rfl
  let row : t.Sections →ₗ[FractionRing T] FractionRing T × FractionRing T :=
    (pencilPairCoordinates n).comp (t.coordinates hj)
  let pair : integralClosure A U →ₗ[A] FractionRing T × FractionRing T :=
    (row.restrictScalars A).comp (spec.toLinearMap.comp (integralClosure A U).val.toLinearMap)
  have he (x : A) : f x = algebraMap T (FractionRing T) (algebraMap A T x) :=
    IsScalarTower.algebraMap_apply A T (FractionRing T) x
  have hr (m : integralClosure A U) :
      algebraMap T (FractionRing T) (algebraMap A T a) * (pair m).1 +
        algebraMap T (FractionRing T) (algebraMap A T b) * (pair m).2 = 0 := by
    rw [← he a, ← he b]
    exact pencilPairCoordinates_is_relation f ε c hc₀ hc₁ cuts a b hn
      (fun i => by rw [he, hcut, map_zero]) hj (spec m.val)
  refine ⟨descendPairKernel hT pair hlocal hr, fun x z hx => ?_⟩
  obtain ⟨v, hv⟩ := exists_pencilSection_relation ε c hc₀ hc₁ cuts a b x z hn hi hx
  refine ⟨⟨embed v, hint v⟩, descendPairKernel_eq hT pair hlocal hr ?_⟩
  change pencilPairCoordinates n (t.coordinates hj (spec (embed v))) = _
  rw [hcomp, pencilPairCoordinates_specialize f n s hi hj, hv, he x, he z]

end DartLean.J2JapaneseSection

end
