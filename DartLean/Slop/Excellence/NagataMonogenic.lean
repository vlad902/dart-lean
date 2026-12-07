module

public import DartLean.Slop.Excellence.NagataStep5Global
public import DartLean.Slop.Excellence.PolynomialN2

@[expose] public section

/-! # Nagata's theorem, Steps 2–4: monogenic extensions of Nagata domains

Stacks [0334](https://stacks.math.columbia.edu/tag/0334) (Algebra, Proposition 10.162.15):

* **Steps 3–4** (`isN2_of_adjoin_eq_top`): *if `R` is a Nagata domain and `S ⊇ R` is a domain
  generated over `R` by one element `x`, then `S` is N-2.*  If `x` is transcendental, `S ≅ R[X]`
  is N-2 by Stacks 032O (`isN2_polynomial`).  If `x` is algebraic, then for a finite extension `L`
  of `Frac S` the integral closure `R'` of `R` in `L` is finite over `R`, normal, Nagata, with
  fraction field `L`.  `S' = R'[x] ⊆ L` is N-1 by Step 5 (`NagataStep5.isN1_adjoin`), and the
  integral closure of `S` in `L` is that of `S'`, which is spanned over `S` by products of
  generators of `R'` over `R` and of the integral closure over `S'`
  (`isN2_of_isAlgebraic_of_adjoin_eq_top`).
* **Step 2** (`IsNagata.polynomial`): *`R` Nagata ⟹ `R[X]` Nagata*, since `R[X] ⧸ Q` is a
  monogenic extension of the Nagata domain `R ⧸ (Q ∩ R)`.
-/

universe u

namespace DartLean

open Polynomial

open scoped nonZeroDivisors Pointwise

/-- If `z` is integral over `T` and the image of every element of `T` is integral over `S`, then
`z` is integral over `S`. -/
theorem isIntegral_of_isIntegral_of_forall {S T L : Type*} [CommRing S] [CommRing T] [CommRing L]
    [Nontrivial L] [Algebra S L] [Algebra T L] (hT : ∀ t : T, IsIntegral S (algebraMap T L t))
    {z : L} (hz : IsIntegral T z) : IsIntegral S z := by
  obtain ⟨p, hpm, hp⟩ := hz
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := p.map (algebraMap T L)) (hpm.map _)
    ?_ ?_ ?_
  · rw [hpm.natDegree_map]
    intro h0
    rw [hpm.natDegree_eq_zero.mp h0, eval₂_one] at hp
    exact one_ne_zero hp
  · rw [eval_map, hp]; exact isIntegral_zero
  · intro i; rw [coeff_map]; exact hT _

/-- If `z` is integral over `S` and the image of `S` lies in a subalgebra `T`, then `z` is
integral over `T`. -/
theorem isIntegral_subalgebra_of_forall_mem {S A L : Type*} [CommRing S] [CommRing A]
    [CommRing L] [Algebra S L] [Algebra A L] (T : Subalgebra A L)
    (hS : ∀ s : S, algebraMap S L s ∈ T) {z : L} (hz : IsIntegral S z) : IsIntegral T z := by
  obtain ⟨p, hpm, hp⟩ := hz
  have hl : p.map (algebraMap S L) ∈ lifts (algebraMap T L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hS _⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hq, eval_map, hp]

/-- Auxiliary lemma for `isN2_of_isAlgebraic_of_adjoin_eq_top`: if `M` is the submodule
underlying the integral closure of `S` in `L`, then it is spanned over `S` by products of a
spanning set of the integral closure of `R` and one of the integral closure of `S'`.  Keeping
this argument in a separate declaration gives it its own heartbeat budget. -/
private theorem integralClosure_eq_span_mul {S A L : Type u} [CommRing S] [CommRing A]
    [CommRing L] [Nontrivial L] [Algebra S L] [Algebra A L]
    (M : Submodule S L) (hMmem : ∀ z : L, z ∈ M ↔ IsIntegral S z)
    (S' : Subalgebra A L) (hSS' : ∀ s : S, algebraMap S L s ∈ S')
    (N : Submodule S L) (G : Set L) (hS'N : ∀ z ∈ S', z ∈ N)
    (φ : integralClosure S' L →ₗ[S'] L) (hφ : ∀ a, φ a = (a : L))
    (H : Finset (integralClosure S' L))
    (hH : Submodule.span S' (H : Set (integralClosure S' L)) = ⊤)
    (HL : Set L) (hHL : HL = φ '' (H : Set (integralClosure S' L)))
    (h1N : (1 : L) ∈ N)
    (hNH : N * Submodule.span S HL ≤ Submodule.span S (G * HL))
    (hNM : N * Submodule.span S (G * HL) ≤ Submodule.span S (G * HL))
    (hGint : ∀ a ∈ G, IsIntegral S a)
    (hS'int : ∀ t : S', IsIntegral S (algebraMap S' L t)) :
    M = Submodule.span S (G * HL) := by
  refine le_antisymm (fun z hz => ?_) ?_
  · have hzint : IsIntegral S z := (hMmem z).mp hz
    have hz' : IsIntegral S' z := isIntegral_subalgebra_of_forall_mem S' hSS' hzint
    have h0 : (⟨z, hz'⟩ : integralClosure S' L) ∈ Submodule.span S' (H : Set _) := by
      rw [hH]; trivial
    have h1 : z ∈ (Submodule.span S' (H : Set (integralClosure S' L))).map φ :=
      ⟨⟨z, hz'⟩, h0, hφ _⟩
    rw [Submodule.map_span] at h1
    rw [← hHL] at h1
    clear h0 hzint hz' hz
    induction h1 using Submodule.span_induction with
    | mem h hh =>
      have h2 := hNH (Submodule.mul_mem_mul h1N (Submodule.subset_span hh))
      rwa [one_mul] at h2
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a v _ hv =>
      rw [Algebra.smul_def]
      exact hNM (Submodule.mul_mem_mul (hS'N a.val a.property) hv)
  · rw [hHL, Submodule.span_le]
    rintro _ ⟨a, ha, b, ⟨b', hb', hb_eq⟩, rfl⟩
    have ha' : IsIntegral S a := hGint a ha
    have hb' : IsIntegral S (b' : L) := isIntegral_of_isIntegral_of_forall hS'int b'.property
    rw [← hb_eq, hφ]
    exact (hMmem _).mpr (ha'.mul hb')

/-- **Stacks 0334, Step 4.**  A domain `S` generated by one element `x` algebraic over a Nagata
domain `R ⊆ S` is N-2. -/
theorem isN2_of_isAlgebraic_of_adjoin_eq_top {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (hR : IsNagata R)
    (hinj : Function.Injective (algebraMap R S)) (x : S) (hx : Algebra.adjoin R {x} = ⊤)
    (halg : IsAlgebraic R x) : IsN2 S := by
  classical
  have := hR.isNoetherianRing
  intro K' _ _ _ L _ _ _ _ hfin
  let _ : Algebra R K' := ((algebraMap S K').comp (algebraMap R S)).toAlgebra
  have _ : IsScalarTower R S K' := .of_algebraMap_eq' rfl
  let _ : Algebra R L := ((algebraMap K' L).comp (algebraMap R K')).toAlgebra
  have _ : IsScalarTower R K' L := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap K' L (algebraMap S K' (algebraMap R S r)) = _
    rw [← IsScalarTower.algebraMap_apply S K' L]
  have hRK' : Function.Injective (algebraMap R K') := (IsFractionRing.injective S K').comp hinj
  -- `F = Frac R`, and `K'` is a finite extension of `F` (generated by the algebraic `x`)
  set F := FractionRing R
  let _ : Algebra F K' := (IsFractionRing.lift hRK').toAlgebra
  have _ : IsScalarTower R F K' :=
    .of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hRK' r).symm
  let _ : Algebra F L := ((algebraMap K' L).comp (algebraMap F K')).toAlgebra
  have _ : IsScalarTower F K' L := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R L r = algebraMap K' L (algebraMap F K' (algebraMap R F r))
    rw [← IsScalarTower.algebraMap_apply R F K']
    rfl
  set y' := algebraMap S K' x
  have hy' : IsIntegral F y' := by
    have h1 : IsAlgebraic R y' := halg.algHom (IsScalarTower.toAlgHom R S K')
    exact (h1.extendScalars (IsFractionRing.injective R F)).isIntegral
  set E := IntermediateField.adjoin F {y'}
  have hSE : ∀ s : S, algebraMap S K' s ∈ E := by
    intro s
    have hs : s ∈ Algebra.adjoin R {x} := hx ▸ Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.mem_adjoin_simple_self F y'
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R S K', IsScalarTower.algebraMap_apply R F K']
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact E.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact E.mul_mem ha hb
  have hEtop : E = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    exact E.div_mem (hSE a) (hSE b)
  have hEfin : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hy'
  have _ : Module.Finite F K' := by
    have : FiniteDimensional F (⊤ : IntermediateField F K') := hEtop ▸ hEfin
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have _ : Module.Finite K' L := hfin
  have hFL : Module.Finite F L := Module.Finite.trans K' L
  -- `R'` := the integral closure of `R` in `L`: finite, normal, Nagata, with fraction field `L`
  have hRN2 : IsN2 R := (hR.isN2 ⊥).of_ringEquiv (RingEquiv.quotientBot R)
  set R' := integralClosure R L
  have _ : Module.Finite R R' := hRN2 F L hFL
  have _ : FiniteDimensional F L := hFL
  have _ : IsFractionRing R' L := IsIntegralClosure.isFractionRing_of_finite_extension R F L R'
  have _ : IsIntegrallyClosed R' := IsIntegrallyClosed.of_isIntegrallyClosedIn (R := R') L
  have hR' : IsNagata R' := hR.of_moduleFinite
  -- `S' = R'[y] ⊆ L` is N-1 (Step 5)
  set y := algebraMap S L x
  set S' := Algebra.adjoin R' {y}
  have _ : IsFractionRing S' L := by
    refine IsFractionRing.of_field S' L fun z => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R') z
    exact ⟨algebraMap R' S' a, algebraMap R' S' b, by
      simp only [← IsScalarTower.algebraMap_apply]⟩
  have hfinS' : Module.Finite S' (integralClosure S' L) := NagataStep5.isN1_adjoin hR' y L
  -- `S'` is spanned over `S` by generators of `R'` over `R`
  obtain ⟨g, hg⟩ := (Module.Finite.fg_top : (⊤ : Submodule R R').FG)
  set G : Set L := Subtype.val '' (g : Set R')
  set N : Submodule S L := Submodule.span S G
  have hR'N : ∀ r : R', (r : L) ∈ N := by
    intro r
    have h0 : r ∈ Submodule.span R (g : Set R') := by rw [hg]; trivial
    have h1 := Submodule.mem_map_of_mem (f := (Subalgebra.toSubmodule R').subtype) h0
    rw [Submodule.map_span] at h1
    exact Submodule.span_le_restrictScalars R S G h1
  have hNmul : N * N ≤ N := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact hR'N (a * b)
  have hS'N : ∀ z ∈ S', z ∈ N := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      have h1 := N.smul_mem x (hR'N 1)
      rwa [Algebra.smul_def, OneMemClass.coe_one, mul_one] at h1
    | algebraMap r => exact hR'N r
    | add a b _ _ ha hb => exact N.add_mem ha hb
    | mul a b _ _ ha hb => exact hNmul (Submodule.mul_mem_mul ha hb)
  -- the integral closure of `S` in `L`, packaged as a submodule to avoid expensive defeq checks
  set M : Submodule S L := Subalgebra.toSubmodule (integralClosure S L) with hM
  have hMmem : ∀ z : L, z ∈ M ↔ IsIntegral S z := by
    intro z
    rw [hM]
    exact Iff.rfl
  have hNle : N ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨a, -, rfl⟩
    exact (hMmem _).mpr ((a.property : IsIntegral R (a : L)).tower_top)
  have hS'int : ∀ t : S', IsIntegral S (algebraMap S' L t) := fun t => hNle (hS'N t.val t.property)
  have hSS' : ∀ s : S, algebraMap S L s ∈ S' := by
    intro s
    have hs : s ∈ Algebra.adjoin R {x} := hx ▸ Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact Algebra.self_mem_adjoin_singleton R' y
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R S L]
      exact S'.algebraMap_mem (algebraMap R R' r)
    | add a b _ _ ha hb => rw [map_add]; exact S'.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact S'.mul_mem ha hb
  -- the integral closure of `S` in `L` is spanned by `G * H`
  obtain ⟨H, hH⟩ := (Module.Finite.fg_top : (⊤ : Submodule S' (integralClosure S' L)).FG)
  let φ : integralClosure S' L →ₗ[S'] L := (Subalgebra.val (integralClosure S' L)).toLinearMap
  set HL : Set L := φ '' (H : Set (integralClosure S' L)) with hHL
  have hNH : N * Submodule.span S HL ≤ Submodule.span S (G * HL) := by
    rw [Submodule.span_mul_span]
  have hNM : N * Submodule.span S (G * HL) ≤ Submodule.span S (G * HL) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, _, ⟨b, hb, h, hh, rfl⟩, rfl⟩
    change a * (b * h) ∈ _
    rw [← mul_assoc]
    exact hNH (Submodule.mul_mem_mul (hNmul (Submodule.mul_mem_mul (Submodule.subset_span ha)
      (Submodule.subset_span hb))) (Submodule.subset_span hh))
  have hclosure : M = Submodule.span S (G * HL) :=
    integralClosure_eq_span_mul M hMmem S' hSS' N G hS'N φ (fun _ => rfl) H hH HL hHL
      (hR'N 1) hNH hNM (fun a ha => hNle (Submodule.subset_span ha)) hS'int
  have hfg : M.FG :=
    hclosure ▸ Submodule.fg_span ((g.finite_toSet.image _).mul (H.finite_toSet.image _))
  exact Module.Finite.iff_fg.mpr hfg

/-- **Stacks 0334, Steps 3–4.**  A domain `S` generated by one element over a Nagata domain
`R ⊆ S` is N-2. -/
theorem isN2_of_adjoin_eq_top {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] (hR : IsNagata R) (hinj : Function.Injective (algebraMap R S)) (x : S)
    (hx : Algebra.adjoin R {x} = ⊤) : IsN2 S := by
  by_cases halg : IsAlgebraic R x
  · exact isN2_of_isAlgebraic_of_adjoin_eq_top hR hinj x hx halg
  · have := hR.isNoetherianRing
    have hRN2 : IsN2 R := (hR.isN2 ⊥).of_ringEquiv (RingEquiv.quotientBot R)
    have hinj' : Function.Injective (aeval x : R[X] →ₐ[R] S) :=
      transcendental_iff_injective.mp halg
    have hsurj : Function.Surjective (aeval x : R[X] →ₐ[R] S) := by
      intro s
      have hs : s ∈ (aeval x : R[X] →ₐ[R] S).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval, hx]; trivial
      exact hs
    exact (isN2_polynomial hRN2).of_ringEquiv
      (RingEquiv.ofBijective (aeval x : R[X] →ₐ[R] S) ⟨hinj', hsurj⟩)

/-- **Stacks 0334, Step 2.**  A polynomial ring over a Nagata ring is Nagata. -/
theorem IsNagata.polynomial {R : Type u} [CommRing R] (hR : IsNagata R) : IsNagata R[X] := by
  have := hR.isNoetherianRing
  refine ⟨inferInstance, fun Q hQ => ?_⟩
  set p := Q.comap (algebraMap R R[X])
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hRp : IsNagata (R ⧸ p) := hR.quotient p
  have hinj : Function.Injective (algebraMap (R ⧸ p) (R[X] ⧸ Q)) :=
    Ideal.algebraMap_quotient_injective
  set x := Ideal.Quotient.mk Q (X : R[X])
  have hx : Algebra.adjoin (R ⧸ p) {x} = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hR : Algebra.adjoin R {x} = ⊤ := by
      have := Algebra.adjoin_image R (Ideal.Quotient.mkₐ R Q) {(X : R[X])}
      rw [Set.image_singleton, Polynomial.adjoin_X, Algebra.map_top,
        (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective R Q)] at this
      exact this
    have hle : Algebra.adjoin R {x} ≤ (Algebra.adjoin (R ⧸ p) {x}).restrictScalars R :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton _ x))
    exact hle (hR ▸ Algebra.mem_top)
  exact isN2_of_adjoin_eq_top hRp hinj x hx

end DartLean
