module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Excellence.DedekindExcellent
public import DartLean.Slop.CommutativeAlgebra.JacobianRegularity
public import DartLean.Slop.RingProperties.P_136.Def

@[expose] public section

universe u

open IsLocalRing

open scoped TensorProduct

namespace DartLean

attribute [local instance 2000] Ring.toIntAlgebra

/-! # Matsumura's Jacobian criterion for excellence (weak Jacobian condition)

Matsumura, *Commutative Algebra* (2nd ed., 1980), §40: a regular ring `R` containing `ℚ`
satisfies the **weak Jacobian condition** `(WJ)` if for every prime `P` of `R` the rank of the
Jacobian matrix `(D f mod P)` (`D ∈ Der R`, `f ∈ P`) is `ht P`.  Theorem 101 there: *a regular
ring containing `ℚ` in which `(WJ)` holds is excellent*.

We use `(WJ)` in the following concrete form (`HasWeakJacobianCondition`): for every prime `P`
there are `f₁, …, f_r ∈ P` and derivations `D₁, …, D_r` of `R` with `det (D_j f_i) ∉ P` and
`ht P ≤ r`.  (By Matsumura Th. 94 one then automatically has `r = ht P`.)

The proof of Theorem 101 given here needs no dimension theory of flat maps: the Jacobian data
at `P` give, in the regular local ring `R_P`, `P R_P = (f) R_P` (the `f`'s are part of a regular
system of parameters, and there are at least `dim R_P` of them), hence an element `g ∉ P` with
`g P ⊆ (f)`.  In any regular local `R`-algebra `T` in which `g` and the Jacobian determinant
become units and to which the derivations extend, `T ⧸ P T = T ⧸ (f) T` is regular by the
Jacobian criterion (`isRegularLocalRing_quotient_of_derivations`).  Applied to
`T = (R_𝔭^∧)_Q` this gives the regularity of the formal fibres of every `R_𝔭` (derivations extend
to localizations and completions, Stacks 07PE); applied to `T = R_{P'}` it gives the openness of
the regular locus of every `R ⧸ P`, which in characteristic zero is Nagata's criterion for J-2
(Stacks 07PC with 07PB).

Main results:
* `HasWeakJacobianCondition`;
* `exists_mul_mem_span_of_jacobian` — the element `g`;
* `isRegularLocalRing_quotient_map_of_jacobian` — the key local statement;
* `isGrothendieckRing_of_hasWeakJacobianCondition`, `isJ2_of_hasWeakJacobianCondition`;
* `P_136_of_hasWeakJacobianCondition` — Matsumura Th. 101.
-/

/-- **Matsumura's weak Jacobian condition `(WJ)`** (Matsumura, *Commutative Algebra*, (40.F)), in
the form: every prime `P` carries `r ≥ ht P` elements `f i ∈ P` and `r` derivations `D j` whose
Jacobian determinant `det (D j (f i))` lies outside `P`. -/
def HasWeakJacobianCondition (R : Type u) [CommRing R] : Prop :=
  ∀ (P : Ideal R), P.IsPrime → ∃ (r : ℕ) (f : Fin r → R) (D : Fin r → Derivation ℤ R R),
    (∀ i, f i ∈ P) ∧ (Matrix.of fun i j ↦ D j (f i)).det ∉ P ∧ P.height ≤ r

section Local

variable {R : Type u} [CommRing R]

/-- The Jacobian determinant commutes with a ring map intertwining the derivations. -/
theorem jacobian_det_map {T : Type*} [CommRing T] (φ : R →+* T) {r : ℕ} (f : Fin r → R)
    (D : Fin r → Derivation ℤ R R) (E : Fin r → Derivation ℤ T T)
    (hE : ∀ j x, E j (φ x) = φ (D j x)) :
    (Matrix.of fun i j ↦ E j (φ (f i))).det = φ (Matrix.of fun i j ↦ D j (f i)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hE]

/-- **The key local statement.**  Let `f₁, …, f_r ∈ P` and derivations `D j` of `R`, and let
`g ∈ R` with `g P ⊆ (f)`.  If `T` is a regular local ring with a ring map `φ : R → T` to whose
derivations `E j` the `D j` extend, in which `g` and `det (D j f i)` become units and `P T ≠ T`,
then `T ⧸ P T` is a regular local ring. -/
theorem isRegularLocalRing_quotient_map_of_jacobian {T : Type u} [CommRing T]
    [IsRegularLocalRing T] (φ : R →+* T) (P : Ideal R) {r : ℕ} (f : Fin r → R)
    (D : Fin r → Derivation ℤ R R) (E : Fin r → Derivation ℤ T T)
    (hE : ∀ j x, E j (φ x) = φ (D j x)) (hf : ∀ i, f i ∈ P) (g : R)
    (hg : ∀ x ∈ P, g * x ∈ Ideal.span (Set.range f)) (hgu : IsUnit (φ g))
    (hdu : IsUnit (φ (Matrix.of fun i j ↦ D j (f i)).det)) (hPT : P.map φ ≠ ⊤) :
    IsRegularLocalRing (T ⧸ P.map φ) := by
  classical
  have hle : P.map φ ≤ maximalIdeal T := IsLocalRing.le_maximalIdeal hPT
  set y : Fin r → T := fun i ↦ φ (f i) with hy
  have hym : ∀ i, y i ∈ maximalIdeal T := fun i ↦ hle (Ideal.mem_map_of_mem _ (hf i))
  have hdet : IsUnit (Matrix.of fun i j ↦ residue T (E j (y i))).det := by
    have h1 : (Matrix.of fun i j ↦ residue T (E j (y i))).det =
        residue T (Matrix.of fun i j ↦ E j (y i)).det := by
      rw [RingHom.map_det]
      rfl
    rw [h1, hy, jacobian_det_map φ f D E hE]
    exact hdu.map _
  have hreg := isRegularLocalRing_quotient_of_derivations y hym E hdet
  have hspan : Ideal.span (Set.range y) = P.map φ := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (hf i)
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      have h1 : φ (g * x) ∈ Ideal.span (Set.range y) := by
        have := Ideal.mem_map_of_mem φ (hg x hx)
        rwa [Ideal.map_span, ← Set.range_comp] at this
      obtain ⟨u, hu⟩ := hgu
      have h2 : φ x = (↑u⁻¹ : T) * φ (g * x) := by
        rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [h2]
      exact Ideal.mul_mem_left _ _ h1
  rw [← hspan]
  exact hreg

/-- **The Jacobian data at `P` give `g ∉ P` with `g P ⊆ (f)`.**  In the regular local ring
`R_P` the images of the `f i` are linearly independent in the cotangent space (Jacobian
criterion), and there are at least `dim R_P = ht P` of them, so they generate `P R_P`. -/
theorem exists_mul_mem_span_of_jacobian [IsRegularRing R] (P : Ideal R) [hP : P.IsPrime]
    {r : ℕ} (f : Fin r → R) (D : Fin r → Derivation ℤ R R) (hf : ∀ i, f i ∈ P)
    (hdet : (Matrix.of fun i j ↦ D j (f i)).det ∉ P) (hr : P.height ≤ r) :
    ∃ g ∉ P, ∀ x ∈ P, g * x ∈ Ideal.span (Set.range f) := by
  classical
  set Rp := Localization.AtPrime P
  have : IsRegularLocalRing Rp := IsRegularRing.isRegularLocalRing_localization P
  set φ := algebraMap R Rp
  set E : Fin r → Derivation ℤ Rp Rp := fun j ↦ derivLocalization (D j) P.primeCompl Rp
  have hE : ∀ j x, E j (φ x) = φ (D j x) := fun j x ↦ derivLocalization_algebraMap _ _ _ x
  set y : Fin r → Rp := fun i ↦ φ (f i) with hy
  have hmax : maximalIdeal Rp = P.map φ := (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hym : ∀ i, y i ∈ maximalIdeal Rp := fun i ↦ hmax ▸ Ideal.mem_map_of_mem _ (hf i)
  have hdet' : (Matrix.of fun i j ↦ residue Rp (E j (y i))).det ≠ 0 := by
    have h1 : (Matrix.of fun i j ↦ residue Rp (E j (y i))).det =
        residue Rp (Matrix.of fun i j ↦ E j (y i)).det := by
      rw [RingHom.map_det]
      rfl
    rw [h1, hy, jacobian_det_map φ f D E hE, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff Rp P _).2 hdet
  have hli := linearIndependent_toCotangent_of_derivations y hym E hdet'
  have hinj : Function.Injective y := fun i j hij ↦
    hli.injective (congrArg _ (Subtype.ext hij))
  set S : Finset Rp := Finset.image y Finset.univ with hS
  have hSset : (S : Set Rp) = Set.range y := by simp [hS]
  have sub : (S : Set Rp) ⊆ maximalIdeal Rp := by
    rw [hSset]; rintro _ ⟨i, rfl⟩; exact hym i
  have hli' : LinearIndependent (ResidueField Rp)
      ((⇑(maximalIdeal Rp).toCotangent) ∘ Set.inclusion sub) := by
    let e : Fin r ≃ (S : Set Rp) :=
      (Equiv.ofInjective y hinj).trans (Set.equivOfEq hSset.symm)
    refine (linearIndependent_equiv e).mp ?_
    have heq : (⇑(maximalIdeal Rp).toCotangent ∘ Set.inclusion sub) ∘ ⇑e =
        fun i ↦ (maximalIdeal Rp).toCotangent ⟨y i, hym i⟩ := by
      funext i
      exact congrArg (maximalIdeal Rp).toCotangent (Subtype.ext rfl)
    rw [heq]
    exact hli
  obtain ⟨T, hST, hTcard, hTspan⟩ := ((quotient_isRegularLocalRing_tfae Rp S sub).out 2 1).mp hli'
  have hScard : S.card = r := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdim : ringKrullDim Rp = P.height := IsLocalization.AtPrime.ringKrullDim_eq_height P Rp
  have hTS : T.card ≤ S.card := by
    rw [hdim] at hTcard
    rw [hScard]
    have h3 : (T.card : ℕ∞) = P.height := by exact_mod_cast hTcard
    have h4 : (T.card : ℕ∞) ≤ r := h3 ▸ hr
    exact_mod_cast h4
  have hST' : S = T := Finset.eq_of_subset_of_card_le hST hTS
  have hspan : Ideal.span (Set.range y) = P.map φ := by
    rw [← hSset, hST', hTspan, hmax]
  -- pass from `P R_P = (f) R_P` to a single `g`
  obtain ⟨s, hs⟩ := (inferInstance : IsNoetherianRing R).noetherian P
  have hloc : ∀ x ∈ s, ∃ t ∉ P, t * x ∈ Ideal.span (Set.range f) := by
    intro x hx
    have hxP : x ∈ P := hs ▸ Ideal.subset_span hx
    have hmem : φ x ∈ (Ideal.span (Set.range f)).map φ := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact hspan ▸ Ideal.mem_map_of_mem _ hxP
    obtain ⟨t, ht, htx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl Rp _ x).mp hmem
    exact ⟨t, ht, htx⟩
  choose! t ht htx using hloc
  refine ⟨∏ x ∈ s, t x, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    push Not
    exact fun x hx ↦ ht x hx
  · intro x hx
    rw [← hs] at hx
    refine Submodule.span_induction (p := fun x _ ↦ (∏ x ∈ s, t x) * x ∈
      Ideal.span (Set.range f)) (fun z hz ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ ?_)
      (fun a b _ hb ↦ ?_) hx
    · rw [← Finset.mul_prod_erase s t hz, mul_comm (t z), mul_assoc]
      exact Ideal.mul_mem_left _ _ (htx z hz)
    · rw [mul_add]; exact Ideal.add_mem _ ha hb
    · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hb

end Local

section GRing

variable {R : Type u} [CommRing R] [IsRegularRing R]

/-- **The formal fibres of `R_𝔭` are regular** under `(WJ)`: for a prime `q` of `R_𝔭`, the fibre
ring `κ(q) ⊗ R_𝔭^∧` is regular.  Its local rings are `(R_𝔭^∧)_Q ⧸ q (R_𝔭^∧)_Q`
(`Ideal.Fiber.algEquivAux₂`), and these are regular by
`isRegularLocalRing_quotient_map_of_jacobian`, the derivations being extended along
`R → R_𝔭 → R_𝔭^∧ → (R_𝔭^∧)_Q` by Stacks 07PE. -/
theorem isRegularRing_fiber_localCompletion_of_hasWeakJacobianCondition
    (h : HasWeakJacobianCondition R) (𝔭 : Ideal R) [𝔭.IsPrime]
    (q : Ideal (Localization.AtPrime 𝔭)) [hq : q.IsPrime] :
    IsRegularRing (q.Fiber (localCompletion (Localization.AtPrime 𝔭))) := by
  classical
  set A := Localization.AtPrime 𝔭
  set C := localCompletion A
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization 𝔭
  have : IsRegularLocalRing C := isRegularLocalRing_localCompletion A
  have : IsRegularRing C := isRegularRing_of_isRegularLocalRing C
  set P : Ideal R := q.comap (algebraMap R A) with hPdef
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨r, f, D, hf, hdet, hr⟩ := h P hP
  obtain ⟨g, hgP, hg⟩ := exists_mul_mem_span_of_jacobian P f D hf hdet hr
  have hqP : q = P.map (algebraMap R A) :=
    (IsLocalization.map_under 𝔭.primeCompl A q).symm
  have hnoeth : IsNoetherianRing (q.Fiber C) := by
    let : Algebra C (q.Fiber C) := Algebra.TensorProduct.rightAlgebra
    have : IsNoetherianRing
        (Localization (Algebra.algebraMapSubmonoid C q.primeCompl)) :=
      IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid C q.primeCompl) _
        inferInstance
    exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient q).toRingEquiv.symm
  rw [isRegularRing_iff]
  intro 𝔮 h𝔮
  set r' : Ideal C := 𝔮.comap (Algebra.TensorProduct.includeRight :
    C →ₐ[A] q.ResidueField ⊗[A] C) with hr'
  have hr'p : r'.IsPrime := Ideal.comap_isPrime _ _
  set Cr := Localization.AtPrime r'
  have : IsRegularLocalRing Cr := IsRegularRing.isRegularLocalRing_localization r'
  have hunder : r'.comap (algebraMap A C) = q := by
    have h1 : (Algebra.TensorProduct.includeRight :
        C →ₐ[A] q.ResidueField ⊗[A] C).toRingHom.comp (algebraMap A C) =
        algebraMap A (q.ResidueField ⊗[A] C) :=
      (Algebra.TensorProduct.includeRight : C →ₐ[A] q.ResidueField ⊗[A] C).comp_algebraMap
    change (𝔮.comap (Algebra.TensorProduct.includeRight :
        C →ₐ[A] q.ResidueField ⊗[A] C).toRingHom).comap (algebraMap A C) = q
    rw [Ideal.comap_comap, h1]
    exact (Ideal.LiesOver.over (P := 𝔮) (p := q)).symm
  set φ : R →+* Cr := (algebraMap C Cr).comp ((algebraMap A C).comp (algebraMap R A)) with hφ
  set E : Fin r → Derivation ℤ Cr Cr := fun j ↦ derivLocalization
    (derivAdicCompletion (derivLocalization (D j) 𝔭.primeCompl A) (maximalIdeal A))
    r'.primeCompl Cr
  have hE : ∀ j x, E j (φ x) = φ (D j x) := by
    intro j x
    have h1 : ∀ y : C, E j (algebraMap C Cr y) = algebraMap C Cr
        (derivAdicCompletion (derivLocalization (D j) 𝔭.primeCompl A) (maximalIdeal A) y) :=
      fun y ↦ derivLocalization_algebraMap _ _ _ y
    simp only [hφ, RingHom.comp_apply]
    rw [h1, derivAdicCompletion_algebraMap, derivLocalization_algebraMap]
  have hunit : ∀ s ∉ P, IsUnit (φ s) := by
    intro s hs
    refine (IsLocalization.AtPrime.isUnit_to_map_iff Cr r' _).2 ?_
    change algebraMap A C (algebraMap R A s) ∉ r'
    rw [← Ideal.mem_comap, hunder]
    exact hs
  have hPT : P.map φ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal Cr).ne_top ?_
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    change algebraMap C Cr (algebraMap A C (algebraMap R A x)) ∈ maximalIdeal Cr
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Cr r', ← Ideal.mem_comap, hunder]
    exact hx
  have key := isRegularLocalRing_quotient_map_of_jacobian φ P f D E hE hf g hg (hunit g hgP)
    (hunit _ hdet) hPT
  have hideal : (q.map (algebraMap A C)).map (algebraMap C Cr) = P.map φ := by
    rw [hqP, Ideal.map_map, Ideal.map_map, hφ, RingHom.comp_assoc]
  have e := Ideal.Fiber.algEquivAux₂ q 𝔮
  refine IsRegularLocalRing.of_ringEquiv (R := Cr ⧸ P.map φ) ?_
  refine (Ideal.quotEquivOfEq hideal.symm).trans ?_
  exact e.symm.toRingEquiv

/-- **Geometrically regular formal fibres** of every `R_𝔭` under `(WJ)`, `R ⊇ ℚ`: the fibre
`κ(q) ⊗ R_𝔭^∧` is regular (`isRegularRing_fiber_localCompletion_of_hasWeakJacobianCondition`),
and base change along the finite (separable, characteristic zero) extension `L / κ(q)` preserves
regularity (`isRegularRing_tensor_of_finite_separable`). -/
theorem hasGeometricallyRegularFormalFibers_of_hasWeakJacobianCondition [Algebra ℚ R]
    (h : HasWeakJacobianCondition R) (𝔭 : Ideal R) [𝔭.IsPrime] :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime 𝔭) := by
  intro q hq L _ _ hfin
  set A := Localization.AtPrime 𝔭
  set C := localCompletion A
  let : Algebra A L := ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
  have : IsScalarTower A q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have hT : IsRegularRing (q.ResidueField ⊗[A] C) :=
    isRegularRing_fiber_localCompletion_of_hasWeakJacobianCondition h 𝔭 q
  have : CharZero q.ResidueField := charZero_of_ratHom
    ((algebraMap A q.ResidueField).comp ((algebraMap R A).comp (algebraMap ℚ R)))
  have : Module.Finite q.ResidueField L := hfin
  have hL := isRegularRing_tensor_of_finite_separable (K := q.ResidueField) (L := L)
    (q.ResidueField ⊗[A] C)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A q.ResidueField q.ResidueField L C).toRingEquiv

/-- **Matsumura, *Commutative Algebra*, Theorem 101, G-ring half**: a regular ring containing `ℚ`
in which `(WJ)` holds is a G-ring. -/
theorem isGrothendieckRing_of_hasWeakJacobianCondition [Algebra ℚ R]
    (h : HasWeakJacobianCondition R) : IsGrothendieckRing R :=
  ⟨inferInstance, fun 𝔭 _ ↦ hasGeometricallyRegularFormalFibers_of_hasWeakJacobianCondition h 𝔭⟩

end GRing

section J2

variable {R : Type u} [CommRing R] [IsRegularRing R]

/-- Under `(WJ)` every `R ⧸ P` is J-0: with `g`, `δ = det (D j f i)` as above, the regular locus
of `R ⧸ P` contains the basic open set `D(g δ)`, which contains the generic point. -/
theorem isJ0_quotient_of_hasWeakJacobianCondition (h : HasWeakJacobianCondition R)
    (P : Ideal R) [hP : P.IsPrime] : IsJ0 (R ⧸ P) := by
  classical
  obtain ⟨r, f, D, hf, hdet, hr⟩ := h P hP
  obtain ⟨g, hgP, hg⟩ := exists_mul_mem_span_of_jacobian P f D hf hdet hr
  set δ := (Matrix.of fun i j ↦ D j (f i)).det
  set z : R ⧸ P := Ideal.Quotient.mk P (g * δ)
  refine ⟨PrimeSpectrum.basicOpen z, (PrimeSpectrum.basicOpen z).isOpen, ?_, ?_⟩
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    change z ∉ (⊥ : Ideal (R ⧸ P))
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hP.mul_notMem hgP hdet
  · intro 𝔮 h𝔮
    change IsRegularLocalRing (Localization.AtPrime 𝔮.asIdeal)
    refine isRegularLocalRing_localization_of_quotient P 𝔮.asIdeal ?_
    set P' := 𝔮.asIdeal.comap (Ideal.Quotient.mk P)
    have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
    have hz : g * δ ∉ P' := h𝔮
    set T := Localization.AtPrime P'
    have : IsRegularLocalRing T := IsRegularRing.isRegularLocalRing_localization P'
    have hunit : ∀ s ∉ P', IsUnit (algebraMap R T s) := fun s hs ↦
      (IsLocalization.AtPrime.isUnit_to_map_iff T P' s).2 hs
    have hPP' : P ≤ P' := by
      intro x hx
      change Ideal.Quotient.mk P x ∈ 𝔮.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact 𝔮.asIdeal.zero_mem
    have hPT : P.map (algebraMap R T) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top ?_
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, IsLocalization.AtPrime.to_map_mem_maximal_iff T P']
      exact hPP' hx
    exact isRegularLocalRing_quotient_map_of_jacobian (algebraMap R T) P f D
      (fun j ↦ derivLocalization (D j) P'.primeCompl T)
      (fun j x ↦ derivLocalization_algebraMap _ _ _ x) hf g hg
      (hunit g fun hm ↦ hz (P'.mul_mem_right _ hm))
      (hunit δ fun hm ↦ hz (P'.mul_mem_left _ hm)) hPT

/-- **Matsumura, *Commutative Algebra*, Theorem 101, J-2 half**: a regular ring containing `ℚ`
in which `(WJ)` holds is J-2.  Nagata's criterion (Stacks 07PC, `isJ2_of_forall_finiteType_domain_isJ0`):
for a finite-type domain `S` over `R` with kernel `P`, `R ⧸ P` is J-0
(`isJ0_quotient_of_hasWeakJacobianCondition`) and `Frac S / Frac (R ⧸ P)` is formally smooth
(characteristic zero), so `S` is J-0 by Stacks 07PB. -/
theorem isJ2_of_hasWeakJacobianCondition [Algebra ℚ R] (h : HasWeakJacobianCondition R) :
    IsJ2 R := by
  refine isJ2_of_forall_finiteType_domain_isJ0 fun S _ _ hft hdom ↦ ?_
  classical
  set p : Ideal R := RingHom.ker (algebraMap R S) with hp
  have hpp : p.IsPrime := RingHom.ker_isPrime _
  set A0 := R ⧸ p
  let : Algebra A0 S := (RingHom.kerLift (algebraMap R S)).toAlgebra
  have : IsScalarTower R A0 S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hinj : Function.Injective (algebraMap A0 S) := RingHom.kerLift_injective _
  have : Algebra.FiniteType A0 S := Algebra.FiniteType.of_restrictScalars_finiteType R A0 S
  have : IsDomain A0 := Ideal.Quotient.isDomain p
  set K := FractionRing A0 with hK
  set F := FractionRing S with hF
  have : FaithfulSMul A0 F := (faithfulSMul_iff_algebraMap_injective A0 F).mpr
    ((IsFractionRing.injective S F).comp hinj)
  let : Algebra K F := FractionRing.liftAlgebra A0 F
  have : IsScalarTower A0 K F := FractionRing.isScalarTower_liftAlgebra A0 F
  have : Algebra.EssFiniteType A0 F := Algebra.EssFiniteType.comp A0 S F
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp (R := A0) (S := K) (T := F)
  have : CharZero K := charZero_of_ratHom
    ((algebraMap A0 K).comp ((algebraMap R A0).comp (algebraMap ℚ R)))
  have : PerfectField K := PerfectField.ofCharZero
  have : Algebra.FormallySmooth K F := Algebra.FormallySmooth.of_perfectField
  exact isJ0_of_isJ0_of_formallySmooth hinj K F (isJ0_quotient_of_hasWeakJacobianCondition h p)

end J2

/-- **Matsumura, *Commutative Algebra* (2nd ed.), Theorem 101**: *a regular ring containing `ℚ`
in which the weak Jacobian condition `(WJ)` holds is excellent.*  Universal catenarity is free for
regular rings (`isUniversallyCatenaryRing_of_isRegularRing`). -/
theorem P_136_of_hasWeakJacobianCondition (R : Type u) [CommRing R] [IsRegularRing R]
    [Algebra ℚ R] (h : HasWeakJacobianCondition R) : P_136 R := by
  dsimp [P_136]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_of_hasWeakJacobianCondition h,
    isJ2_of_hasWeakJacobianCondition h⟩, isUniversallyCatenaryRing_of_isRegularRing R⟩

end DartLean
