module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Smooth.Field

@[expose] public section

universe u

namespace DartLean

open IntermediateField

noncomputable section

/-! # Stacks [04KM]: rectifying a finitely generated field extension by a purely inseparable
base change

Stacks [04KM](https://stacks.math.columbia.edu/tag/04KM) (Algebra, Lemma 10.42.4): for a finitely
generated field extension `L/K` there is a diagram `K ⊆ K'`, `L ⊆ L'`, `K' ⊆ L'` with `K'/K` and
`L'/L` finite purely inseparable and `L'/K'` separably generated.

Everything is built inside `Ω := AlgebraicClosure L`:

* `compositum K' : IntermediateField L Ω` is `L ⬝ K'` for `K' : IntermediateField K Ω`, together
  with its `Algebra ↥K' ↥(compositum K')` structure and the scalar towers;
* `compositum_restrictScalars` identifies it with `K' ⊔ imageL K L` in the lattice of
  intermediate fields of `Ω/K`;
* `essFiniteType_compositum` / `essFiniteType_compositumOver`: `L ⬝ K'` is always a finitely
  generated field extension of `K'`;
* `formallySmooth_compositum_perfectClosure`: taking `K'` to be the whole relative perfect
  closure `P := perfectClosure K Ω` (a *perfect* field) already makes `L ⬝ K'` separably
  generated — this is the "limit" version of [04KM];
* `exists_finiteDimensional_sup_mem` / `exists_finiteDimensional_forall_sup_mem` descend a finite
  amount of data from `P ⬝ N` to `K' ⬝ N` for a *finite* subextension `K' ≤ P`, and
  `isSeparable_of_coeff_mem` descends separability of an element once the coefficients of its
  minimal polynomial have been descended.  Together these give
  `exists_finiteDimensional_le_separatingBasis_of_perfectField` and its corollary
  `exists_finiteDimensional_le_formallySmooth_of_perfectField`, the geometric heart of [04KM];
* `exists_purelyInseparable_formallySmooth` is the packaged statement of [04KM].
-/

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The compositum `L ⬝ K'` computed inside `AlgebraicClosure L`, for `K'` an intermediate field
of `AlgebraicClosure L / K`. -/
def compositum (K' : IntermediateField K (AlgebraicClosure L)) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (K' : Set (AlgebraicClosure L))

theorem subset_compositum (K' : IntermediateField K (AlgebraicClosure L)) :
    (K' : Set (AlgebraicClosure L)) ⊆ (compositum K' : Set (AlgebraicClosure L)) :=
  IntermediateField.subset_adjoin L _

@[simp]
theorem coe_algebraMap_compositum (K' : IntermediateField K (AlgebraicClosure L)) (x : K) :
    ((algebraMap K ↥(compositum K') x : ↥(compositum K')) : AlgebraicClosure L) =
      algebraMap K (AlgebraicClosure L) x := by
  rw [IsScalarTower.algebraMap_apply K L ↥(compositum K'),
    IntermediateField.coe_algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The inclusion `K' → L ⬝ K'`. -/
def compositumIncl (K' : IntermediateField K (AlgebraicClosure L)) :
    ↥K' →ₐ[K] ↥(compositum K') where
  toFun x := ⟨(x : AlgebraicClosure L), subset_compositum K' x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' x := Subtype.ext (by simp)

@[simp]
theorem coe_compositumIncl (K' : IntermediateField K (AlgebraicClosure L)) (x : ↥K') :
    ((compositumIncl K' x : ↥(compositum K')) : AlgebraicClosure L) = (x : AlgebraicClosure L) :=
  rfl

instance instAlgebraCompositum (K' : IntermediateField K (AlgebraicClosure L)) :
    Algebra ↥K' ↥(compositum K') :=
  (compositumIncl K').toRingHom.toAlgebra

theorem algebraMap_compositum_apply (K' : IntermediateField K (AlgebraicClosure L)) (x : ↥K') :
    ((algebraMap ↥K' ↥(compositum K') x : ↥(compositum K')) : AlgebraicClosure L) =
      (x : AlgebraicClosure L) := rfl

instance instIsScalarTowerCompositum (K' : IntermediateField K (AlgebraicClosure L)) :
    IsScalarTower K ↥K' ↥(compositum K') :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    simp [RingHom.algebraMap_toAlgebra, compositumIncl])

instance instIsScalarTowerCompositumTop (K' : IntermediateField K (AlgebraicClosure L)) :
    IsScalarTower ↥K' ↥(compositum K') (AlgebraicClosure L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (K L) in
/-- The image of `L` inside `AlgebraicClosure L`, viewed as an intermediate field of
`AlgebraicClosure L / K`. -/
def imageL : IntermediateField K (AlgebraicClosure L) :=
  (IsScalarTower.toAlgHom K L (AlgebraicClosure L)).fieldRange

variable (K L) in
/-- `L` is isomorphic to its image in `AlgebraicClosure L`. -/
def imageLEquiv : L ≃ₐ[K] ↥(imageL K L) :=
  AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L (AlgebraicClosure L))

/-- The compositum `L ⬝ K'`, described in the lattice of intermediate fields of
`AlgebraicClosure L / K`, is the join of `K'` with the image of `L`. -/
theorem compositum_restrictScalars (K' : IntermediateField K (AlgebraicClosure L)) :
    (compositum K').restrictScalars K = K' ⊔ imageL K L := by
  have hi : algebraMap L (AlgebraicClosure L) =
      (algebraMap ↥(imageL K L) (AlgebraicClosure L)) ∘ (imageLEquiv K L) := by
    ext x; rfl
  rw [compositum, IntermediateField.restrictScalars_adjoin_of_algEquiv (imageLEquiv K L) hi,
    IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_self, sup_comm]

theorem imageL_le_compositum (K' : IntermediateField K (AlgebraicClosure L)) :
    imageL K L ≤ (compositum K').restrictScalars K := by
  rw [compositum_restrictScalars]; exact le_sup_right

variable (K L) in
theorem exists_finset_adjoin_eq_imageL [Algebra.EssFiniteType K L] :
    ∃ T : Finset (AlgebraicClosure L),
      IntermediateField.adjoin K (T : Set (AlgebraicClosure L)) = imageL K L := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top K L
  refine ⟨s.image (algebraMap L (AlgebraicClosure L)), ?_⟩
  have h := IntermediateField.adjoin_map K (s : Set L)
    (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  rw [hs] at h
  rw [imageL, AlgHom.fieldRange_eq_map, h, Finset.coe_image]
  rfl

/-- The compositum `L ⬝ K'` is a finitely generated field extension of `K'`. -/
instance essFiniteType_compositum [Algebra.EssFiniteType K L]
    (K' : IntermediateField K (AlgebraicClosure L)) :
    Algebra.EssFiniteType ↥K' ↥(compositum K') := by
  obtain ⟨T, hT⟩ := exists_finset_adjoin_eq_imageL K L
  have hTsub : (T : Set (AlgebraicClosure L)) ⊆ (compositum K' : Set (AlgebraicClosure L)) :=
    fun x hx => imageL_le_compositum K' (hT ▸ IntermediateField.subset_adjoin K _ hx)
  set g : ↥(compositum K') →ₐ[↥K'] AlgebraicClosure L :=
    IsScalarTower.toAlgHom ↥K' ↥(compositum K') (AlgebraicClosure L) with hg
  have hgrange : Set.range g = (compositum K' : Set (AlgebraicClosure L)) := Subtype.range_coe
  have htfin : (g ⁻¹' (T : Set (AlgebraicClosure L))).Finite :=
    Set.Finite.preimage (g.injective.injOn) T.finite_toSet
  rw [← IntermediateField.fg_top_iff]
  refine IntermediateField.fg_def.2 ⟨_, htfin, ?_⟩
  apply IntermediateField.map_injective g
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map,
    Set.image_preimage_eq_of_subset (by rw [hgrange]; exact hTsub)]
  apply IntermediateField.restrictScalars_injective K
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, hT, ← compositum_restrictScalars K']
  apply SetLike.coe_injective
  simpa [AlgHom.coe_fieldRange] using hgrange.symm

/-! ### The compositum as an intermediate field over the *base* `Q`

For the descent it is much more convenient to have `L ⬝ Q` presented as an intermediate field of
`AlgebraicClosure L` over `Q` (rather than over `L`); this avoids nested `IntermediateField`s. -/

theorem coe_imageL :
    (imageL K L : Set (AlgebraicClosure L)) = Set.range (algebraMap L (AlgebraicClosure L)) :=
  AlgHom.coe_fieldRange _

variable (L) in
/-- `L ⬝ Q` as an intermediate field of `AlgebraicClosure L` over `Q`. -/
def compositumOver (Q : IntermediateField K (AlgebraicClosure L)) :
    IntermediateField ↥Q (AlgebraicClosure L) :=
  IntermediateField.adjoin ↥Q (Set.range (algebraMap L (AlgebraicClosure L)))

theorem compositumOver_restrictScalars (Q : IntermediateField K (AlgebraicClosure L)) :
    (compositumOver L Q).restrictScalars K = Q ⊔ imageL K L := by
  rw [compositumOver, IntermediateField.restrictScalars_adjoin_eq_sup, ← coe_imageL (K := K),
    IntermediateField.adjoin_self]

theorem coe_compositumOver (Q : IntermediateField K (AlgebraicClosure L)) :
    (compositumOver L Q : Set (AlgebraicClosure L)) =
      (compositum Q : Set (AlgebraicClosure L)) := by
  have h : (compositumOver L Q).restrictScalars K = (compositum Q).restrictScalars K := by
    rw [compositumOver_restrictScalars, compositum_restrictScalars]
  simpa using congrArg (fun E : IntermediateField K (AlgebraicClosure L) =>
    (E : Set (AlgebraicClosure L))) h

instance essFiniteType_compositumOver [Algebra.EssFiniteType K L]
    (Q : IntermediateField K (AlgebraicClosure L)) :
    Algebra.EssFiniteType ↥Q ↥(compositumOver L Q) := by
  obtain ⟨T, hT⟩ := exists_finset_adjoin_eq_imageL K L
  rw [IntermediateField.essFiniteType_iff]
  have h : compositumOver L Q = IntermediateField.adjoin ↥Q (T : Set (AlgebraicClosure L)) := by
    rw [compositumOver, ← coe_imageL (K := K), ← hT, IntermediateField.adjoin_adjoin_right]
  rw [h]
  exact IntermediateField.fg_adjoin_finset T

/-! ### Finiteness of the compositum -/

/-- An intermediate field which is finite over the base is finitely generated. -/
theorem fg_of_finiteDimensional {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : IntermediateField F E) [FiniteDimensional F ↥S] : S.FG := by
  have : IsNoetherian F ↥S := IsNoetherian.iff_fg.2 inferInstance
  refine S.fg_of_fg_toSubalgebra ?_
  have h : S.toSubalgebra = Subalgebra.map S.val (⊤ : Subalgebra F ↥S) := by
    ext x
    simp only [IntermediateField.mem_toSubalgebra, Subalgebra.mem_map, Algebra.mem_top, true_and]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  rw [h]
  exact ((⊤ : Subalgebra F ↥S).fg_of_noetherian).map _

theorem isIntegral_of_mem_of_finiteDimensional
    {K' : IntermediateField K (AlgebraicClosure L)} [FiniteDimensional K ↥K']
    {x : AlgebraicClosure L} (hx : x ∈ K') : IsIntegral K x :=
  (IsIntegral.of_finite K (⟨x, hx⟩ : ↥K')).map K'.val

instance finiteDimensional_compositum (K' : IntermediateField K (AlgebraicClosure L))
    [FiniteDimensional K ↥K'] : FiniteDimensional L ↥(compositum K') := by
  obtain ⟨t, ht⟩ := fg_of_finiteDimensional K'
  have hsub : (K' : Set (AlgebraicClosure L)) ⊆
      (IntermediateField.adjoin L (t : Set (AlgebraicClosure L)) : Set (AlgebraicClosure L)) := by
    rw [← ht]
    have hle : IntermediateField.adjoin K (t : Set (AlgebraicClosure L)) ≤
        (IntermediateField.adjoin L (t : Set (AlgebraicClosure L))).restrictScalars K :=
      IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin L _ hy
    exact fun x hx => hle hx
  have h : compositum K' = IntermediateField.adjoin L (t : Set (AlgebraicClosure L)) :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 hsub)
      (IntermediateField.adjoin_le_iff.2 (fun x hx => subset_compositum K' (ht ▸
        IntermediateField.subset_adjoin K _ hx)))
  rw [h]
  exact IntermediateField.finiteDimensional_adjoin fun x hx =>
    (isIntegral_of_mem_of_finiteDimensional (K' := K') (ht ▸
      IntermediateField.subset_adjoin K _ hx)).tower_top

/-! ### The compositum really is generated by `K'` over `L` -/

theorem algebra_adjoin_range_algebraMap_compositum
    (K' : IntermediateField K (AlgebraicClosure L)) [FiniteDimensional K ↥K'] :
    Algebra.adjoin L (Set.range (algebraMap ↥K' ↥(compositum K'))) = ⊤ := by
  have halg : ∀ x ∈ (K' : Set (AlgebraicClosure L)), IsAlgebraic L x := fun x hx =>
    ((isIntegral_of_mem_of_finiteDimensional (K' := K') hx).tower_top (A := L)).isAlgebraic
  refine Subalgebra.map_injective (f := (compositum K').val) (compositum K').val.injective ?_
  have himg : (compositum K').val '' (Set.range (algebraMap ↥K' ↥(compositum K'))) =
      (K' : Set (AlgebraicClosure L)) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.property
    · intro hx
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [AlgHom.map_adjoin, Algebra.map_top, IntermediateField.range_val, himg,
    ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
  rfl

/-! ### Half of [04KM]: the perfect closure already works

`P := perfectClosure K Ω` is purely inseparable and algebraic over `K` and is itself a perfect
field, so the compositum `L ⬝ P` — which is a finitely generated field extension of `P` by
`essFiniteType_compositum` — is automatically separably generated over `P`.  The remaining
content of Stacks [04KM] is to *descend* this to a finite subextension `K' ⊆ P` of `K`. -/

instance perfectField_perfectClosure :
    PerfectField ↥(perfectClosure K (AlgebraicClosure L)) :=
  perfectClosure.perfectField K (AlgebraicClosure L)

/-- Over the relative perfect closure `P` of `K` in `AlgebraicClosure L`, the compositum `L ⬝ P`
is separably generated (equivalently formally smooth).  This is the "limit" version of Stacks
[04KM]; the lemma itself asks for a *finite* purely inseparable `K'/K`. -/
instance formallySmooth_compositum_perfectClosure [Algebra.EssFiniteType K L] :
    Algebra.FormallySmooth ↥(perfectClosure K (AlgebraicClosure L))
      ↥(compositum (perfectClosure K (AlgebraicClosure L))) :=
  Algebra.FormallySmooth.of_perfectField

/-! ### The descent tool

Every element of a compositum `P ⬝ N` with `P/K` algebraic already lies in `K' ⬝ N` for some
*finite* subextension `K' ≤ P`.  Applying this finitely many times (to the elements of a
separating transcendence basis, to a primitive element, and to the coefficients of its minimal
polynomial) is what turns the perfect-closure statement above into Stacks [04KM]. -/

theorem exists_finiteDimensional_sup_mem {E : Type*} [Field E] [Algebra K E]
    (P N : IntermediateField K E) [Algebra.IsAlgebraic K ↥P] {x : E} (hx : x ∈ P ⊔ N) :
    ∃ K' : IntermediateField K E, K' ≤ P ∧ FiniteDimensional K ↥K' ∧ x ∈ K' ⊔ N := by
  classical
  rw [← IntermediateField.adjoin_self K P, ← IntermediateField.adjoin_self K N,
    ← IntermediateField.adjoin_union] at hx
  obtain ⟨T, hTsub, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  refine ⟨IntermediateField.adjoin K ((T.filter (· ∈ P) : Finset E) : Set E), ?_, ?_, ?_⟩
  · exact IntermediateField.adjoin_le_iff.2 fun y hy => (Finset.mem_filter.1 hy).2
  · refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    have hyP : y ∈ P := (Finset.mem_filter.1 hy).2
    exact (Algebra.IsIntegral.isIntegral (R := K) (⟨y, hyP⟩ : ↥P)).map P.val
  · refine IntermediateField.adjoin_le_iff.2 (fun y hy => ?_) hxT
    rcases hTsub hy with h | h
    · exact le_sup_left (b := N) (IntermediateField.subset_adjoin K _
        (by simpa using Finset.mem_filter.2 ⟨by simpa using hy, h⟩))
    · exact le_sup_right
        (a := IntermediateField.adjoin K ((T.filter (· ∈ P) : Finset E) : Set E)) h

/-- Finite-set version of `exists_finiteDimensional_sup_mem`. -/
theorem exists_finiteDimensional_forall_sup_mem {E : Type*} [Field E] [Algebra K E]
    (P N : IntermediateField K E) [Algebra.IsAlgebraic K ↥P] (t : Finset E)
    (ht : ∀ x ∈ t, x ∈ P ⊔ N) :
    ∃ K' : IntermediateField K E, K' ≤ P ∧ FiniteDimensional K ↥K' ∧ ∀ x ∈ t, x ∈ K' ⊔ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥, bot_le, inferInstance, by simp⟩
  | insert a t ha ih =>
    obtain ⟨K₁, hK₁P, hK₁fin, hK₁⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨K₂, hK₂P, hK₂fin, hK₂⟩ :=
      exists_finiteDimensional_sup_mem P N (ht a (Finset.mem_insert_self a t))
    have : FiniteDimensional K ↥K₁ := hK₁fin
    have : FiniteDimensional K ↥K₂ := hK₂fin
    refine ⟨K₁ ⊔ K₂, sup_le hK₁P hK₂P, IntermediateField.finiteDimensional_sup _ _, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact IsMemLE.le_iff_mem_imp_mem.1 (sup_le_sup_right le_sup_right N) hK₂
    · exact IsMemLE.le_iff_mem_imp_mem.1 (sup_le_sup_right le_sup_left N) (hK₁ x hx)

/-- If `z` is separable over a bigger intermediate field `F2` and its minimal polynomial over
`F2` happens to have all its coefficients in a smaller intermediate field `F1`, then `z` is
already separable over `F1`. -/
theorem isSeparable_of_coeff_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {F1 F2 : IntermediateField F E} (h : F1 ≤ F2) {z : E} (hz : IsSeparable ↥F2 z)
    (hc : ∀ j, ((minpoly ↥F2 z).coeff j : E) ∈ F1) : IsSeparable ↥F1 z := by
  let _ : Algebra ↥F1 ↥F2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ↥F1 ↥F2 E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set p := minpoly ↥F2 z with hpdef
  have hp : p.Separable := hz
  have hlift : p ∈ Polynomial.lifts (algebraMap ↥F1 ↥F2) := by
    refine (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨(p.coeff n : E), hc n⟩, ?_⟩
    exact Subtype.ext rfl
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
  have haeval : Polynomial.aeval z q = 0 := by
    have h1 : Polynomial.aeval z (q.map (algebraMap ↥F1 ↥F2)) = Polynomial.aeval z q :=
      Polynomial.aeval_map_algebraMap ↥F2 z q
    rw [hq] at h1
    rw [← h1, hpdef, minpoly.aeval]
  have hdvd : minpoly ↥F1 z ∣ q := minpoly.dvd _ _ haeval
  have hdvd' : (minpoly ↥F1 z).map (algebraMap ↥F1 ↥F2) ∣ p := hq ▸ Polynomial.map_dvd _ hdvd
  exact (Polynomial.separable_map _).1 (hp.of_dvd hdvd')

/-! ### The main construction -/

variable (K L)

/-- The descent step, stated for an arbitrary perfect algebraic `P`, keeping the separating
transcendence basis: a finite `K' ≤ P` and a finite family `v` algebraically independent over `K'`
with `K'(v) ⊆ L ⬝ K'` and `L ⬝ K'` separable over `K'(v)`. -/
theorem exists_finiteDimensional_le_separatingBasis_of_perfectField
    [Algebra.EssFiniteType K L] (P : IntermediateField K (AlgebraicClosure L))
    [PerfectField ↥P] [Algebra.IsAlgebraic K ↥P] :
    ∃ (K' : IntermediateField K (AlgebraicClosure L)) (ι : Type u) (_ : Finite ι)
      (v : ι → AlgebraicClosure L),
      K' ≤ P ∧ FiniteDimensional K ↥K' ∧ AlgebraicIndependent ↥K' v ∧
      ((IntermediateField.adjoin ↥K' (Set.range v) : IntermediateField ↥K' (AlgebraicClosure L)) :
          Set (AlgebraicClosure L)) ⊆ (compositum K' : Set (AlgebraicClosure L)) ∧
      ∀ z ∈ compositum K', IsSeparable ↥(IntermediateField.adjoin ↥K' (Set.range v)) z := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_adjoin_eq_imageL K L
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField ↥P ↥(compositumOver L P)
  -- Push the separating transcendence basis into `Ω`.
  set v : {x : ↥(compositumOver L P) // x ∈ s} → AlgebraicClosure L :=
    fun x => ((x : ↥(compositumOver L P)) : AlgebraicClosure L) with hvdef
  set S : Set (AlgebraicClosure L) := Set.range v with hSdef
  set N : IntermediateField K (AlgebraicClosure L) := IntermediateField.adjoin K S with hNdef
  set PS : IntermediateField ↥P (AlgebraicClosure L) := IntermediateField.adjoin ↥P S with hPSdef
  have hSimage : S = Subtype.val '' (s : Set ↥(compositumOver L P)) := by
    rw [hSdef, hvdef]; ext y; simp
  have hPSlift : (IntermediateField.adjoin ↥P (s : Set ↥(compositumOver L P))).map
      (compositumOver L P).val = PS := by
    rw [hPSdef, hSimage]
    exact IntermediateField.lift_adjoin (F := ↥P) (compositumOver L P)
      (s : Set ↥(compositumOver L P))
  have hPSK : PS.restrictScalars K = P ⊔ N := by
    rw [hPSdef, hNdef, IntermediateField.restrictScalars_adjoin_eq_sup]
  have hMPK : (compositumOver L P).restrictScalars K = P ⊔ imageL K L :=
    compositumOver_restrictScalars P
  -- Separability over `P(s)`, transported into `Ω`.
  have hPSle : PS ≤ compositumOver L P := by
    rw [hPSdef]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    exact (x : ↥(compositumOver L P)).property
  let _ : Algebra ↥PS ↥(compositumOver L P) :=
    (IntermediateField.inclusion hPSle).toRingHom.toAlgebra
  have : IsScalarTower ↥PS ↥(compositumOver L P) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsep' : Algebra.IsSeparable ↥PS ↥(compositumOver L P) := by
    refine Algebra.IsSeparable.of_equiv_equiv
      ((((IntermediateField.adjoin ↥P (s : Set ↥(compositumOver L P))).equivMap
        (compositumOver L P).val).trans (IntermediateField.equivOfEq hPSlift)).toRingEquiv)
      (RingEquiv.refl ↥(compositumOver L P)) ?_
    ext x
    rfl
  have hsepΩ : ∀ z ∈ compositumOver L P, IsSeparable ↥PS z := by
    intro z hz
    have h1 : minpoly ↥PS z = minpoly ↥PS (⟨z, hz⟩ : ↥(compositumOver L P)) :=
      minpoly.algHom_eq
        (IsScalarTower.toAlgHom ↥PS ↥(compositumOver L P) (AlgebraicClosure L))
        Subtype.coe_injective ⟨z, hz⟩
    change (minpoly ↥PS z).Separable
    rw [h1]
    exact Algebra.IsSeparable.isSeparable ↥PS (⟨z, hz⟩ : ↥(compositumOver L P))
  -- Descent of the transcendence basis and of the minimal polynomials.
  have hSfin : S.Finite := hSdef ▸ Set.finite_range v
  obtain ⟨K₁, hK₁P, hK₁fin, hK₁⟩ :=
    exists_finiteDimensional_forall_sup_mem P (imageL K L) hSfin.toFinset (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      have : x ∈ compositumOver L P := by
        rw [hSdef] at hx
        obtain ⟨i, rfl⟩ := hx
        exact (i : ↥(compositumOver L P)).property
      rw [← hMPK]; exact this)
  set cs : Finset (AlgebraicClosure L) :=
    T.biUnion fun y => (Finset.range ((minpoly ↥PS y).natDegree + 1)).image
      fun j => ((minpoly ↥PS y).coeff j : AlgebraicClosure L) with hcsdef
  obtain ⟨K₂, hK₂P, hK₂fin, hK₂⟩ :=
    exists_finiteDimensional_forall_sup_mem P N cs (by
      intro x hx
      rw [hcsdef, Finset.mem_biUnion] at hx
      obtain ⟨y, -, hy⟩ := hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← hPSK]
      exact ((minpoly ↥PS y).coeff j).property)
  have : FiniteDimensional K ↥K₁ := hK₁fin
  have : FiniteDimensional K ↥K₂ := hK₂fin
  set K' : IntermediateField K (AlgebraicClosure L) := K₁ ⊔ K₂ with hK'def
  have hK'fin : FiniteDimensional K ↥K' := IntermediateField.finiteDimensional_sup _ _
  set KS : IntermediateField ↥K' (AlgebraicClosure L) := IntermediateField.adjoin ↥K' S with hKSdef
  have hKSK : KS.restrictScalars K = K' ⊔ N := by
    rw [hKSdef, hNdef, IntermediateField.restrictScalars_adjoin_eq_sup]
  have hSinC : S ⊆ ((K' ⊔ imageL K L : IntermediateField K (AlgebraicClosure L)) :
      Set (AlgebraicClosure L)) := by
    intro x hx
    exact IsMemLE.le_iff_mem_imp_mem.1 (sup_le_sup_right le_sup_left _)
      (hK₁ x (hSfin.mem_toFinset.2 hx))
  have hNle : N ≤ K' ⊔ imageL K L := by
    rw [hNdef]; exact IntermediateField.adjoin_le_iff.2 hSinC
  have hKSleC : KS.restrictScalars K ≤ (compositum K').restrictScalars K := by
    rw [hKSK, compositum_restrictScalars]; exact sup_le le_sup_left hNle
  -- Algebra structures relating `K'`, `K'(s)` and the compositum.
  let _ : Algebra ↥KS ↥(compositum K') :=
    ((algebraMap ↥KS (AlgebraicClosure L)).codRestrict (compositum K')
      (fun x => hKSleC x.property)).toAlgebra
  have : IsScalarTower ↥K' ↥KS ↥(compositum K') :=
    IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : IsScalarTower ↥KS ↥(compositum K') (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Algebraic independence of `s` over `K'`.
  have hK'leP : K' ≤ P := sup_le hK₁P hK₂P
  let _ : Algebra ↥K' ↥P := (IntermediateField.inclusion hK'leP).toRingHom.toAlgebra
  have : IsScalarTower ↥K' ↥P (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAI0 : AlgebraicIndependent ↥P v :=
    hs.1.map' (f := IsScalarTower.toAlgHom ↥P ↥(compositumOver L P) (AlgebraicClosure L))
      Subtype.coe_injective
  have hAI : AlgebraicIndependent ↥K' v :=
    hAI0.restrictScalars (IntermediateField.inclusion_injective hK'leP)
  -- Descend separability of the generators of `L` from `P(s)` to `K'(s)`.
  have hleKSPS : KS.restrictScalars K ≤ PS.restrictScalars K := by
    rw [hKSK, hPSK]; exact sup_le_sup_right hK'leP N
  have hTsepKS : ∀ y ∈ T, IsSeparable ↥KS y := by
    intro y hyT
    have hyIm : y ∈ imageL K L := hT ▸ IntermediateField.subset_adjoin K _ hyT
    have hyMP : y ∈ compositumOver L P := by
      have h : y ∈ (compositumOver L P).restrictScalars K := by
        rw [hMPK]; exact IsMemLE.le_iff_mem_imp_mem.1 le_sup_right hyIm
      exact h
    refine isSeparable_of_coeff_mem hleKSPS (hsepΩ y hyMP) fun j => ?_
    by_cases hj : j < (minpoly ↥PS y).natDegree + 1
    · have hmem : ((minpoly ↥PS y).coeff j : AlgebraicClosure L) ∈ cs := by
        rw [hcsdef]
        exact Finset.mem_biUnion.2 ⟨y, hyT, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩
      have hK₂' := hK₂ _ hmem
      have : ((minpoly ↥PS y).coeff j : AlgebraicClosure L) ∈ KS.restrictScalars K := by
        rw [hKSK]
        exact IsMemLE.le_iff_mem_imp_mem.1 (sup_le_sup_right le_sup_right N) hK₂'
      exact this
    · have h0 : (minpoly ↥PS y).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmem0 : ((minpoly ↥PS y).coeff j : AlgebraicClosure L) ∈ KS.restrictScalars K := by
        rw [h0, ZeroMemClass.coe_zero]
        exact zero_mem _
      exact hmem0
  -- Everything in the compositum is separable over `K'(s)`.
  have : IsScalarTower K ↥KS (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hCsep : ∀ z ∈ compositum K', IsSeparable ↥KS z := by
    have hle : (compositum K').restrictScalars K ≤
        (separableClosure ↥KS (AlgebraicClosure L)).restrictScalars K := by
      rw [compositum_restrictScalars]
      refine sup_le (fun x hx => ?_) ?_
      · have hxKS : x ∈ KS := by
          have h2 : x ∈ KS.restrictScalars K := by
            rw [hKSK]; exact IsMemLE.le_iff_mem_imp_mem.1 le_sup_left hx
          exact h2
        exact (separableClosure ↥KS (AlgebraicClosure L)).algebraMap_mem ⟨x, hxKS⟩
      · rw [← hT]
        exact IntermediateField.adjoin_le_iff.2 fun y hy =>
          mem_separableClosure_iff.2 (hTsepKS y hy)
    intro z hz
    exact mem_separableClosure_iff.1 (hle hz)
  refine ⟨K', {x : ↥(compositumOver L P) // x ∈ s}, inferInstance, v, hK'leP, hK'fin, hAI,
    ?_, ?_⟩
  · intro x hx
    exact hKSleC hx
  · exact hCsep


/-- The descent step, stated for an arbitrary perfect algebraic `P`. -/
theorem exists_finiteDimensional_le_formallySmooth_of_perfectField
    [Algebra.EssFiniteType K L] (P : IntermediateField K (AlgebraicClosure L))
    [PerfectField ↥P] [Algebra.IsAlgebraic K ↥P] :
    ∃ K' : IntermediateField K (AlgebraicClosure L), K' ≤ P ∧ FiniteDimensional K ↥K' ∧
      Algebra.FormallySmooth ↥K' ↥(compositum K') := by
  obtain ⟨K', ι, _, v, hK'leP, hK'fin, hAI, hsub, hCsep⟩ :=
    exists_finiteDimensional_le_separatingBasis_of_perfectField K L P
  refine ⟨K', hK'leP, hK'fin, ?_⟩
  set KS : IntermediateField ↥K' (AlgebraicClosure L) :=
    IntermediateField.adjoin ↥K' (Set.range v) with hKSdef
  let _ : Algebra ↥KS ↥(compositum K') :=
    ((algebraMap ↥KS (AlgebraicClosure L)).codRestrict (compositum K')
      (fun x => hsub x.property)).toAlgebra
  have : IsScalarTower ↥K' ↥KS ↥(compositum K') :=
    IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : IsScalarTower ↥KS ↥(compositum K') (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFS : Algebra.FormallySmooth ↥K' ↥KS := by
    rw [hKSdef]
    exact Algebra.FormallySmooth.adjoin_of_algebraicIndependent hAI
  have : Algebra.IsSeparable ↥KS ↥(compositum K') := by
    refine ⟨fun z => ?_⟩
    have h1 : minpoly ↥KS ((z : AlgebraicClosure L)) = minpoly ↥KS z :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ↥KS ↥(compositum K') (AlgebraicClosure L))
        Subtype.coe_injective z
    change (minpoly ↥KS z).Separable
    rw [← h1]
    exact hCsep (z : AlgebraicClosure L) z.property
  have : Algebra.FormallyEtale ↥KS ↥(compositum K') :=
    Algebra.FormallyEtale.of_isSeparable ↥KS ↥(compositum K')
  exact Algebra.FormallySmooth.comp ↥K' ↥KS ↥(compositum K')

/-- The geometric heart of Stacks [04KM]: inside `AlgebraicClosure L` one can find a *finite*
subextension `K'` of the relative perfect closure of `K` such that the compositum `L ⬝ K'` is
separably generated (equivalently, formally smooth) over `K'`.

This is the descent, along `exists_finiteDimensional_sup_mem`, of
`formallySmooth_compositum_perfectClosure`. -/
theorem exists_le_perfectClosure_finiteDimensional_formallySmooth
    [Algebra.EssFiniteType K L] :
    ∃ K' : IntermediateField K (AlgebraicClosure L),
      K' ≤ perfectClosure K (AlgebraicClosure L) ∧ FiniteDimensional K ↥K' ∧
        Algebra.FormallySmooth ↥K' ↥(compositum K') :=
  exists_finiteDimensional_le_formallySmooth_of_perfectField K L
    (perfectClosure K (AlgebraicClosure L))

/-- The geometric heart of Stacks [04KM]: inside `AlgebraicClosure L` one can find a *finite*
purely inseparable extension `K'/K` such that the compositum `L ⬝ K'` is separably generated
(equivalently, formally smooth) over `K'`. -/
theorem exists_finiteDimensional_isPurelyInseparable_formallySmooth
    [Algebra.EssFiniteType K L] :
    ∃ K' : IntermediateField K (AlgebraicClosure L),
      FiniteDimensional K ↥K' ∧ IsPurelyInseparable K ↥K' ∧
        Algebra.FormallySmooth ↥K' ↥(compositum K') := by
  obtain ⟨K', hle, hfin, hsm⟩ :=
    exists_le_perfectClosure_finiteDimensional_formallySmooth K L
  exact ⟨K', hfin, (le_perfectClosure_iff K (AlgebraicClosure L) K').1 hle, hsm⟩

/-- **Stacks [04KM]** (Algebra Lemma 10.42.4). -/
@[stacks 04KM]
theorem exists_purelyInseparable_formallySmooth (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] :
    ∃ (K' L' : Type u) (_ : Field K') (_ : Field L') (_ : Algebra K K') (_ : Algebra K' L')
      (_ : Algebra L L') (_ : Algebra K L') (_ : IsScalarTower K K' L') (_ : IsScalarTower K L L'),
      Module.Finite K K' ∧ Module.Finite L L' ∧
      Algebra.adjoin L (Set.range (algebraMap K' L')) = ⊤ ∧
      Algebra.FormallySmooth K' L' := by
  obtain ⟨K', hfin, _, hsm⟩ := exists_finiteDimensional_isPurelyInseparable_formallySmooth K L
  have hfin' : FiniteDimensional K ↥K' := hfin
  exact ⟨↥K', ↥(compositum K'), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hfin,
    finiteDimensional_compositum K', algebra_adjoin_range_algebraMap_compositum K', hsm⟩

end

end DartLean
