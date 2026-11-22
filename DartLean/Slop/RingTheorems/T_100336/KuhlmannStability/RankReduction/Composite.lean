module

public import DartLean.Slop.Valuation.Gauss
public import DartLean.Slop.Valuation.IntegralClosure
public import DartLean.Slop.Excellence.N2Japanese
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Helpers for the rank reduction

Helpers for `KuhlmannStability/RankReduction.lean` (composite valuations: finite rank → rank one).
-/

universe u

namespace DartLean

open IsLocalRing TensorProduct

section Coordinates

/-- **Coordinate criterion.**  For a `K`-basis `b` of `M` and an ideal `I` of a subring-like
`R → K`, `x ∈ I • span_R b` iff all `b`-coordinates of `x` come from `I`. -/
theorem mem_smul_span_basis_iff {R K M ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M] [Finite ι]
    (b : Module.Basis ι K M) (I : Ideal R) (x : M) :
    x ∈ I • Submodule.span R (Set.range b) ↔ ∀ i, ∃ c ∈ I, algebraMap R K c = b.repr x i := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rw [Submodule.mem_ideal_smul_span_iff_exists_sum]
    rintro ⟨a, ha, rfl⟩ i
    refine ⟨a i, ha i, ?_⟩
    have : (a.sum fun i c => c • b i) = ∑ j, (fun j => algebraMap R K (a j)) j • b j := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.sum_congr rfl fun j _ => (algebraMap_smul K (a j) (b j)).symm
    rw [this, Module.Basis.repr_sum_self]
  · intro h
    choose c hc hcx using h
    have hx : x = ∑ i, c i • b i := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcx i, algebraMap_smul]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (hc i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Special case `I = ⊤`: membership in the `R`-span of a `K`-basis. -/
theorem mem_span_basis_iff {R K M ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M] [Finite ι]
    (b : Module.Basis ι K M) (x : M) :
    x ∈ Submodule.span R (Set.range b) ↔ ∀ i, ∃ c : R, algebraMap R K c = b.repr x i := by
  have := mem_smul_span_basis_iff (R := R) b ⊤ x
  rw [Submodule.top_smul] at this
  rw [this]
  simp

end Coordinates

section Fibre

variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]

/-- The special fibre `κ ⊗_O T` is reduced iff `𝔪T` is a radical ideal (elementwise form). -/
theorem isReduced_residueField_tensor_iff {T : Type*} [CommRing T] [Algebra O T] :
    IsReduced (ResidueField O ⊗[O] T) ↔ ∀ t : T, ∀ N : ℕ,
      t ^ N ∈ maximalIdeal O • (⊤ : Submodule O T) → t ∈ maximalIdeal O • (⊤ : Submodule O T) := by
  constructor
  · intro h t N ht
    rw [← one_tmul_eq_zero_iff] at ht ⊢
    have : ((1 : ResidueField O) ⊗ₜ[O] t) ^ N = 0 := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow]; exact ht
    exact IsNilpotent.eq_zero ⟨N, this⟩
  · intro h
    refine ⟨fun z ⟨N, hz⟩ => ?_⟩
    obtain ⟨t, rfl⟩ := exists_eq_one_tmul z
    rw [Algebra.TensorProduct.tmul_pow, one_pow, one_tmul_eq_zero_iff] at hz
    rw [one_tmul_eq_zero_iff]
    exact h t N hz

omit [IsDomain O] [ValuationRing O] in
/-- For an `O`-subalgebra `S ⊆ L`, `x ∈ I • ⊤` in `S` iff `x ∈ I • S` in `L`. -/
theorem mem_smul_top_subalgebra_iff {L : Type*} [CommRing L] [Algebra O L] (S : Subalgebra O L)
    (I : Ideal O) (x : S) :
    x ∈ I • (⊤ : Submodule O S) ↔ (x : L) ∈ I • Subalgebra.toSubmodule S := by
  have h1 : Subalgebra.toSubmodule S = (⊤ : Submodule O S).map S.val.toLinearMap := by
    rw [Submodule.map_top]; ext y; simp
  rw [h1, ← Submodule.map_smul'']
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]

end Fibre

section GoodOrder

variable (Ō : Type u) [CommRing Ō] [IsDomain Ō] [ValuationRing Ō] {κ : Type u} [Field κ]
  [Algebra Ō κ]

/-- A `κ`-basis `b` of a `κ`-algebra `A` is **good** for `Ō ⊆ κ` if its `Ō`-span `T` is a
subring and `𝔪T` is radical in `T` (i.e. `T` is an `Ō`-order of `A` with reduced special
fibre). -/
structure IsGoodBasis {A : Type*} [CommRing A] [Algebra κ A] [Algebra Ō A] [IsScalarTower Ō κ A]
    {ι : Type*} (b : Module.Basis ι κ A) : Prop where
  one_mem : (1 : A) ∈ Submodule.span Ō (Set.range b)
  mul_mem : ∀ x y, x ∈ Submodule.span Ō (Set.range b) → y ∈ Submodule.span Ō (Set.range b) →
    x * y ∈ Submodule.span Ō (Set.range b)
  radical : ∀ x ∈ Submodule.span Ō (Set.range b), ∀ N : ℕ,
    x ^ N ∈ maximalIdeal Ō • Submodule.span Ō (Set.range b) →
      x ∈ maximalIdeal Ō • Submodule.span Ō (Set.range b)

variable {Ō}

/-- Good bases transport along `κ`-algebra isomorphisms. -/
theorem IsGoodBasis.map {A A' : Type*} [CommRing A] [Algebra κ A] [Algebra Ō A]
    [IsScalarTower Ō κ A] [CommRing A'] [Algebra κ A'] [Algebra Ō A'] [IsScalarTower Ō κ A']
    {ι : Type*} [Finite ι] {b : Module.Basis ι κ A'} (hb : IsGoodBasis Ō b) (e : A' ≃ₐ[κ] A) :
    IsGoodBasis Ō (b.map e.toLinearEquiv) := by
  have key : ∀ (I : Ideal Ō) (x : A), x ∈ I • Submodule.span Ō (Set.range (b.map e.toLinearEquiv))
      ↔ e.symm x ∈ I • Submodule.span Ō (Set.range b) := by
    intro I x
    rw [mem_smul_span_basis_iff, mem_smul_span_basis_iff, Module.Basis.map_repr]
    rfl
  have key' : ∀ x : A, x ∈ Submodule.span Ō (Set.range (b.map e.toLinearEquiv))
      ↔ e.symm x ∈ Submodule.span Ō (Set.range b) := by
    intro x
    have := key ⊤ x
    rwa [Submodule.top_smul, Submodule.top_smul] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [key', map_one]; exact hb.one_mem
  · intro x y hx hy
    rw [key'] at hx hy ⊢
    rw [map_mul]; exact hb.mul_mem _ _ hx hy
  · intro x hx N hxN
    rw [key'] at hx
    rw [key, map_pow] at hxN
    rw [key]
    exact hb.radical _ hx N hxN

/-- Products of good bases are good. -/
theorem IsGoodBasis.pi {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, CommRing (A j)] [∀ j, Algebra κ (A j)] [∀ j, Algebra Ō (A j)]
    [∀ j, IsScalarTower Ō κ (A j)] {ι : J → Type*} [∀ j, Finite (ι j)]
    {b : ∀ j, Module.Basis (ι j) κ (A j)} (hb : ∀ j, IsGoodBasis Ō (b j)) :
    IsGoodBasis Ō (Pi.basis b) := by
  have key : ∀ (I : Ideal Ō) (x : ∀ j, A j), x ∈ I • Submodule.span Ō (Set.range (Pi.basis b))
      ↔ ∀ j, x j ∈ I • Submodule.span Ō (Set.range (b j)) := by
    intro I x
    rw [mem_smul_span_basis_iff]
    simp_rw [mem_smul_span_basis_iff, Pi.basis_repr]
    exact ⟨fun h j i => h ⟨j, i⟩, fun h ji => h ji.1 ji.2⟩
  have key' : ∀ x : ∀ j, A j, x ∈ Submodule.span Ō (Set.range (Pi.basis b))
      ↔ ∀ j, x j ∈ Submodule.span Ō (Set.range (b j)) := by
    intro x
    have := key ⊤ x
    simp only [Submodule.top_smul] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [key']; exact fun j => (hb j).one_mem
  · intro x y hx hy
    rw [key'] at hx hy ⊢
    exact fun j => (hb j).mul_mem _ _ (hx j) (hy j)
  · intro x hx N hxN
    rw [key'] at hx
    rw [key] at hxN ⊢
    exact fun j => (hb j).radical _ (hx j) N (hxN j)

variable [IsFractionRing Ō κ]

/-- **Field case.**  For a finite field extension `A/κ` with `Ō` N-2 and `𝔪 = 𝔪²`, a basis of the
integral closure is a good basis. -/
theorem exists_isGoodBasis_of_field (hN2 : IsN2 Ō) (hm : IsIdempotentElem (maximalIdeal Ō))
    (A : Type u) [Field A] [Algebra κ A] [Algebra Ō A] [IsScalarTower Ō κ A]
    [FiniteDimensional κ A] :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Module.Basis ι κ A), IsGoodBasis Ō b := by
  have hfin : Module.Finite Ō (integralClosure Ō A) := hN2 κ A inferInstance
  obtain ⟨hfree, -⟩ := free_integralClosure_of_finite (O := Ō) (K := κ) (L := A)
  set T := integralClosure Ō A
  let bT := Module.Free.chooseBasis Ō T
  let bκ := Algebra.TensorProduct.basis (ResidueField Ō) bT
  have hbκ : LinearIndependent (ResidueField Ō)
      (fun i => (1 : ResidueField Ō) ⊗ₜ[Ō] bT i) := by
    have : (fun i => (1 : ResidueField Ō) ⊗ₜ[Ō] bT i) = bκ :=
      funext fun i => (Algebra.TensorProduct.basis_apply bT i).symm
    rw [this]; exact bκ.linearIndependent
  have hli := linearIndependent_of_linearIndependent_residue' (K := κ) T (fun i => bT i) hbκ
  have hsp := span_K_eq_top_of_span_O (K := κ) (fun i => bT i) bT.span_eq
  let b : Module.Basis _ κ A := Module.Basis.mk hli hsp.ge
  have hspan : Submodule.span Ō (Set.range b) = Subalgebra.toSubmodule T := by
    have : Set.range b = T.val.toLinearMap '' Set.range bT := by
      rw [← Set.range_comp]; ext; simp [b]
    rw [this, ← Submodule.map_span, bT.span_eq, Submodule.map_top]
    ext y; simp
  refine ⟨_, inferInstance, b, ⟨?_, ?_, ?_⟩⟩
  · rw [hspan]; exact T.one_mem
  · rw [hspan]; exact fun x y hx hy => T.mul_mem hx hy
  · have hred := isReduced_of_finite_integralClosure (O := Ō) (K := κ) (L := A) hm
    rw [isReduced_residueField_tensor_iff] at hred
    rw [hspan]
    intro x hx N hxN
    have h1 := (mem_smul_top_subalgebra_iff T (maximalIdeal Ō) (⟨x, hx⟩ ^ N)).2 hxN
    exact (mem_smul_top_subalgebra_iff T (maximalIdeal Ō) ⟨x, hx⟩).1 (hred _ N h1)

/-- **Reduced finite algebras have good bases** (product decomposition into fields). -/
theorem exists_isGoodBasis (hN2 : IsN2 Ō) (hm : IsIdempotentElem (maximalIdeal Ō))
    (A : Type u) [CommRing A] [IsReduced A] [Algebra κ A] [Algebra Ō A] [IsScalarTower Ō κ A]
    [Module.Finite κ A] :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Module.Basis ι κ A), IsGoodBasis Ō b := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite κ A
  let J := MaximalSpectrum A
  have : Fintype J := Fintype.ofFinite J
  let e : A ≃ₐ[κ] ∀ I : J, A ⧸ I.asIdeal := (IsArtinianRing.equivPi A).restrictScalars κ
  have hfac : ∀ I : J, ∃ (ι : Type u) (_ : Fintype ι) (b : Module.Basis ι κ (A ⧸ I.asIdeal)),
      IsGoodBasis Ō b := by
    intro I
    have := I.isMaximal
    let _ : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field _
    have : FiniteDimensional κ (A ⧸ I.asIdeal) := inferInstance
    exact exists_isGoodBasis_of_field hN2 hm (A ⧸ I.asIdeal)
  choose ι hι b hb using hfac
  refine ⟨_, inferInstance, (Pi.basis b).map e.symm.toLinearEquiv, ?_⟩
  exact (IsGoodBasis.pi hb).map e.symm

end GoodOrder

section Composite

variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]

/-- A localization of a valuation domain at a prime is a valuation domain. -/
instance valuationRing_localizationAtPrime (P : Ideal O) [P.IsPrime] :
    ValuationRing (Localization.AtPrime P) := by
  rw [ValuationRing.iff_dvd_total]
  constructor
  intro α β
  have hA : ∀ (z : O) (w : P.primeCompl), Associated
      (IsLocalization.mk' (Localization.AtPrime P) z w) (algebraMap O _ z) :=
    fun z w => ⟨(IsLocalization.map_units _ w).unit, by simp [IsLocalization.mk'_spec]⟩
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl α
  obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl β
  rw [(hA x s).dvd_iff_dvd_left, (hA y t).dvd_iff_dvd_right, (hA y t).dvd_iff_dvd_left,
    (hA x s).dvd_iff_dvd_right]
  rcases ValuationRing.dvd_total x y with h | h
  · exact Or.inl (map_dvd _ h)
  · exact Or.inr (map_dvd _ h)

/-- In a valuation domain `P·O_P = P`: an element of `P O_P` comes from `P`. -/
theorem exists_mem_eq_algebraMap_of_mem_map (P : Ideal O) [P.IsPrime]
    {z : Localization.AtPrime P} (hz : z ∈ P.map (algebraMap O (Localization.AtPrime P))) :
    ∃ p ∈ P, z = algebraMap O _ p := by
  obtain ⟨⟨p, s⟩, hps⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).1 hz
  have hs : (s : O) ∉ P := s.property
  rcases ValuationRing.dvd_total (s : O) (p : O) with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨q, ?_, ?_⟩
    · have : (s : O) * q ∈ P := hq ▸ p.property
      exact ((Ideal.IsPrime.mem_or_mem ‹_› this).resolve_left hs)
    · have hs0 : algebraMap O (Localization.AtPrime P) (s : O) ≠ 0 := by
        intro h0
        have := (IsLocalization.map_units (Localization.AtPrime P) s)
        rw [h0] at this
        exact not_isUnit_zero this
      apply mul_right_cancel₀ hs0
      rw [hps, hq, map_mul, mul_comm]
  · exact absurd (hq ▸ Ideal.mul_mem_right _ _ p.property) hs

/-- Elements of `O_P` whose residue in `κ(P)` comes from `O` lie in (the image of) `O`. -/
theorem exists_eq_algebraMap_of_residue_eq (P : Ideal O) [P.IsPrime]
    (r : Localization.AtPrime P) (o : O)
    (h : residue (Localization.AtPrime P) r =
      residue (Localization.AtPrime P) (algebraMap O _ o)) :
    ∃ o' : O, r = algebraMap O _ o' := by
  have : r - algebraMap O _ o ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [← residue_eq_zero_iff, map_sub, h, sub_self]
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at this
  obtain ⟨p, -, hp⟩ := exists_mem_eq_algebraMap_of_mem_map P this
  exact ⟨o + p, by rw [map_add, ← hp]; ring⟩

omit [IsDomain O] [ValuationRing O] in
/-- The residue of `o ∈ O` in `κ(P)` vanishes iff `o ∈ P`. -/
theorem residue_algebraMap_eq_zero_iff (P : Ideal O) [P.IsPrime] (o : O) :
    residue (Localization.AtPrime P) (algebraMap O _ o) = 0 ↔ o ∈ P := by
  rw [residue_eq_zero_iff, ← Ideal.mem_comap]
  change o ∈ Ideal.under O (maximalIdeal (Localization.AtPrime P)) ↔ _
  rw [Localization.AtPrime.under_maximalIdeal]

/-- **Rank reduction core: composite of valuation rings.**  Let `O` be a valuation domain and `P` a
prime with
`P = P²` and `𝔪 = 𝔪²`.  If `O_P` and `O/P` are N-2, so is `O`. -/
theorem isN2_of_isN2_localization_of_isN2_quotient (P : Ideal O) [P.IsPrime]
    (hloc : IsN2 (Localization.AtPrime P)) (hquot : IsN2 (O ⧸ P))
    (hP : IsIdempotentElem P) (hm : IsIdempotentElem (maximalIdeal O)) : IsN2 O := by
  classical
  intro F _ _ _ L _ _ _ _ hfin
  have : FiniteDimensional F L := hfin
  -- the localization `R = O_P` and its algebra structures
  let R := Localization.AtPrime P
  have hunit : ∀ y : P.primeCompl, IsUnit (algebraMap O F y) := fun y =>
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective O F)).2
      (fun h => y.property (h ▸ P.zero_mem)))
  let _ : Algebra R F := (IsLocalization.lift (M := P.primeCompl) hunit).toAlgebra
  have : IsScalarTower O R F :=
    IsScalarTower.of_algebraMap_eq fun o => (IsLocalization.lift_eq hunit o).symm
  have : IsFractionRing R F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R F
  let _ : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O R L := IsScalarTower.of_algebraMap_eq fun o => by
    change _ = algebraMap F L (algebraMap R F (algebraMap O R o))
    rw [← IsScalarTower.algebraMap_apply O R F, ← IsScalarTower.algebraMap_apply O F L]
  -- the integral closure `S₁` of `O_P`
  let S₁ := integralClosure R L
  have : Module.Finite R S₁ := hloc F L hfin
  obtain ⟨hfree, hrank⟩ := free_integralClosure_of_finite (O := R) (K := F) (L := L)
  have hmR : IsIdempotentElem (maximalIdeal R) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    unfold IsIdempotentElem
    rw [← Ideal.map_mul, hP.eq]
  have hred := isReduced_of_finite_integralClosure (O := R) (K := F) (L := L) hmR
  -- the special fibre `A = κ(P) ⊗ S₁` and the residue ring `Ō = O/P`
  let κ := P.ResidueField
  let A := κ ⊗[R] S₁
  let Ō := O ⧸ P
  have : ValuationRing Ō := Function.Surjective.valuationRing _ Ideal.Quotient.mk_surjective
  have : IsScalarTower Ō κ A := inferInstance
  have hmap : maximalIdeal Ō = (maximalIdeal O).map (Ideal.Quotient.mk P) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotient_mk_mem_maximalIdeal_iff O P x]
    constructor
    · exact fun h => Ideal.mem_map_of_mem _ h
    · intro h
      exact (quotient_mk_mem_maximalIdeal_iff O P x).1 (Ideal.map_le_iff_le_comap.2
        (fun y hy => Ideal.mem_comap.2 ((quotient_mk_mem_maximalIdeal_iff O P y).2 hy)) h)
  have hmŌ : IsIdempotentElem (maximalIdeal Ō) := by
    unfold IsIdempotentElem
    rw [hmap, ← Ideal.map_mul, hm.eq]
  obtain ⟨ι, _, B, hB⟩ := exists_isGoodBasis (Ō := Ō) (κ := κ) hquot hmŌ A
  -- lift the good basis to `S₁`
  choose s₀ hs₀ using fun i => exists_eq_one_tmul (O := R) (B i)
  have hliκ : LinearIndependent κ (fun i => (1 : κ) ⊗ₜ[R] s₀ i) := by
    have : (fun i => (1 : κ) ⊗ₜ[R] s₀ i) = B := funext fun i => (hs₀ i).symm
    rw [this]; exact B.linearIndependent
  have hliF := linearIndependent_of_linearIndependent_residue' (K := F) S₁ s₀ hliκ
  have hcard : Fintype.card ι = Module.finrank F L := by
    rw [← hrank, ← Module.finrank_baseChange (R := κ), Module.finrank_eq_card_basis B]
  have : Nonempty ι := by
    rw [← Fintype.card_pos_iff, hcard]; exact Module.finrank_pos
  let sB : Module.Basis ι F L := basisOfLinearIndependentOfCardEqFinrank hliF hcard
  have hsB : ∀ i, sB i = s₀ i := fun i => by simp [sB]
  have hspanF : Submodule.span F (Set.range fun i => (s₀ i : L)) = ⊤ := by
    have : (fun i => (s₀ i : L)) = sB := funext fun i => (hsB i).symm
    rw [this]; exact sB.span_eq
  -- every element of `S₁` has `R`-coordinates in `sB`
  have hR : ∀ y : S₁, ∀ i, ∃ r : R, algebraMap R F r = sB.repr y i := by
    intro y
    have h1 := mem_span_of_residue_basis (K := F) s₀ hliκ hspanF y
    have h2 : (y : L) ∈ Submodule.span R (Set.range sB) := by
      have : Set.range sB = S₁.val.toLinearMap '' Set.range s₀ := by
        rw [← Set.range_comp]; ext; simp [hsB]
      rw [this, ← Submodule.map_span]
      exact ⟨y, h1, rfl⟩
    exact (mem_span_basis_iff (R := R) sB y).1 h2
  -- `B`-coordinates of `1 ⊗ y` are the residues of the `sB`-coordinates of `y`
  have hcoord : ∀ (y : S₁) (r : ι → R), (∀ i, algebraMap R F (r i) = sB.repr y i) →
      ∀ i, B.repr ((1 : κ) ⊗ₜ[R] y) i = algebraMap R κ (r i) := by
    intro y r hr
    have hy : y = ∑ i, r i • s₀ i := by
      apply Subtype.ext
      conv_lhs => rw [← sB.sum_repr (y : L)]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hr i, hsB, algebraMap_smul]
    have : (1 : κ) ⊗ₜ[R] y = ∑ i, algebraMap R κ (r i) • B i := by
      rw [hy, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, ← hs₀ i, algebraMap_smul]
    intro i
    rw [this, B.repr_sum_self]
  have hBcoord : ∀ (y : S₁) (o : ι → O), (∀ i, algebraMap O F (o i) = sB.repr y i) →
      ∀ i, B.repr ((1 : κ) ⊗ₜ[R] y) i = algebraMap Ō κ (Ideal.Quotient.mk P (o i)) := by
    intro y o ho i
    rw [hcoord y (fun i => algebraMap O R (o i)) (fun i => by
      rw [← IsScalarTower.algebraMap_apply, ho]) i, Ideal.algebraMap_quotient_residueField_mk,
      ← IsScalarTower.algebraMap_apply]
  -- the candidate order `S'' = ⊕ O sᵢ`
  set S'' := Submodule.span O (Set.range sB) with hS''
  have hsub : ∀ x ∈ S'', x ∈ S₁ := by
    intro x hx
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule S₁).restrictScalars O)).2 ?_ hx
    rintro _ ⟨i, rfl⟩
    rw [hsB]; exact (s₀ i).property
  have hfwd : ∀ (I : Ideal O) (y : S₁), (y : L) ∈ I • S'' →
      (1 : κ) ⊗ₜ[R] y ∈ I.map (Ideal.Quotient.mk P) • Submodule.span Ō (Set.range B) := by
    intro I y hy
    choose c hc hcy using (mem_smul_span_basis_iff sB I (y : L)).1 hy
    rw [mem_smul_span_basis_iff]
    intro i
    exact ⟨_, Ideal.mem_map_of_mem _ (hc i), (hBcoord y c hcy i).symm⟩
  have hfwd' : ∀ y : S₁, (y : L) ∈ S'' → (1 : κ) ⊗ₜ[R] y ∈ Submodule.span Ō (Set.range B) := by
    intro y hy
    have := hfwd ⊤ y (by rwa [Submodule.top_smul])
    rwa [Ideal.map_top, Submodule.top_smul] at this
  have hback : ∀ (I : Ideal O), P ≤ I → ∀ y : S₁, (y : L) ∈ S'' →
      (1 : κ) ⊗ₜ[R] y ∈ I.map (Ideal.Quotient.mk P) • Submodule.span Ō (Set.range B) →
      (y : L) ∈ I • S'' := by
    intro I hPI y hy hyI
    choose o ho using (mem_span_basis_iff sB (y : L)).1 hy
    rw [mem_smul_span_basis_iff] at hyI
    rw [hS'', mem_smul_span_basis_iff]
    intro i
    obtain ⟨ō, hō, hōy⟩ := hyI i
    rw [hBcoord y o ho i] at hōy
    have := IsFractionRing.injective Ō κ hōy
    rw [this, Ideal.mem_quotient_iff_mem hPI] at hō
    exact ⟨o i, hō, ho i⟩
  have hpre : ∀ y : S₁, (1 : κ) ⊗ₜ[R] y ∈ Submodule.span Ō (Set.range B) → (y : L) ∈ S'' := by
    intro y hy
    choose r hr using hR y
    rw [mem_span_basis_iff] at hy
    rw [hS'', mem_span_basis_iff]
    intro i
    obtain ⟨ō, hō⟩ := hy i
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective ō
    rw [hcoord y r hr i, Ideal.algebraMap_quotient_residueField_mk,
      IsScalarTower.algebraMap_apply O R κ] at hō
    obtain ⟨o', ho'⟩ := exists_eq_algebraMap_of_residue_eq P (r i) o hō.symm
    exact ⟨o', by rw [← hr i, ho', ← IsScalarTower.algebraMap_apply]⟩
  have h1 : (1 : L) ∈ S'' := by
    have := hpre 1 (by rw [← Algebra.TensorProduct.one_def]; exact hB.one_mem)
    simpa using this
  have hmul : ∀ x y : L, x ∈ S'' → y ∈ S'' → x * y ∈ S'' := by
    intro x y hx hy
    have htm : (1 : κ) ⊗ₜ[R] ((⟨x, hsub x hx⟩ : S₁) * ⟨y, hsub y hy⟩) =
        ((1 : κ) ⊗ₜ[R] (⟨x, hsub x hx⟩ : S₁)) * ((1 : κ) ⊗ₜ[R] (⟨y, hsub y hy⟩ : S₁)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact hpre _ (by rw [htm]; exact hB.mul_mem _ _ (hfwd' _ hx) (hfwd' _ hy))
  let S : Subalgebra O L := Submodule.toSubalgebra S'' h1 hmul
  have hinj : Function.Injective fun r : O => r • (1 : F) := by
    intro a b h
    simp only [Algebra.smul_def, mul_one] at h
    exact IsFractionRing.injective O F h
  have hliO : LinearIndependent O sB := sB.linearIndependent.restrict_scalars hinj
  let bS : Module.Basis ι O S := Module.Basis.span hliO
  have : Module.Free O S := Module.Free.of_basis bS
  have : Module.Finite O S := Module.Finite.of_basis bS
  have hrkS : Module.finrank O S = Module.finrank F L := by
    rw [Module.finrank_eq_card_basis bS, hcard]
  have hredS : IsReduced (ResidueField O ⊗[O] S) := by
    rw [isReduced_residueField_tensor_iff]
    intro x N hx
    rw [mem_smul_top_subalgebra_iff] at hx ⊢
    have hxS : (x : L) ∈ S'' := x.property
    let x₁ : S₁ := ⟨x, hsub _ hxS⟩
    have hT1 := hfwd' x₁ hxS
    have hT2 : ((1 : κ) ⊗ₜ[R] x₁) ^ N ∈
        maximalIdeal Ō • Submodule.span Ō (Set.range B) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hmap]
      exact hfwd _ (x₁ ^ N) hx
    have := hB.radical _ hT1 N hT2
    rw [hmap] at this
    exact hback _ (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) x₁ hxS this
  have hle := integralClosure_le_of_isReduced (K := F) S hrkS hredS
  have hge : Subalgebra.toSubmodule S ≤ Subalgebra.toSubmodule (integralClosure O L) :=
    fun x hx => IsIntegral.of_mem_of_fg S (Module.Finite.iff_fg.1 inferInstance) x hx
  refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure O L))).mpr ?_
  rw [le_antisymm hle hge]
  exact Module.Finite.iff_fg.1 inferInstance

end Composite

section AlgClosed

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

/-- In a valuation domain with algebraically closed fraction field every prime is idempotent
(square roots exist). -/
theorem isIdempotentElem_of_isAlgClosed [IsAlgClosed (FractionRing V)] (I : Ideal V) [I.IsPrime] :
    IsIdempotentElem I := by
  unfold IsIdempotentElem
  refine le_antisymm Ideal.mul_le_right fun a ha => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap V (FractionRing V) a) two_pos
  have hint : IsIntegral V z := ⟨Polynomial.X ^ 2 - Polynomial.C a,
    Polynomial.monic_X_pow_sub_C a two_ne_zero, by simp [hz]⟩
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hc : c * c = a := IsFractionRing.injective V (FractionRing V) (by rw [map_mul, ← hz, sq])
  have hcI : c ∈ I := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› (hc.symm ▸ ha : c * c ∈ I) with h | h <;> exact h
  exact hc ▸ Ideal.mul_mem_mul hcI hcI

/-- The residue field of a valuation domain with algebraically closed fraction field is
algebraically closed. -/
theorem isAlgClosed_residueField [IsAlgClosed (FractionRing V)] :
    IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hqp, hdeg, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts _ |>.2 fun n => residue_surjective _) hp
  have hq0 : (q.map (algebraMap V (FractionRing V))).degree ≠ 0 := by
    rw [hq.degree_map, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hq0
  have hint : IsIntegral V z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map,
    ← Polynomial.aeval_def] at hz⟩
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue V c, ?_⟩
  have : q.eval c = 0 := by
    apply IsFractionRing.injective V (FractionRing V)
    rw [map_zero, ← Polynomial.eval_map_apply, ← Polynomial.IsRoot.def.1 hz]
  rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]

end AlgClosed

section Dim

/-- If `𝔭 ≠ 0` is a prime of a domain of dimension `≤ d + 1`, then `dim R/𝔭 ≤ d`. -/
theorem krullDimLE_quotient_of_ne_bot {R : Type*} [CommRing R] [IsDomain R] (𝔭 : Ideal R)
    [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (d : ℕ) [hR : Ring.KrullDimLE (d + 1) R] :
    Ring.KrullDimLE d (R ⧸ 𝔭) := by
  rw [Ring.krullDimLE_iff, ringKrullDim_quotient]
  refine iSup_le fun p => ?_
  let f : PrimeSpectrum.zeroLocus (𝔭 : Set R) → PrimeSpectrum R := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  let q := p.map f hf
  let b : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hb : b < q.head := by
    change (⊥ : Ideal R) < (p.head : PrimeSpectrum R).asIdeal
    rw [bot_lt_iff_ne_bot]
    intro h0
    apply h𝔭
    have := (PrimeSpectrum.mem_zeroLocus _ _).1 p.head.property
    rw [h0] at this
    exact le_bot_iff.1 this
  have := Order.LTSeries.length_le_krullDim (q.cons b hb)
  rw [RelSeries.cons_length] at this
  have hd := (Ring.krullDimLE_iff.1 hR).trans' this
  change ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) at hd
  have : p.length + 1 ≤ d + 1 := by exact_mod_cast hd
  exact_mod_cast (by omega : p.length ≤ d)

/-- If `𝔭 ≠ 𝔪` is a prime of a local ring of dimension `≤ d + 1`, then `dim R_𝔭 ≤ d`. -/
theorem krullDimLE_localization_of_ne_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ maximalIdeal R) (d : ℕ)
    [hR : Ring.KrullDimLE (d + 1) R] : Ring.KrullDimLE d (Localization.AtPrime 𝔭) := by
  rw [Ring.krullDimLE_iff]
  refine iSup_le fun p => ?_
  let f := PrimeSpectrum.comap (algebraMap R (Localization.AtPrime 𝔭))
  have hf : StrictMono f := Monotone.strictMono_of_injective (fun Q Q' hQ => Ideal.comap_mono hQ)
    (PrimeSpectrum.localization_comap_injective _ 𝔭.primeCompl)
  let q := p.map f hf
  let b : PrimeSpectrum R := ⟨maximalIdeal R, inferInstance⟩
  have hb : q.last < b := by
    change Ideal.comap _ (p.last : PrimeSpectrum _).asIdeal < maximalIdeal R
    refine lt_of_le_of_lt (b := 𝔭) ?_ (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
      h𝔭)
    have h1 : Ideal.comap (algebraMap R (Localization.AtPrime 𝔭)) (p.last.asIdeal) ≤
        Ideal.comap (algebraMap R (Localization.AtPrime 𝔭)) (maximalIdeal _) :=
      Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top p.last.isPrime))
    exact h1.trans (Localization.AtPrime.under_maximalIdeal (I := 𝔭)).le
  have := Order.LTSeries.length_le_krullDim (q.snoc b hb)
  rw [RelSeries.snoc_length] at this
  have hd := (Ring.krullDimLE_iff.1 hR).trans' this
  change ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) at hd
  have : p.length + 1 ≤ d + 1 := by exact_mod_cast hd
  exact_mod_cast (by omega : p.length ≤ d)

end Dim

end DartLean
