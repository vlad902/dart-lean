module

public import DartLean.Slop.RingProperties.P_119.CompleteP1
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Trace.Quotient
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

/-! # Unramified extensions enlarging a finite residue field

Let `A` be a local integrally closed domain with fraction field `K` and finite residue field
`k = A ⧸ 𝔪`. For every `n` we build a finite free local extension `A'` of `A`, integrally closed,
with fraction field a finite separable extension `L'` of `K`, whose residue field has at least
`n` elements, and such that `𝔪 A'` is the maximal ideal of `A'`.

## Construction

A `ResidueFieldEnlargement A n` is a monic `f ∈ A[Y]` of degree `d ≥ n` whose reduction
`f̄ ∈ k[Y]` is irreducible; one exists when `k` is finite (`ResidueFieldEnlargement.nonempty`).
Then (Gauss) `f` is irreducible over `K`, `L' := K[Y]/(f)` (`ResidueFieldEnlargement.L`) is a
field, `θ` is the class of `Y` and `A' := A[θ] ⊆ L'` (`ResidueFieldEnlargement.A'`).

* `basis`: `1, θ, …, θ^{d-1}` is an `A`-basis of `A'` (so `Module.Free`, `Module.Finite`), and
  `basisK` the same elements as a `K`-basis of `L'`; `basisK_repr_coe` says the coordinates agree.
* `isMaximal_map`, `maximalIdeal_eq`: `A'/𝔪A' ≅ k[Y]/(f̄)` is a field and `A'` is local with
  maximal ideal `𝔪A'`; `isUnit_of_mk_ne_zero`, `isUnit_of_repr_notMem`.
* `isUnit_discr`: the discriminant of `basis` is a unit (it reduces to the discriminant of the
  separable extension `k[Y]/(f̄)` of the perfect field `k`). Hence `L'/K` is separable and every
  element of `L'` integral over `A` lies in `A'` (`mem_of_isIntegral`, via
  `Algebra.discr_mul_isIntegral_mem_adjoin`): `A'` is the integral closure of `A` in `L'`, so
  `IsFractionRing A' L'` and `IsIntegrallyClosed A'`.
* `ε`: `n` elements of `A'` with pairwise differences units.
* `π₀`, `π₀K`: the `θ⁰`-coordinates, compatible (`π₀K_coe`), with `π₀K_algebraMap`; hence
  `A' ∩ K = A` (`mem_range_of_algebraMap_mem`).
* `isLocalFiltComplete`: completeness along a filtration passes from `A` to `A'`; so
  `p1_of_isLocalFiltComplete` applies to `A'` (`p1`).

Infrastructure for `MP_14 P_119`. -/

noncomputable section

namespace DartLean

open Polynomial IsLocalRing Module

attribute [local instance] Ideal.Quotient.field

/-- Over a finite field there are monic irreducible polynomials of arbitrarily large degree. -/
theorem FiniteField.exists_monic_irreducible_le_natDegree (k : Type*) [Field k] [Finite k]
    (n : ℕ) : ∃ g : k[X], g.Monic ∧ Irreducible g ∧ n ≤ g.natDegree := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let l := FiniteField.Extension k (ringChar k) (n + 1)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k l
  have hαi : IsIntegral k α := .of_finite k α
  refine ⟨minpoly k α, minpoly.monic hαi, minpoly.irreducible hαi, ?_⟩
  rw [← IntermediateField.adjoin.finrank hαi, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension]
  omega

variable (A : Type*) [CommRing A] [IsLocalRing A]

/-- The data of an unramified extension of `A` of degree `≥ n`: a monic `f ∈ A[Y]` of degree
`≥ n` with irreducible reduction modulo `𝔪`. -/
structure ResidueFieldEnlargement (n : ℕ) where
  /-- The defining polynomial. -/
  f : A[X]
  monic : f.Monic
  irreducible_residue : Irreducible (f.map (Ideal.Quotient.mk (maximalIdeal A)))
  le_natDegree : n ≤ f.natDegree

namespace ResidueFieldEnlargement

/-- Existence: lift a monic irreducible polynomial of degree `≥ n` over the finite residue
field. -/
theorem nonempty [Finite (ResidueField A)] (n : ℕ) : Nonempty (ResidueFieldEnlargement A n) := by
  have : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  obtain ⟨g, hg, hgi, hgd⟩ := FiniteField.exists_monic_irreducible_le_natDegree
    (A ⧸ maximalIdeal A) n
  obtain ⟨f, hf, hfd, hfm⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ Ideal.Quotient.mk_surjective g) hg
  exact ⟨⟨f, hfm, hf ▸ hgi, hfd ▸ hgd⟩⟩

variable {A} {n : ℕ} (D : ResidueFieldEnlargement A n)

theorem natDegree_pos : 0 < D.f.natDegree := by
  have := D.irreducible_residue.natDegree_pos
  rwa [Monic.natDegree_map D.monic] at this

variable [IsDomain A]

theorem irreducible : Irreducible D.f :=
  Monic.irreducible_of_irreducible_map (Ideal.Quotient.mk _) _ D.monic D.irreducible_residue

variable [IsIntegrallyClosed A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

/-- Gauss's lemma: `f` stays irreducible over `K`. -/
theorem irreducible_map : Irreducible (D.f.map (algebraMap A K)) :=
  (Monic.irreducible_iff_irreducible_map_fraction_map D.monic).1 D.irreducible

instance : Fact (Irreducible (D.f.map (algebraMap A K))) := ⟨D.irreducible_map K⟩

/-- The field `L' = K[Y]/(f)`. -/
abbrev L : Type _ := AdjoinRoot (D.f.map (algebraMap A K))

/-- The generator `θ` (the class of `Y`) of `L'`. -/
abbrev θ : D.L K := AdjoinRoot.root _

/-- The ring `A' = A[θ] ⊆ L'`. -/
abbrev A' : Subalgebra A (D.L K) := Algebra.adjoin A {D.θ K}

instance : Module.IsTorsionFree A (D.L K) := .trans (R := K)

theorem aeval_θ : aeval (D.θ K) D.f = 0 := by
  rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_self]

theorem isIntegral_θ : IsIntegral A (D.θ K) := ⟨D.f, D.monic, D.aeval_θ K⟩

theorem minpoly_θ : minpoly A (D.θ K) = D.f := by
  refine map_injective (algebraMap A K) (IsFractionRing.injective A K) ?_
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K (D.isIntegral_θ K),
    AdjoinRoot.minpoly_root (D.monic.map _).ne_zero, (D.monic.map _).leadingCoeff, inv_one,
    C_1, mul_one]

/-- The `A`-basis `1, θ, …, θ^{d-1}` of `A'`. -/
def basis : Basis (Fin D.f.natDegree) A (D.A' K) :=
  (Algebra.adjoin.powerBasis' (D.isIntegral_θ K)).basis.reindex
    (finCongr (by rw [Algebra.adjoin.powerBasis'_dim, D.minpoly_θ K]))

theorem coe_basis (i : Fin D.f.natDegree) : (D.basis K i : D.L K) = D.θ K ^ (i : ℕ) := by
  simp only [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen,
    SubmonoidClass.coe_pow, finCongr_symm, finCongr_apply, Fin.val_cast]

/-- The `K`-basis `1, θ, …, θ^{d-1}` of `L'`. -/
def basisK : Basis (Fin D.f.natDegree) K (D.L K) :=
  (AdjoinRoot.powerBasis (D.monic.map (algebraMap A K)).ne_zero).basis.reindex
    (finCongr (by simp [D.monic.natDegree_map]))

theorem basisK_apply (i : Fin D.f.natDegree) : D.basisK K i = D.θ K ^ (i : ℕ) := by
  simp [basisK]

theorem basisK_eq_coe_basis (i : Fin D.f.natDegree) : D.basisK K i = D.basis K i := by
  rw [basisK_apply, coe_basis]

instance : Module.Free A (D.A' K) := .of_basis (D.basis K)

instance : Module.Finite A (D.A' K) := .of_basis (D.basis K)

instance : FiniteDimensional K (D.L K) := .of_basis (D.basisK K)

/-- The `K`-coordinates of an element of `A'` are its `A`-coordinates. -/
theorem basisK_repr_coe (z : D.A' K) (i : Fin D.f.natDegree) :
    (D.basisK K).repr z i = algebraMap A K ((D.basis K).repr z i) := by
  have h : (z : D.L K) = ∑ j, algebraMap A K ((D.basis K).repr z j) • D.basisK K j := by
    calc (z : D.L K) = ((∑ j, (D.basis K).repr z j • D.basis K j : D.A' K) : D.L K) := by
          rw [(D.basis K).sum_repr z]
      _ = _ := by
          simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, basisK_eq_coe_basis,
            algebraMap_smul]
  rw [h, Basis.repr_sum_self]

theorem trace_coe (z : D.A' K) :
    Algebra.trace K (D.L K) z = algebraMap A K (Algebra.trace A (D.A' K) z) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (D.basisK K), Algebra.trace_eq_matrix_trace (D.basis K),
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, basisK_eq_coe_basis]
  rw [← Subalgebra.coe_mul, basisK_repr_coe]

theorem discr_basisK :
    Algebra.discr K (D.basisK K) = algebraMap A K (Algebra.discr A (D.basis K)) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
    basisK_eq_coe_basis, basisK_eq_coe_basis, ← Subalgebra.coe_mul, trace_coe]

/-! ### Locality -/

/-- `𝔪 A'` is maximal: `A' / 𝔪 A' ≅ k[Y] / (f̄)`. -/
theorem isMaximal_map : ((maximalIdeal A).map (algebraMap A (D.A' K))).IsMaximal := by
  let e := minpoly.equivAdjoin (D.isIntegral_θ K)
  have hmax : ((maximalIdeal A).map (AdjoinRoot.of (minpoly A (D.θ K)))).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine MulEquiv.isField ?_ (AdjoinRoot.quotEquivQuotMap _ _).toMulEquiv
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient, D.minpoly_θ K]
    exact PrincipalIdealRing.isMaximal_of_irreducible D.irreducible_residue
  have : (maximalIdeal A).map (algebraMap A (D.A' K)) =
      ((maximalIdeal A).map (AdjoinRoot.of (minpoly A (D.θ K)))).map
        (e : AdjoinRoot (minpoly A (D.θ K)) →+* D.A' K) := by
    rw [Ideal.map_map]
    congr 1
    ext x
    simp [← AdjoinRoot.algebraMap_eq]
  rw [this]
  exact hmax.map_bijective _ e.bijective

instance : IsLocalRing (D.A' K) := by
  refine .of_unique_max_ideal ⟨_, D.isMaximal_map K, fun M hM ↦ ?_⟩
  have hc : M.under A = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  exact ((D.isMaximal_map K).eq_of_le hM.ne_top (Ideal.map_le_iff_le_comap.2 hc.ge)).symm

theorem maximalIdeal_eq :
    maximalIdeal (D.A' K) = (maximalIdeal A).map (algebraMap A (D.A' K)) :=
  (IsLocalRing.eq_maximalIdeal (D.isMaximal_map K)).symm

theorem isUnit_of_notMem {x : D.A' K} (hx : x ∉ (maximalIdeal A).map (algebraMap A (D.A' K))) :
    IsUnit x := by
  by_contra h
  exact hx (D.maximalIdeal_eq K ▸ (mem_maximalIdeal x).2 h)

/-- An element of `A'` with nonzero image in `A' / 𝔪 A'` is a unit. -/
theorem isUnit_of_mk_ne_zero {x : D.A' K}
    (hx : Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A (D.A' K))) x ≠ 0) : IsUnit x :=
  D.isUnit_of_notMem K fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.2 h)

/-- An element of `A'` one of whose coordinates is a unit of `A` is a unit. -/
theorem isUnit_of_repr_notMem {x : D.A' K} (i : Fin D.f.natDegree)
    (hx : (D.basis K).repr x i ∉ maximalIdeal A) : IsUnit x :=
  D.isUnit_of_notMem K fun h ↦ hx ((mem_map_algebraMap_iff_repr (D.basis K) _ x).1 h i)

/-! ### `n` residually distinct elements -/

/-- The elements `ε i = θ ^ i`, `i < n`. -/
def ε (i : Fin n) : D.A' K := D.basis K (Fin.castLE D.le_natDegree i)

theorem isUnit_ε_sub {i j : Fin n} (h : i ≠ j) : IsUnit (D.ε K i - D.ε K j) := by
  refine D.isUnit_of_repr_notMem K (Fin.castLE D.le_natDegree i) ?_
  have hij : Fin.castLE D.le_natDegree j ≠ Fin.castLE D.le_natDegree i :=
    fun h' ↦ h (Fin.castLE_injective _ h').symm
  simp only [ε, map_sub, Basis.repr_self, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' hij, sub_zero]
  exact fun h1 ↦ (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-! ### The `θ⁰`-coordinate and `A' ∩ K = A` -/

theorem finrank_eq : Module.finrank A (D.A' K) = D.f.natDegree := by
  rw [Module.finrank_eq_card_basis (D.basis K), Fintype.card_fin]

theorem basis_zero : D.basis K ⟨0, D.natDegree_pos⟩ = 1 :=
  Subtype.ext (by rw [coe_basis, pow_zero, OneMemClass.coe_one])

theorem basisK_zero : D.basisK K ⟨0, D.natDegree_pos⟩ = 1 := by
  rw [basisK_apply, pow_zero]

/-- The `θ⁰`-coordinate `A' → A`. -/
def π₀ : D.A' K →ₗ[A] A := (D.basis K).coord ⟨0, D.natDegree_pos⟩

/-- The `θ⁰`-coordinate `L' → K` (in the `K`-basis `1, θ, …, θ^{d-1}`). -/
def π₀K : D.L K →ₗ[K] K := (D.basisK K).coord ⟨0, D.natDegree_pos⟩

theorem π₀K_coe (z : D.A' K) : D.π₀K K z = algebraMap A K (D.π₀ K z) :=
  D.basisK_repr_coe K z _

theorem π₀_one : D.π₀ K 1 = 1 := by
  rw [π₀, Basis.coord_apply, ← D.basis_zero K, Basis.repr_self, Finsupp.single_eq_same]

theorem π₀K_algebraMap (x : K) : D.π₀K K (algebraMap K (D.L K) x) = x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, π₀K, Basis.coord_apply, ← D.basisK_zero K,
    Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- `A' ∩ K = A`. -/
theorem mem_range_of_algebraMap_mem {x : K} (hx : algebraMap K (D.L K) x ∈ D.A' K) :
    x ∈ (algebraMap A K).range :=
  ⟨D.π₀ K ⟨_, hx⟩, ((D.π₀K_coe K ⟨_, hx⟩).symm.trans (D.π₀K_algebraMap K x))⟩

/-! ### Completeness -/

/-- Completeness along a filtration passes from `A` to `A'` (whose maximal ideal is `𝔪 A'`). -/
theorem isLocalFiltComplete {Kf : ℕ → Ideal A} (hK : IsLocalFiltComplete A Kf) :
    IsLocalFiltComplete (D.A' K) fun m ↦ (Kf m).map (algebraMap A (D.A' K)) := by
  rw [IsLocalFiltComplete, D.maximalIdeal_eq K]
  exact hK.map_of_free

/-! ### The discriminant, separability, integral closedness -/

variable [Finite (ResidueField A)]

/-- The discriminant of `1, θ, …, θ^{d-1}` is a unit of `A`. -/
theorem isUnit_discr : IsUnit (Algebra.discr A (D.basis K)) := by
  have := D.isMaximal_map K
  have : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  let bq := IsLocalRing.basisQuotient (D.basis K)
  have : Module.Finite (A ⧸ maximalIdeal A)
      (D.A' K ⧸ (maximalIdeal A).map (algebraMap A (D.A' K))) := .of_basis bq
  have hne : Algebra.discr (A ⧸ maximalIdeal A) bq ≠ 0 := Algebra.discr_not_zero_of_basis _ bq
  have heq : Algebra.discr (A ⧸ maximalIdeal A) bq = Ideal.Quotient.mk _ (Algebra.discr A (D.basis K)) := by
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
    congr 1
    ext i j
    simp [bq, Algebra.traceMatrix_apply, Algebra.traceForm_apply, IsLocalRing.basisQuotient_apply,
      ← map_mul, Algebra.trace_quotient_mk]
  by_contra h
  exact hne (heq ▸ Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 h))

instance : Algebra.IsSeparable K (D.L K) := by
  by_contra h
  have h0 := Algebra.trace_eq_zero_of_not_isSeparable h
  have hz : Algebra.traceMatrix K (D.basisK K) = 0 := by
    ext i j
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0]
  have hd := D.discr_basisK K
  have : Nonempty (Fin D.f.natDegree) := ⟨⟨0, D.natDegree_pos⟩⟩
  rw [Algebra.discr_def, hz, Matrix.det_zero] at hd
  exact ((D.isUnit_discr K).map (algebraMap A K)).ne_zero hd.symm

/-- Every element of `L'` integral over `A` lies in `A'`. -/
theorem mem_of_isIntegral {z : D.L K} (hz : IsIntegral A z) : z ∈ D.A' K := by
  let B := AdjoinRoot.powerBasis (D.monic.map (algebraMap A K)).ne_zero
  have hB : B.gen = D.θ K := AdjoinRoot.powerBasis_gen _
  have hint : IsIntegral A B.gen := hB ▸ D.isIntegral_θ K
  have h := Algebra.discr_mul_isIntegral_mem_adjoin K hint hz
  have hdB : Algebra.discr K B.basis = Algebra.discr K (D.basisK K) := by
    rw [basisK, Basis.coe_reindex, Algebra.discr_reindex]
  obtain ⟨u, hu⟩ := D.isUnit_discr K
  rw [hB, hdB, D.discr_basisK, ← hu, algebraMap_smul] at h
  have := Subalgebra.smul_mem _ h (↑u⁻¹ : A)
  rwa [smul_smul, Units.inv_mul, one_smul] at this

instance : IsIntegralClosure (D.A' K) A (D.L K) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {z} := ⟨fun hz ↦ ⟨⟨z, D.mem_of_isIntegral K hz⟩, rfl⟩, by
    rintro ⟨y, rfl⟩
    exact (Algebra.IsIntegral.isIntegral y).map (IsScalarTower.toAlgHom A (D.A' K) (D.L K))⟩

instance : IsFractionRing (D.A' K) (D.L K) :=
  IsIntegralClosure.isFractionRing_of_finite_extension A K (D.L K) (D.A' K)

instance : IsIntegrallyClosed (D.A' K) :=
  (isIntegrallyClosed_iff (D.L K)).2 fun {x} hx ↦
    ⟨⟨x, D.mem_of_isIntegral K (isIntegral_trans x hx)⟩, rfl⟩

/-- `p1_of_isLocalFiltComplete` applies to `A'`. -/
theorem p1 {Kf : ℕ → Ideal A} (hK : IsLocalFiltComplete A Kf) {a : D.A' K} {b : D.L K}
    (hb : IsAlmostIntegral (D.A' K) b)
    (hab : algebraMap (D.A' K) (D.L K) a * b ∈ (algebraMap (D.A' K) (D.L K)).range) :
    algebraMap (D.A' K) (D.L K) a * b ^ 2 ∈ (algebraMap (D.A' K) (D.L K)).range :=
  p1_of_isLocalFiltComplete (D.isLocalFiltComplete K hK) hb hab

end ResidueFieldEnlargement

end DartLean

end
