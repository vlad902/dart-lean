module

public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Dimension.LocalAnnihilatorDomain

@[expose] public section

/-! # Light rules of the excellence family (T_100383–T_100391)

Shared lemmas for `T_100383` … `T_100391`:

* `isOpen_regularLocus_of_forall` — if every `R_p` is a regular local ring, `R` is J-1 (the
  regular locus is all of `Spec R`).  Feeds T_100384 (von Neumann regular), T_100387 (hereditary) and
  `T_596` (regular).
* `isField_localization_of_isVonNeumannRegular` — every `R_p` of a commutative von Neumann
  regular ring is a field.
* `isPrincipalIdealRing_of_isLocalRing_of_hereditary` — a commutative local ring all of whose
  ideals are projective is a principal ideal domain (no Noetherian hypothesis, no Kaplansky: the
  dual basis of a projective ideal of a commutative domain has trace `1`).
* `hereditary_localization` — every ideal of `R_p` is projective if every ideal of `R` is.
* `isOpen_of_krullDimLE_zero_of_finite_maximal` — a zero-dimensional ring with finitely many
  maximal ideals has a finite discrete spectrum, so every set of primes is open (T_100385).
* `isUniversallyCatenaryRing_of_krullDimLE_zero`, `isJapanese_of_krullDimLE_zero` — a
  zero-dimensional commutative ring is universally catenary and universally Japanese (T_100383):
  both reduce to finitely generated algebras over the residue fields `R ⧸ 𝔪`.
* `primeSpectrum_eq_bot_of_isLocalization_away` — in a Goldman domain `Frac R = R[u⁻¹]`, the
  only prime missing `u` is `0` (T_100389).
-/

namespace DartLean

universe u

namespace ExcellenceRulesBasic

open IsLocalRing

/-- A field (given as `IsField`) is a regular local ring. -/
theorem isRegularLocalRing_of_isField {K : Type*} [CommRing K] (h : IsField K) :
    IsRegularLocalRing K := by
  let := h.toField
  infer_instance

/-- **J-1 from a regular locus that is everything.** -/
theorem isOpen_regularLocus_of_forall (R : Type*) [CommRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p)) :
    IsOpen (regularLocus R) := by
  have : regularLocus R = Set.univ := Set.eq_univ_of_forall fun p => h p.asIdeal
  rw [this]
  exact isOpen_univ

/-- A regular ring is J-1: its regular locus is all of `Spec R`. -/
theorem isOpen_regularLocus_of_isRegularRing (R : Type*) [CommRing R] [IsRegularRing R] :
    IsOpen (regularLocus R) :=
  isOpen_regularLocus_of_forall R fun _ _ => inferInstance

/-- Every localization at a prime of a commutative von Neumann regular ring is a field: an
element `x/1` of the maximal ideal satisfies `x (1 - y x) = 0` with `1 - y x` a unit. -/
theorem isField_localization_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (h : ∀ x : R, ∃ y : R, x = x * y * x) (p : Ideal R) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  set S := Localization.AtPrime p
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro z hz
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
  have hx : algebraMap R S x ∈ maximalIdeal S := by
    rw [← IsLocalization.mk'_spec S x s]
    exact Ideal.mul_mem_right _ _ hz
  obtain ⟨y, hy⟩ := h x
  have hyx : algebraMap R S (y * x) ∈ maximalIdeal S := by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hx
  have hu : IsUnit (1 - algebraMap R S (y * x)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hyx
  have h0 : algebraMap R S x * (1 - algebraMap R S (y * x)) = 0 := by
    have := congrArg (algebraMap R S) hy
    rw [map_mul, map_mul] at this
    rw [map_mul, mul_sub, mul_one, ← mul_assoc, ← this, sub_self]
  have hx0 : algebraMap R S x = 0 := by
    simpa using (hu.mul_left_eq_zero).mp h0
  rw [Ideal.mem_bot, IsLocalization.mk'_eq_mul_mk'_one, hx0, zero_mul]

/-- **A commutative local ring in which every ideal is projective is a principal ideal domain.**

It is a domain by `isDomain_of_isLocalRing_of_hereditary`.  For a nonzero ideal `P` with dual
basis `σ : P → (P →₀ S)`, commutativity gives `p₀ σ(p)_q = p σ(p₀)_q`; summing `q ↦ σ(q)_q` over
the support of `σ(p₀)` for a fixed `p₀ ≠ 0` gives trace `1`, so some coordinate `σ(q)_q` is a
unit `c`, and then `p = (c⁻¹ σ(p)_q) q` for every `p ∈ P`. -/
theorem isPrincipal_of_isLocalRing_of_hereditary {S : Type*} [CommRing S] [IsLocalRing S]
    [IsDomain S] (P : Ideal S) (hproj : Module.Projective S P) : P.IsPrincipal := by
  by_cases hP : P = ⊥
  · subst hP; exact bot_isPrincipal
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp hproj
  have hsum : ∀ p : P, Finsupp.linearCombination S id (σ p) = p := fun p =>
    LinearMap.congr_fun hσ p
  -- commutativity: `p₀ • σ p = p • σ p₀`
  have hcomm : ∀ (p p₀ : P) (q : P), (p₀ : S) * σ p q = (p : S) * σ p₀ q := by
    intro p p₀ q
    have h1 : (p₀ : S) • p = (p : S) • p₀ := by
      ext; simp [mul_comm]
    have := congrArg (fun v => σ v q) h1
    simpa using this
  obtain ⟨p₀, hp₀mem, hp₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  set p₀' : P := ⟨p₀, hp₀mem⟩
  -- the trace `∑_{q ∈ supp σ p₀} σ(q)_q` is `1`
  have htrace : ∑ q ∈ (σ p₀').support, σ q q = 1 := by
    have h1 : (p₀ : S) * ∑ q ∈ (σ p₀').support, σ q q = (p₀ : S) * 1 := by
      rw [Finset.mul_sum, mul_one]
      have := hsum p₀'
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      have h2 := congrArg Subtype.val this
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, id_eq, smul_eq_mul]
        at h2
      refine Eq.trans ?_ h2
      exact Finset.sum_congr rfl fun q _ => (hcomm q p₀' q).trans (mul_comm _ _)
    exact mul_left_cancel₀ hp₀ h1
  have hunit : ∃ q : P, IsUnit (σ q q) := by
    by_contra hne
    push Not at hne
    have hmem : ∑ q ∈ (σ p₀').support, σ q q ∈ maximalIdeal S :=
      Ideal.sum_mem _ fun q _ => (IsLocalRing.mem_maximalIdeal _).mpr (hne q)
    rw [htrace] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem isUnit_one
  obtain ⟨q, c, hc⟩ := hunit
  refine ⟨⟨q, ?_⟩⟩
  apply le_antisymm
  · intro p hp
    rw [Submodule.mem_span_singleton]
    refine ⟨(c⁻¹ : Sˣ) * σ ⟨p, hp⟩ q, ?_⟩
    have := hcomm ⟨p, hp⟩ q q
    rw [← hc] at this
    rw [smul_eq_mul, mul_assoc, mul_comm _ (q : S), this, ← mul_assoc, mul_comm _ (p : S),
      mul_assoc, Units.inv_mul, mul_one]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact q.property

/-- A commutative local ring all of whose ideals are projective is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_isLocalRing_of_hereditary {S : Type*} [CommRing S]
    [IsLocalRing S] (h : ∀ I : Ideal S, Module.Projective S I) :
    IsDomain S ∧ IsPrincipalIdealRing S := by
  have hdom : IsDomain S := isDomain_of_isLocalRing_of_hereditary h
  exact ⟨hdom, ⟨fun I => isPrincipal_of_isLocalRing_of_hereditary I (h I)⟩⟩

/-- **Hereditary localizes**: if every ideal of `R` is projective, so is every ideal of `R_p`.
An ideal `J` of `R_p` is the localization of its contraction, and projectivity base-changes. -/
theorem hereditary_localization {R : Type*} [CommRing R]
    (h : ∀ I : Ideal R, Module.Projective R I) (p : Ideal R) [p.IsPrime]
    (J : Ideal (Localization.AtPrime p)) :
    Module.Projective (Localization.AtPrime p) J := by
  set S := Localization.AtPrime p
  let f : R →ₗ[R] S := Algebra.linearMap R S
  let I : Ideal R := Submodule.comap f (J.restrictScalars R)
  have hJ : Submodule.localized' S p.primeCompl f I = J :=
    (Submodule.localized'gi S p.primeCompl f).l_u_eq J
  have : Module.Projective R I := h I
  have hproj : Module.Projective S (Submodule.localized' S p.primeCompl f I) :=
    Module.projective_of_isLocalizedModule p.primeCompl (I.toLocalized' S p.primeCompl f)
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hJ)

/-- **A commutative hereditary ring has every `R_p` a field or a DVR**, so its regular locus is
all of `Spec R`: it is J-1. -/
theorem isOpen_regularLocus_of_hereditary (R : Type*) [CommRing R]
    (h : ∀ I : Ideal R, Module.Projective R I) : IsOpen (regularLocus R) := by
  refine isOpen_regularLocus_of_forall R fun p _ => ?_
  obtain ⟨hdom, hpid⟩ := isPrincipalIdealRing_of_isLocalRing_of_hereditary
    (hereditary_localization h p)
  infer_instance

/-- **A zero-dimensional ring with finitely many maximal ideals has a discrete spectrum**: every
prime is maximal, so `Spec R` is finite and T₁, hence discrete. -/
theorem discreteTopology_of_krullDimLE_zero_of_finite_maximal (R : Type*) [CommRing R]
    [Ring.KrullDimLE 0 R] (hfin : {I : Ideal R | I.IsMaximal}.Finite) :
    DiscreteTopology (PrimeSpectrum R) := by
  have : T1Space (PrimeSpectrum R) :=
    ⟨fun x => (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr inferInstance⟩
  have : Finite {I : Ideal R | I.IsMaximal} := hfin.to_subtype
  have : Finite (PrimeSpectrum R) :=
    Finite.of_injective (fun x : PrimeSpectrum R => (⟨x.asIdeal, (inferInstance : x.asIdeal.IsMaximal)⟩ :
      {I : Ideal R | I.IsMaximal})) fun x y hxy => PrimeSpectrum.ext (congrArg Subtype.val hxy)
  infer_instance

/-- A zero-dimensional ring with finitely many maximal ideals is J-1. -/
theorem isOpen_regularLocus_of_krullDimLE_zero_of_finite_maximal (R : Type*) [CommRing R]
    [Ring.KrullDimLE 0 R] (hfin : {I : Ideal R | I.IsMaximal}.Finite) :
    IsOpen (regularLocus R) :=
  have := discreteTopology_of_krullDimLE_zero_of_finite_maximal R hfin
  isOpen_discrete _

/-- A commutative π-regular ring is zero-dimensional (the `Ring.KrullDimLE 0` form of `T_548`,
which needs no nontriviality). -/
theorem krullDimLE_zero_of_piRegular {R : Type*} [CommRing R]
    (hpi : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n) :
    Ring.KrullDimLE 0 R := by
  refine Ring.KrullDimLE.mk₀ fun P hP => ?_
  have hdom : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  refine Ideal.Quotient.maximal_of_isField _ ⟨exists_pair_ne _, mul_comm, ?_⟩
  rintro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x, n, hn, heq⟩ := hpi r
  have heq' : (Ideal.Quotient.mk P r) ^ n * Ideal.Quotient.mk P x *
      (Ideal.Quotient.mk P r) ^ n = (Ideal.Quotient.mk P r) ^ n := by
    have := congrArg (Ideal.Quotient.mk P) heq
    simpa using this
  have hbne : (Ideal.Quotient.mk P r) ^ n ≠ 0 := pow_ne_zero n ha
  have hcancel : Ideal.Quotient.mk P x * (Ideal.Quotient.mk P r) ^ n = 1 := by
    apply mul_left_cancel₀ hbne
    rw [mul_one, ← mul_assoc]
    exact heq'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Ideal.Quotient.mk P x * (Ideal.Quotient.mk P r) ^ m, ?_⟩
  rw [pow_succ, ← mul_assoc] at hcancel
  rw [mul_comm]
  exact hcancel

/-- **A zero-dimensional commutative ring is universally catenary.**

For a finitely generated `R`-algebra `A` and a prime `Q` of `A`, every prime `P ≤ Q` contracts
to the same maximal ideal `𝔪 = Q ∩ R` (`P ∩ R ⊆ 𝔪` and `P ∩ R` is maximal), so the down-set of
`Q` lies in the upward-closed set `V(𝔪A) ≅ Spec (A ⧸ 𝔪A)`, and `A ⧸ 𝔪A` is a finitely generated
algebra over the field `R ⧸ 𝔪`, hence catenary (`isCatenaryOrder_of_finiteType_field`, Matsumura
Theorem 17.9).  Catenarity is local on down-sets (`isCatenaryOrder_of_forall_Iic`). -/
theorem isUniversallyCatenaryRing_of_krullDimLE_zero (R : Type u) [CommRing R]
    [Ring.KrullDimLE 0 R] : IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  refine isCatenaryOrder_of_forall_Iic fun Q => ?_
  let 𝔪 : Ideal R := Q.asIdeal.comap (algebraMap R A)
  have h𝔪 : 𝔪.IsMaximal := Ideal.isMaximal_of_isPrime 𝔪
  let I : Ideal A := 𝔪.map (algebraMap R A)
  refine ⟨PrimeSpectrum.zeroLocus (I : Set A), ?_, ?_, ?_⟩
  · intro P hP
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
    have hle : P.asIdeal.comap (algebraMap R A) ≤ 𝔪 := Ideal.comap_mono hP
    have hmax : (P.asIdeal.comap (algebraMap R A)).IsMaximal := Ideal.isMaximal_of_isPrime _
    exact (hmax.eq_of_le h𝔪.ne_top hle).symm.le
  · refine ⟨fun x hx y _ z hz => ?_⟩
    simp only [PrimeSpectrum.mem_zeroLocus] at hx ⊢
    exact hx.trans hz.1
  · let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have hftR : Algebra.FiniteType R (A ⧸ I) := hft.trans inferInstance
    have hft' : Algebra.FiniteType (R ⧸ 𝔪) (A ⧸ I) :=
      Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ 𝔪) (A ⧸ I)
    exact IsCatenaryOrder.of_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus
      (isCatenaryOrder_of_finiteType_field (K := R ⧸ 𝔪) (A ⧸ I) hft')

/-- **A zero-dimensional commutative ring is universally Japanese.**  A finitely generated
`R`-algebra `A` which is a domain has prime, hence maximal, kernel `𝔪 = ker (R → A)`, so `A` is a
finitely generated domain over the field `R ⧸ 𝔪`, which is N-2 (fields are G-rings and J-2,
`universallyJapanese_of_isGrothendieckRing_of_isJ2`; Nagata, EGA IV₂ (7.7.2)). -/
theorem isJapanese_of_krullDimLE_zero (R : Type u) [CommRing R] [Ring.KrullDimLE 0 R]
    (A : Type u) [CommRing A] [Algebra R A] (hft : Algebra.FiniteType R A) [IsDomain A] :
    P138.IsJapanese A := by
  let 𝔪 : Ideal R := RingHom.ker (algebraMap R A)
  have : 𝔪.IsPrime := RingHom.ker_isPrime _
  have : 𝔪.IsMaximal := Ideal.isMaximal_of_isPrime 𝔪
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra (R ⧸ 𝔪) A :=
    (Ideal.Quotient.lift 𝔪 (algebraMap R A) fun a ha => (RingHom.mem_ker).mp ha).toAlgebra
  have : IsScalarTower R (R ⧸ 𝔪) A := IsScalarTower.of_algebraMap_eq fun r => rfl
  have hft' : Algebra.FiniteType (R ⧸ 𝔪) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ 𝔪) A
  exact universallyJapanese_of_isGrothendieckRing_of_isJ2 (isGrothendieckRing_of_field (R ⧸ 𝔪))
    (isJ2_of_field (R ⧸ 𝔪)) A hft' inferInstance

/-- **Goldman domains: the only prime missing `u` is `0`.**  If `Frac R = R[u⁻¹]` and `u ∉ q`,
then `q` extends to a prime of the field `Frac R`, which is `0`, and contracts back to `q`. -/
theorem eq_bot_of_isLocalization_away {R : Type*} [CommRing R] [IsDomain R] {u : R}
    [IsLocalization.Away u (FractionRing R)] (q : Ideal R) [q.IsPrime] (hu : u ∉ q) :
    q = ⊥ := by
  have hdisj : Disjoint (Submonoid.powers u : Set R) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hu (Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers u)
    (FractionRing R) (I := q) inferInstance hdisj
  have hprime : (q.map (algebraMap R (FractionRing R))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) (FractionRing R) q
      inferInstance hdisj
  have hbot : q.map (algebraMap R (FractionRing R)) = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right hprime.ne_top
  rw [← hcomap, hbot]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))

/-- The localization of a domain at the zero ideal is a field, hence a regular local ring. -/
theorem isRegularLocalRing_localization_bot (R : Type*) [CommRing R] [IsDomain R] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R)) := by
  refine isRegularLocalRing_of_isField ?_
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_bot]

/-- **A Goldman domain is J-0**: `D(u) = {0}` is a nonempty open subset of the regular locus. -/
theorem J0_of_isLocalization_away {R : Type*} [CommRing R] [IsDomain R] {u : R} (hu0 : u ≠ 0)
    [IsLocalization.Away u (FractionRing R)] :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R := by
  refine ⟨PrimeSpectrum.basicOpen u, (PrimeSpectrum.basicOpen u).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [PrimeSpectrum.mem_basicOpen] using hu0⟩, ?_⟩
  intro q hq
  have hq0 : q.asIdeal = ⊥ := eq_bot_of_isLocalization_away q.asIdeal hq
  change IsRegularLocalRing (Localization.AtPrime q.asIdeal)
  obtain ⟨q, hqp⟩ := q
  simp only at hq0
  subst hq0
  exact isRegularLocalRing_localization_bot R

end ExcellenceRulesBasic

end DartLean
