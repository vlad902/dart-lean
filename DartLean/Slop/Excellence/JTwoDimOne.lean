module

public import DartLean.Slop.Excellence.CompleteLocalJ2
public import DartLean.Slop.Excellence.DimensionLEOneLocalJ0
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

universe u

namespace DartLean

/-! # Nagata's criterion in the "finite models" form, and J-2 in dimension `≤ 1`

This file runs Nagata's criterion in the "finite models" form
(`DartLean.isJ0_of_finiteType_of_hasFiniteJ0Models_domain`, in
`DartLean/Slop/Excellence/CompleteLocalJ2.lean`; Stacks
[07PC](https://stacks.math.columbia.edu/tag/07PC), `(4) ⟹ (2) ⟹ (1)`) for
the two one-dimensional classes of Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)
(= More on Algebra, Prop. 15.49.7):

* (4): **a Noetherian ring with finite spectrum is J-2** (`isJ2_of_finite_primeSpectrum`), hence
  a Noetherian *semilocal* ring of dimension `≤ 1` is J-2
  (`isJ2_of_krullDimLE_one_of_finite_isMaximal`).  Stacks states only the local case; the proof
  there ("the spectrum of a finite extension is finite") works verbatim for finite `Spec R`.
  Noetherian with finite spectrum is in fact *equivalent* to Noetherian semilocal of dimension
  `≤ 1` (a Noetherian domain of dimension `≥ 2` has infinitely many height-one primes, by Krull's
  principal ideal theorem and prime avoidance); only the direction used is formalized here.
* (5): **a Noetherian ring of dimension `≤ 1` all of whose quotient domains are N-2 is J-2**
  (`isJ2_of_krullDimLE_one_of_forall_isJapanese`), in particular a Nagata ring of dimension
  `≤ 1` (`isJ2_of_krullDimLE_one_of_universallyJapanese`).  This is Matsumura, *Commutative
  Algebra*, 2nd ed. (1980), (32.B) Remark 32.1.
-/

section CriterionRing

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Stacks [07PC](https://stacks.math.columbia.edu/tag/07PC), `(4) ⟹ (1)`** (with condition (4)
asked for all finite extensions): a Noetherian ring `R` such that every `R ⧸ 𝔭` has
`HasFiniteJ0Models` is J-2. -/
@[stacks 07PC "(4) ⟹ (1), with (4) asked for every finite extension of `κ(𝔭)`"]
theorem isJ2_of_forall_hasFiniteJ0Models
    (h : ∀ (p : Ideal R) [p.IsPrime], HasFiniteJ0Models (R ⧸ p)) : IsJ2 R := by
  refine isJ2_of_forall_finiteType_domain_isJ0 fun S _ _ hft _ ↦ ?_
  classical
  set p : Ideal R := RingHom.ker (algebraMap R S) with hp
  have hpp : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra (R ⧸ p) S :=
    (Ideal.Quotient.lift p (algebraMap R S) fun _ ha ↦ ha).toAlgebra
  have htow : IsScalarTower R (R ⧸ p) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType (R ⧸ p) S := Algebra.FiniteType.of_restrictScalars_finiteType R _ S
  have hinj : Function.Injective (algebraMap (R ⧸ p) S) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    change RingHom.ker (Ideal.Quotient.lift p (algebraMap R S) _) = ⊥
    rw [Ideal.ker_quotient_lift, ← hp, Ideal.map_quotient_self]
  exact isJ0_of_finiteType_of_hasFiniteJ0Models_domain (R ⧸ p) S (h p) hinj

end CriterionRing

section FiniteSpectrum

/-- A quasi-finite algebra over a ring with finite spectrum has finite spectrum: `Spec B → Spec A`
has finite fibres (`Algebra.QuasiFinite.finite_primesOver`). -/
theorem finite_primeSpectrum_of_quasiFinite (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.QuasiFinite A B] [Finite (PrimeSpectrum A)] : Finite (PrimeSpectrum B) := by
  set f : PrimeSpectrum B → PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B)
  have hfib : ∀ p : PrimeSpectrum A, (f ⁻¹' {p}).Finite := by
    intro p
    refine ((Algebra.QuasiFinite.finite_primesOver (S := B) p.asIdeal).preimage
      (fun x _ y _ hxy ↦ PrimeSpectrum.ext hxy)).subset ?_
    intro q hq
    have hq' : PrimeSpectrum.comap (algebraMap A B) q = p := hq
    exact ⟨q.isPrime, ⟨(congrArg PrimeSpectrum.asIdeal hq').symm⟩⟩
  have := (Set.toFinite (Set.univ : Set (PrimeSpectrum A))).preimage' (f := f)
    (fun p _ ↦ hfib p)
  exact Set.finite_univ_iff.mp (by simpa using this)

/-- **A domain with finite spectrum is J-0**: the generic point is open (its complement is the
finite union of the closed sets `V(𝔮)`, `𝔮 ≠ 0`) and regular (`A_(0)` is a field). -/
theorem isJ0_of_finite_primeSpectrum (A : Type u) [CommRing A] [IsDomain A]
    [Finite (PrimeSpectrum A)] : IsJ0 A := by
  let g : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨{g}, ?_, Set.singleton_nonempty g, ?_⟩
  · have hc : ({g}ᶜ : Set (PrimeSpectrum A)) =
        ⋃ q ∈ ({g}ᶜ : Set (PrimeSpectrum A)), PrimeSpectrum.zeroLocus q.asIdeal := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion,
        PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]
      refine ⟨fun hy ↦ ⟨y, hy, le_rfl⟩, ?_⟩
      rintro ⟨q, hq, hqy⟩ rfl
      exact hq (PrimeSpectrum.ext (le_bot_iff.mp hqy))
    rw [← isClosed_compl_iff, hc]
    exact (Set.toFinite _).isClosed_biUnion fun q _ ↦ PrimeSpectrum.isClosed_zeroLocus _
  · rintro q rfl
    exact isRegularLocalRing_atPrime_bot A

/-- Over any domain `A`, a finite extension `K'` of `Frac A` contains a module-finite
`A`-subalgebra with fraction field `K'`: the `A`-algebra generated by a `Frac A`-basis of `K'`
consisting of elements integral over `A` (`FiniteDimensional.exists_is_basis_integral`). -/
theorem exists_subalgebra_finite_isFractionRing (A : Type u) [CommRing A] [IsDomain A]
    (K' : Type u) [Field K'] [Algebra (FractionRing A) K'] [Algebra A K']
    [IsScalarTower A (FractionRing A) K'] [Module.Finite (FractionRing A) K'] :
    ∃ R' : Subalgebra A K', Module.Finite A R' ∧ IsFractionRing R' K' := by
  classical
  set K := FractionRing A
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K K'
  set R' := Algebra.adjoin A (Set.range b)
  have hfin : Module.Finite A R' :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b)
      (by rintro _ ⟨i, rfl⟩; exact hb i)
  have hinjAK' : Function.Injective (algebraMap A K') := by
    rw [IsScalarTower.algebraMap_eq A K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective A K)
  refine ⟨R', hfin, isFractionRing_of_forall_exists Subtype.val_injective fun x ↦ ?_⟩
  -- every `x ∈ K'` has an `A`-multiple in `R'`
  have key : ∃ a : R', ∃ d : A, d ≠ 0 ∧ x * algebraMap A K' d = (a : K') := by
    have hx : x ∈ Submodule.span K (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨⟨y, Algebra.subset_adjoin hy⟩, 1, one_ne_zero, by simp⟩
    | zero => exact ⟨0, 1, one_ne_zero, by simp⟩
    | add y z _ _ hy hz =>
        obtain ⟨a₁, d₁, hd₁, h₁⟩ := hy
        obtain ⟨a₂, d₂, hd₂, h₂⟩ := hz
        refine ⟨a₁ * algebraMap A R' d₂ + a₂ * algebraMap A R' d₁, d₁ * d₂,
          mul_ne_zero hd₁ hd₂, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul,
          ← h₁, ← h₂]
        ring
    | smul c y _ hy =>
        obtain ⟨a, d, hd, h⟩ := hy
        obtain ⟨n, m, hm, hnm⟩ := IsFractionRing.div_surjective (A := A) (K := K) c
        have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
        have hmK : algebraMap A K m ≠ 0 := fun h0 ↦ hm0 (IsFractionRing.to_map_eq_zero_iff.mp h0)
        refine ⟨algebraMap A R' n * a, m * d, mul_ne_zero hm0 hd, ?_⟩
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, ← h,
          Algebra.smul_def, IsScalarTower.algebraMap_apply A K K', ← hnm]
        have hc : algebraMap K K' (algebraMap A K n / algebraMap A K m) *
            algebraMap K K' (algebraMap A K m) = algebraMap K K' (algebraMap A K n) := by
          rw [← map_mul, div_mul_cancel₀ _ hmK]
        linear_combination (y * algebraMap K K' (algebraMap A K d)) * hc
  obtain ⟨a, d, hd, h⟩ := key
  refine ⟨a, algebraMap A R' d, fun h0 ↦ hd (hinjAK' ?_), h⟩
  simpa using congrArg Subtype.val h0

/-- A domain with finite spectrum has `HasFiniteJ0Models`: the module-finite model `R'` of
`exists_subalgebra_finite_isFractionRing` again has finite spectrum, hence is J-0. -/
theorem hasFiniteJ0Models_of_finite_primeSpectrum (A : Type u) [CommRing A] [IsDomain A]
    [Finite (PrimeSpectrum A)] : HasFiniteJ0Models A := by
  intro K' _ _ _ _ hfin
  obtain ⟨R', hR'fin, hfrac⟩ := exists_subalgebra_finite_isFractionRing A K'
  have : Finite (PrimeSpectrum R') := finite_primeSpectrum_of_quasiFinite A R'
  exact ⟨R', hR'fin, hfrac, isJ0_of_finite_primeSpectrum R'⟩

/-- **Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(4), generalized: a Noetherian ring
with finite spectrum is J-2.**  Stacks states it for Noetherian local rings of dimension `1`; its
proof only uses that finite algebras have finite spectrum.  Every `R ⧸ 𝔭` again has finite
spectrum, so `isJ2_of_forall_hasFiniteJ0Models` applies. -/
@[stacks 07PJ "(4), generalized from local of dimension 1 to finite spectrum"]
theorem isJ2_of_finite_primeSpectrum (R : Type u) [CommRing R] [IsNoetherianRing R]
    [Finite (PrimeSpectrum R)] : IsJ2 R :=
  isJ2_of_forall_hasFiniteJ0Models fun p _ ↦
    have : Finite (PrimeSpectrum (R ⧸ p)) := finite_primeSpectrum_of_quasiFinite R (R ⧸ p)
    hasFiniteJ0Models_of_finite_primeSpectrum (R ⧸ p)

/-- A Noetherian ring of dimension `≤ 1` with finitely many maximal ideals has finite spectrum:
every prime is minimal or maximal (`Ring.krullDimLE_one_iff`), and a Noetherian ring has finitely
many minimal primes. -/
theorem finite_primeSpectrum_of_krullDimLE_one (R : Type u) [CommRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] (h : {I : Ideal R | I.IsMaximal}.Finite) :
    Finite (PrimeSpectrum R) := by
  have hfin := (minimalPrimes.finite_of_isNoetherianRing R).union h
  have : Finite ↥(minimalPrimes R ∪ {I : Ideal R | I.IsMaximal}) := hfin.to_subtype
  refine Finite.of_injective
    (fun q : PrimeSpectrum R ↦
      (⟨q.asIdeal, Ring.krullDimLE_one_iff.mp ‹_› q.asIdeal q.isPrime⟩ :
        ↥(minimalPrimes R ∪ {I : Ideal R | I.IsMaximal}))) ?_
  intro x y hxy
  exact PrimeSpectrum.ext (congrArg Subtype.val hxy)

/-- **A Noetherian semilocal ring of dimension `≤ 1` is J-2** (Stacks
[07PJ](https://stacks.math.columbia.edu/tag/07PJ)(4), strengthened from local to semilocal and
from dimension `1` to dimension `≤ 1`). -/
@[stacks 07PJ "(4), generalized from local to semilocal"]
theorem isJ2_of_krullDimLE_one_of_finite_isMaximal (R : Type u) [CommRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] (h : {I : Ideal R | I.IsMaximal}.Finite) : IsJ2 R :=
  have := finite_primeSpectrum_of_krullDimLE_one R h
  isJ2_of_finite_primeSpectrum R

end FiniteSpectrum

section Nagata

/-- A one-dimensional Noetherian **N-2** domain has `HasFiniteJ0Models`: the integral closure `R'`
of `A` in a finite extension `K'` of `Frac A` is module-finite (N-2), Noetherian, integrally closed
and of dimension `≤ 1`, i.e. a Dedekind domain, hence regular and J-0. -/
theorem hasFiniteJ0Models_of_isJapanese (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A] (hJ : P138.IsJapanese A) :
    HasFiniteJ0Models A := by
  intro K' _ _ _ _ hfin
  set R' := integralClosure A K'
  have hR'fin : Module.Finite A R' := hJ K' hfin
  have : FiniteDimensional (FractionRing A) K' := hfin
  have hfrac : IsFractionRing R' K' :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := FractionRing A) (L := K')
  have : IsNoetherianRing R' := IsNoetherianRing.of_finite A R'
  have : IsIntegrallyClosed R' :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  have : IsDedekindDomain R' := {}
  exact ⟨R', hR'fin, hfrac, isJ0_of_isRegularRing R'⟩

/-- A domain of Krull dimension `≤ 1` satisfies `Ring.DimensionLEOne`. -/
theorem dimensionLEOne_of_krullDimLE_one (A : Type*) [CommRing A] [IsDomain A]
    [Ring.KrullDimLE 1 A] : Ring.DimensionLEOne A :=
  ⟨fun hne hp ↦ hp.isMaximal_of_ne_bot hne⟩

/-- **Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(5) / Matsumura, *Commutative
Algebra*, 2nd ed. (1980), (32.B) Remark 32.1**, in the "Nagata = Noetherian and every quotient
domain is N-2" form: a Noetherian ring of dimension `≤ 1` all of whose quotients `R ⧸ 𝔭` are
N-2 is J-2. -/
@[stacks 07PJ "(5)"]
theorem isJ2_of_krullDimLE_one_of_forall_isJapanese (R : Type u) [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (hN : ∀ (p : Ideal R) [p.IsPrime], P138.IsJapanese (R ⧸ p)) : IsJ2 R :=
  isJ2_of_forall_hasFiniteJ0Models fun p _ ↦
    have : Ring.KrullDimLE 1 (R ⧸ p) := Ring.krullDimLE_iff.mpr
      ((ringKrullDim_quotient_le p).trans (Ring.krullDimLE_iff.mp ‹_›))
    have := dimensionLEOne_of_krullDimLE_one (R ⧸ p)
    hasFiniteJ0Models_of_isJapanese (R ⧸ p) (hN p)

/-- **A Nagata ring of dimension `≤ 1` is J-2** (Stacks
[07PJ](https://stacks.math.columbia.edu/tag/07PJ)(5)), with "Nagata" in DaRT's `PROP_000140`
form: Noetherian and universally Japanese (`P_139`). -/
@[stacks 07PJ "(5)"]
theorem isJ2_of_krullDimLE_one_of_universallyJapanese (R : Type u) [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (hN : ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A) : IsJ2 R :=
  isJ2_of_krullDimLE_one_of_forall_isJapanese R fun p _ ↦
    hN (R ⧸ p) (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)
      (Ideal.Quotient.isDomain p)

end Nagata

end DartLean
