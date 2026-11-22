module

public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria
public import DartLean.Slop.Excellence.FieldExcellent

@[expose] public section

universe u

namespace DartLean

/-! # Finite J-0 models for domains essentially of finite type away from one element

`EssFTJ0.hasFiniteJ0Models_of_essFTAway`: let `D` be a Noetherian domain over a field `k` and
`x ∈ D` nonzero such that `D[1/x]` is a localization of a finite-type `k`-subalgebra (in the form
`EssFTAway`: every `d` satisfies `d·u = c` with `c, u ∈ k[G]`, `G` finite, `u = xᵐ·(unit)`).
Then `D` has finite J-0 models (`HasFiniteJ0Models`, Stacks 07PC (4)): for a finite extension
`K'` of `Frac D` any module-finite model `R' ⊆ K'` has `R'[1/x]` again essentially of finite type
over `k`, hence J-0 (finite-type `k`-domains are J-2, `isJ2_of_finiteType_field`; J-0 passes to
localizations), hence `R'` is J-0 (`isJ0_of_isJ0_away`).

General lemmas: `mem_regularLocus_iff_comap` (regular points of a localization),
`isJ0_of_finiteType_domain`, `isJ0_of_isLocalization`, `isJ0_of_isJ0_away`,
`EssFTAway.map` (transport along surjections). -/

namespace EssFTJ0

open PrimeSpectrum

/-- Regular points of a localization are the regular points of the base lying under them. -/
theorem mem_regularLocus_iff_comap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (Q : PrimeSpectrum S) :
    Q ∈ regularLocus S ↔ PrimeSpectrum.comap (algebraMap R S) Q ∈ regularLocus R := by
  change IsRegularLocalRing (Localization.AtPrime Q.asIdeal) ↔
    IsRegularLocalRing (Localization.AtPrime (Q.asIdeal.comap (algebraMap R S)))
  have hloc : IsLocalization (Q.asIdeal.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime Q.asIdeal) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ Q.asIdeal
  have e := (IsLocalization.algEquiv (Q.asIdeal.comap (algebraMap R S)).primeCompl
    (Localization.AtPrime (Q.asIdeal.comap (algebraMap R S)))
    (Localization.AtPrime Q.asIdeal)).toRingEquiv
  exact ⟨fun _ => .of_ringEquiv e.symm, fun _ => .of_ringEquiv e⟩

/-- A finite-type domain over a field is J-0. -/
theorem isJ0_of_finiteType_domain (k : Type u) [Field k] (C : Type u) [CommRing C] [IsDomain C]
    [Algebra k C] (hft : Algebra.FiniteType k C) : IsJ0 C := by
  have hJ := isJ2_of_finiteType_field C hft C inferInstance
  exact ⟨regularLocus C, isClosed_compl_iff.mp hJ, ⟨_, FiniteJ0Models.bot_mem_regularLocus C⟩,
    subset_rfl⟩

/-- J-0 passes to localizations of domains. -/
theorem isJ0_of_isLocalization {C B : Type u} [CommRing C] [IsDomain C] [CommRing B] [IsDomain B]
    [Algebra C B] (M : Submonoid C) [IsLocalization M B] (hM : M ≤ nonZeroDivisors C)
    (h : IsJ0 C) : IsJ0 B := by
  obtain ⟨f, hf0, hsub⟩ := exists_ne_zero_basicOpen_subset_regularLocus h
  have hf0' : algebraMap C B f ≠ 0 := fun h0 =>
    hf0 (IsLocalization.injective B hM (by rw [h0, map_zero]))
  refine ⟨(basicOpen (algebraMap C B f) : Set (PrimeSpectrum B)), (basicOpen _).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [mem_basicOpen] using hf0'⟩, fun Q hQ => ?_⟩
  rw [mem_regularLocus_iff_comap M]
  exact hsub ((mem_basicOpen _ _).mpr fun hm => (mem_basicOpen _ _).mp hQ hm)

/-- J-0 descends from `R[1/x]` to the domain `R`. -/
theorem isJ0_of_isJ0_away {R : Type u} [CommRing R] [IsDomain R] (x : R) (hx : x ≠ 0)
    (h : IsJ0 (Localization.Away x)) : IsJ0 R := by
  obtain ⟨g, hg0, hsub⟩ := exists_ne_zero_basicOpen_subset_regularLocus h
  obtain ⟨⟨g', ⟨_, n, rfl⟩⟩, hg⟩ := IsLocalization.surj (Submonoid.powers x) g
  simp only at hg
  have hg'0 : g' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    have hu := IsLocalization.map_units (Localization.Away x)
      (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)
    exact hg0 ((hu.mul_left_eq_zero).mp hg)
  refine ⟨(basicOpen (x * g') : Set (PrimeSpectrum R)), (basicOpen _).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [mem_basicOpen] using mul_ne_zero hx hg'0⟩, fun q hq => ?_⟩
  have hq' : x * g' ∉ q.asIdeal := hq
  have hxq : x ∉ q.asIdeal := fun h => hq' (Ideal.mul_mem_right _ _ h)
  have hdisj : Disjoint (Submonoid.powers x : Set R) q.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hxq (q.isPrime.mem_of_pow_mem m hm)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x)
    (Localization.Away x) q.asIdeal q.isPrime hdisj
  have hcomap : (q.asIdeal.map (algebraMap R (Localization.Away x))).comap
      (algebraMap R (Localization.Away x)) = q.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) (Localization.Away x) q.isPrime hdisj
  let Q : PrimeSpectrum (Localization.Away x) := ⟨_, hQ⟩
  have hQq : PrimeSpectrum.comap (algebraMap R (Localization.Away x)) Q = q :=
    PrimeSpectrum.ext hcomap
  rw [← hQq, ← mem_regularLocus_iff_comap (Submonoid.powers x)]
  refine hsub ((mem_basicOpen _ _).mpr fun hgQ => hq' (Ideal.mul_mem_left _ _ ?_))
  have : algebraMap R (Localization.Away x) g' ∈ Q.asIdeal := by
    rw [← hg]; exact Ideal.mul_mem_right _ _ hgQ
  rw [← hcomap]
  exact this

/-- `D[1/x]` is essentially of finite type over `k`: every `d ∈ D` has `d·u = c` with
`c, u ∈ k[G]` (`G` finite) and `u = xᵐ·v`, `v` a unit. -/
def EssFTAway (k : Type u) [Field k] {D : Type u} [CommRing D] [Algebra k D] (G : Set D)
    (x : D) : Prop :=
  G.Finite ∧ ∀ d : D, ∃ c ∈ Algebra.adjoin k G, ∃ u ∈ Algebra.adjoin k G, ∃ m : ℕ, ∃ v : D,
    IsUnit v ∧ u = x ^ m * v ∧ d * u = c

/-- `EssFTAway` passes to quotients (surjective `k`-algebra maps). -/
theorem EssFTAway.map {k : Type u} [Field k] {D D' : Type u} [CommRing D] [CommRing D']
    [Algebra k D] [Algebra k D'] {G : Set D} {x : D} (h : EssFTAway k G x) (φ : D →ₐ[k] D')
    (hφ : Function.Surjective φ) : EssFTAway k (φ '' G) (φ x) := by
  refine ⟨h.1.image _, fun d' => ?_⟩
  obtain ⟨d, rfl⟩ := hφ d'
  obtain ⟨c, hc, u, hu, m, v, hv, rfl, hdu⟩ := h.2 d
  have hmap : ∀ a ∈ Algebra.adjoin k G, φ a ∈ Algebra.adjoin k (φ '' G) := fun a ha => by
    rw [← AlgHom.map_adjoin]; exact ⟨a, ha, rfl⟩
  exact ⟨φ c, hmap c hc, φ (x ^ m * v), hmap _ hu, m, φ v, hv.map φ, by simp,
    by rw [← map_mul, hdu]⟩

variable (k : Type u) [Field k]

/-- **Finite J-0 models** for a Noetherian domain essentially of finite type away from `x`. -/
theorem hasFiniteJ0Models_of_essFTAway (D : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [Algebra k D] (G : Set D) (x : D) (hx : x ≠ 0) (h : EssFTAway k G x) :
    HasFiniteJ0Models D := by
  classical
  intro K' _ _ _ _ hfin
  obtain ⟨R', hR'fin, hfrac⟩ := exists_subalgebra_finite_isFractionRing D K'
  refine ⟨R', hR'fin, hfrac, ?_⟩
  have hinjDK' : Function.Injective (algebraMap D K') := by
    rw [IsScalarTower.algebraMap_eq D (FractionRing D) K']
    exact (algebraMap (FractionRing D) K').injective.comp (IsFractionRing.injective D _)
  have hinj : Function.Injective (algebraMap D R') := fun a b hab => hinjDK' (by
    rw [IsScalarTower.algebraMap_apply D R' K', hab, ← IsScalarTower.algebraMap_apply])
  set x' : R' := algebraMap D R' x with hx'def
  have hx' : x' ≠ 0 := fun h0 => hx (hinj (by rw [← hx'def, h0, map_zero]))
  refine isJ0_of_isJ0_away x' hx' ?_
  let B := Localization.Away x'
  let : Algebra k R' := ((algebraMap D R').comp (algebraMap k D)).toAlgebra
  have : IsScalarTower k D R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBdom : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx')
  -- `ι : D → B` as a `k`-algebra map
  let ιₐ : D →ₐ[k] B := (IsScalarTower.toAlgHom k R' B).comp (IsScalarTower.toAlgHom k D R')
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := R')
  let G' : Set B := ιₐ '' G ∪ (algebraMap R' B) '' (s : Set R') ∪
    {IsLocalization.Away.invSelf x'}
  have hG'fin : G'.Finite :=
    ((h.1.image _).union ((s.finite_toSet).image _)).union (Set.finite_singleton _)
  let C : Subalgebra k B := Algebra.adjoin k G'
  have hCft : Algebra.FiniteType k C :=
    (Subalgebra.fg_iff_finiteType C).mp ⟨hG'fin.toFinset, by simp [C]⟩
  -- the elements `b` with `b·u = c`, `c, u ∈ C`, `u` a unit
  let P : B → Prop := fun b => ∃ c ∈ C, ∃ u ∈ C, IsUnit u ∧ b * u = c
  have hPmem : ∀ b ∈ C, P b := fun b hb => ⟨b, hb, 1, C.one_mem, isUnit_one, mul_one b⟩
  have hPadd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨c₁, hc₁, u₁, hu₁, hu₁', h₁⟩ ⟨c₂, hc₂, u₂, hu₂, hu₂', h₂⟩
    refine ⟨c₁ * u₂ + c₂ * u₁, C.add_mem (C.mul_mem hc₁ hu₂) (C.mul_mem hc₂ hu₁), u₁ * u₂,
      C.mul_mem hu₁ hu₂, hu₁'.mul hu₂', ?_⟩
    rw [← h₁, ← h₂]; ring
  have hPmul : ∀ a b, P a → P b → P (a * b) := by
    rintro a b ⟨c₁, hc₁, u₁, hu₁, hu₁', h₁⟩ ⟨c₂, hc₂, u₂, hu₂, hu₂', h₂⟩
    refine ⟨c₁ * c₂, C.mul_mem hc₁ hc₂, u₁ * u₂, C.mul_mem hu₁ hu₂, hu₁'.mul hu₂', ?_⟩
    rw [← h₁, ← h₂]; ring
  have hιC : ∀ a ∈ Algebra.adjoin k G, ιₐ a ∈ C := fun a ha => by
    have : ιₐ a ∈ Algebra.adjoin k (ιₐ '' G) := by
      rw [← AlgHom.map_adjoin]; exact ⟨a, ha, rfl⟩
    exact Algebra.adjoin_mono (fun b hb => Or.inl (Or.inl hb)) this
  have hxunit : IsUnit (ιₐ x) := IsLocalization.Away.algebraMap_isUnit x'
  have hPD : ∀ d : D, P (ιₐ d) := fun d => by
    obtain ⟨c, hc, u, hu, m, v, hv, rfl, hdu⟩ := h.2 d
    exact ⟨ιₐ c, hιC c hc, ιₐ (x ^ m * v), hιC _ hu,
      by rw [map_mul, map_pow]; exact (hxunit.pow m).mul (hv.map ιₐ), by rw [← map_mul, hdu]⟩
  have hPR' : ∀ r : R', P (algebraMap R' B r) := fun r => by
    have hr : r ∈ Submodule.span D (s : Set R') := hs ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem e he => exact hPmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨e, he, rfl⟩)))
    | zero => exact hPmem _ (by rw [map_zero]; exact C.zero_mem)
    | add a b _ _ ha hb => rw [map_add]; exact hPadd _ _ ha hb
    | smul d a _ ha =>
      rw [Algebra.smul_def, map_mul]
      exact hPmul _ _ (hPD d) ha
  have hPB : ∀ b : B, P b := fun b => by
    obtain ⟨n, r, hb⟩ := IsLocalization.Away.surj x' b
    have e : b = algebraMap R' B r * IsLocalization.Away.invSelf x' ^ n := by
      rw [← hb, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [e]
    exact hPmul _ _ (hPR' r) (hPmem _ (C.pow_mem (Algebra.subset_adjoin (Or.inr rfl)) n))
  let U : Submonoid C := (IsUnit.submonoid B).comap C.val.toMonoidHom
  have hloc : IsLocalization U B :=
    { map_units := fun u => u.property
      surj := fun b => by
        obtain ⟨c, hc, u, hu, hu', hbu⟩ := hPB b
        exact ⟨(⟨c, hc⟩, ⟨⟨u, hu⟩, hu'⟩), hbu⟩
      exists_of_eq := fun {a b} hab => ⟨1, by rw [Subtype.ext hab]⟩ }
  refine isJ0_of_isLocalization U (fun u hu => mem_nonZeroDivisors_of_ne_zero fun h0 => ?_)
    (isJ0_of_finiteType_domain k C hCft)
  have : IsUnit ((u : C) : B) := hu
  rw [h0, ZeroMemClass.coe_zero] at this
  exact not_isUnit_zero this

end EssFTJ0

end DartLean
