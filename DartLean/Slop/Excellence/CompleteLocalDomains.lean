module

public import DartLean.Slop.Excellence.MoriNagataKrull
public import DartLean.Slop.RingTheorems.T_101512.KrullSections
public import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
public import TauCeti.RingTheory.AdicCompletion.Pow
public import DartLean.Slop.Completion.CohenFiniteSubring
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Etale.Field
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.Derivation.Ideal

@[expose] public section

/-! # Normalization and derivations of complete local domains -/

section

/-! ## The normalization of the complete transverse surface

The normalization is finite, local and complete. A maximal-primary ideal stays
maximal-primary in the normalization. Its elements can be chosen in the original
base ring so that their images have disjoint support at height-one primes.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

universe u

section Integral

variable {D T : Type*} [CommRing D] [CommRing T] [IsLocalRing D] [IsLocalRing T]
  [Algebra D T] [Algebra.IsIntegral D T] [IsLocalHom (algebraMap D T)]

/-- In an integral local extension, the extension of a maximal-primary ideal has
maximal radical. -/
theorem radical_map_eq_maximalIdeal (I : Ideal D) (hI : I.radical = maximalIdeal D) :
    (I.map (algebraMap D T)).radical = maximalIdeal T := by
  let f := algebraMap D T
  have hmap : I.map f ≤ maximalIdeal T := (Ideal.map_mono (Ideal.le_radical.trans_eq hI)).trans
    (IsLocalRing.map_maximalIdeal_le f)
  refine le_antisymm ((Ideal.radical_mono hmap).trans_eq (maximalIdeal.isMaximal T).isPrime.radical) ?_
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hle, hP⟩
  let : P.IsPrime := hP
  have hcomap : P.comap f = maximalIdeal D := by
    have hIP := Ideal.map_le_iff_le_comap.mp hle
    refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap f).ne_top) ?_
    exact hI ▸ (Ideal.radical_mono hIP).trans_eq (Ideal.IsPrime.comap f).radical
  have hmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
    (hcomap.symm ▸ maximalIdeal.isMaximal D)
  exact (IsLocalRing.eq_maximalIdeal hmax).ge

end Integral

section Complete

variable (D : Type u) [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
  [IsAdicComplete (maximalIdeal D) D]

local notation "N" => integralClosure D (FractionRing D)

/-- Locality, completeness, and the Krull property for the finite normalization of a
Noetherian complete local domain. -/
structure CompleteNormalization where
  [finite : Module.Finite D N]
  [isLocal : IsLocalRing N]
  [noetherian : IsNoetherianRing N]
  [complete : IsAdicComplete (maximalIdeal N) N]
  krull : IsKrullDomainPred N
  dim_eq : ringKrullDim N = ringKrullDim D

/-- Normalize a complete local domain without changing its dimension. -/
theorem completeNormalization : Nonempty (CompleteNormalization D) := by
  let : Module.Finite D N := (isN2_of_isAdicComplete D).finite_integralClosure (FractionRing D)
  let : IsLocalRing N := isLocalRing_of_finite_of_isAdicComplete D N
  let : IsNoetherianRing N := IsNoetherianRing.of_finite D N
  let I := (maximalIdeal D).map (algebraMap D N)
  let : IsAdicComplete (maximalIdeal D) N := IsAdicComplete.of_finite (maximalIdeal D) N
  let : IsAdicComplete I N := (IsAdicComplete.map_algebraMap_iff (I := maximalIdeal D) (S := N) (M := N)).mpr inferInstance
  have hrad : I.radical = maximalIdeal N :=
    radical_map_eq_maximalIdeal (maximalIdeal D) (maximalIdeal.isMaximal D).isPrime.radical
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge (IsNoetherian.noetherian _)
  let : IsAdicComplete (maximalIdeal N) N :=
    IsAdicComplete.of_pow_le_of_pow_le (I := I) (l := 1) hk (by rw [pow_one]; exact Ideal.le_radical.trans_eq hrad)
  exact ⟨⟨isKrullDomainPred_integralClosure (FractionRing D), TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul⟩⟩

end Complete

section Pair

variable {A T : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsLocalRing T]

/-- An ideal with maximal-primary image has a nonzero image outside any
finite set of height-one primes of the target local domain. -/
theorem exists_avoiding_heightOne (f : A →+* T)
    (hdim : 1 < ringKrullDim T) (J : Ideal A) (hJ : (J.map f).radical = maximalIdeal T)
    (U : Set (KrullSections.HeightOne T)) (hU : U.Finite) :
    ∃ a ∈ J, f a ≠ 0 ∧ ∀ P ∈ U, f a ∉ P.val := by
  classical
  have hmheight : 1 < (maximalIdeal T).height := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := T)
    exact WithBot.coe_lt_coe.mp (h ▸ hdim)
  have hm0 : maximalIdeal T ≠ ⊥ := fun h => by
    rw [h, Ideal.height_eq_zero_iff_eq_bot.mpr rfl] at hmheight
    norm_num at hmheight
  have hJ0 : ¬ J ≤ RingHom.ker f := by
    intro h
    apply hm0
    rw [← hJ, (Ideal.map_eq_bot_iff_le_ker f).mpr h]
    exact (Ideal.isPrime_bot (α := T)).radical
  let F : Set (Ideal T) := insert ⊥ (Subtype.val '' U)
  have hF : F.Finite := (hU.image _).insert _
  have havoid : ¬ (J : Set A) ⊆ ⋃ P ∈ F, P.comap f := by
    rw [Ideal.subset_union_prime_finite hF ⊥ ⊥ (fun P hP hn _ => by
      obtain ⟨Q, _, rfl⟩ := (Set.mem_insert_iff.mp hP).resolve_left hn
      exact Q.property.1.comap f)]
    rintro ⟨P, hP, hle⟩
    rcases Set.mem_insert_iff.mp hP with rfl | ⟨Q, _, rfl⟩
    · exact hJ0 hle
    · have hPm : maximalIdeal T ≤ Q.val := by
        rw [← hJ, ← Q.property.1.radical]
        exact Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr hle)
      have he := le_antisymm (le_maximalIdeal Q.property.1.ne_top) hPm
      rw [← he, Q.property.2] at hmheight
      exact (lt_irrefl _ hmheight)
  obtain ⟨a, haJ, ha⟩ := Set.not_subset.mp havoid
  exact ⟨a, haJ, fun he => ha (Set.mem_biUnion (Set.mem_insert _ _) he),
    fun P hP he => ha (Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨P, hP, rfl⟩) he)⟩

/-- An ideal with maximal-primary image in a two-dimensional Krull domain has two
elements whose images are nonzero and have disjoint height-one support. -/
theorem exists_pair_disjoint_heightOne (f : A →+* T) (hT : IsKrullDomainPred T)
    (hdim : ringKrullDim T = 2) (J : Ideal A) (hJ : (J.map f).radical = maximalIdeal T) :
    ∃ a ∈ J, ∃ b ∈ J, f a ≠ 0 ∧ f b ≠ 0 ∧
      ∀ P : KrullSections.HeightOne T, f a ∉ P.val ∨ f b ∉ P.val := by
  have H : 1 < ringKrullDim T := hdim ▸ by norm_num
  obtain ⟨a, haJ, ha, _⟩ := exists_avoiding_heightOne f H J hJ ∅ Set.finite_empty
  obtain ⟨b, hbJ, hb, hd⟩ := exists_avoiding_heightOne f H J hJ {P | f a ∈ P.val}
    ((hT.2.2 _ ha).preimage Subtype.val_injective.injOn |>.subset fun P hP =>
      ⟨P.property.1, P.property.2, hP⟩)
  exact ⟨a, haJ, b, hbJ, ha, hb, fun P => or_iff_not_imp_left.mpr fun hn => hd P (not_not.mp hn)⟩

end Pair

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Derivations of finite extensions of power series rings

A finite extension of fraction fields with a power series in at least one variable
admits a nonzero derivation preserving the finite ring extension. -/

namespace DartLean.J2JapaneseSemiNoetherian

open scoped nonZeroDivisors

section ClearDenominators

variable {B T F : Type*} [CommRing B] [CommRing T] [Algebra B T]
  [Module.Finite B T] [Field F] [Algebra ℤ F] [Algebra T F] [IsFractionRing T F]

/-- A derivation on the fraction field that maps the base ring into the finite algebra
can be scaled to preserve the entire finite algebra. -/
theorem exists_mul_derivation_integral (d : Derivation ℤ F F)
    (hbase : ∀ b : B, IsLocalization.IsInteger T
      (d (algebraMap T F (algebraMap B T b)))) :
    ∃ c : T⁰, ∀ t : T, IsLocalization.IsInteger T
      (algebraMap T F c * d (algebraMap T F t)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := T)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples T⁰ s
    (fun t => d (algebraMap T F t))
  refine ⟨c, fun t => ?_⟩
  have ht : t ∈ Submodule.span B (↑s : Set T) := hs.symm ▸ Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht => simpa [Algebra.smul_def] using hc t ht
  | zero => simp [IsLocalization.IsInteger]
  | add x y _ _ hx hy =>
    simpa only [map_add, mul_add] using IsLocalization.isInteger_add hx hy
  | smul b t _ ht =>
    rw [Algebra.smul_def, map_mul, d.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    refine IsLocalization.isInteger_add ?_ ?_
    · rw [mul_left_comm]
      simpa only [Algebra.smul_def] using IsLocalization.isInteger_smul (a := algebraMap B T b) ht
    · simpa only [Algebra.smul_def] using IsLocalization.isInteger_smul (a := (c : T))
        (IsLocalization.isInteger_smul (a := t) (hbase b))

end ClearDenominators

section Fields

variable {K F : Type*} [CommRing K] [CommRing F] [algK : Algebra ℤ K] [algF : Algebra ℤ F] [Algebra K F] [Module.Finite K F]

/-- A nonzero derivation on a field extends nontrivially in the separable case.
In the inseparable case, a nonzero relative differential gives a derivation
vanishing on the smaller field. -/
theorem exists_derivation_of_finite (hK : IsField K) (hF : IsField F)
    (d : Derivation ℤ K K) (hd : d ≠ 0) :
    ∃ D : Derivation ℤ F F, D ≠ 0 ∧
      ((∀ k : K, D (algebraMap K F k) = algebraMap K F (d k)) ∨
       (∀ k : K, D (algebraMap K F k) = 0)) := by
  have ek : algK = Ring.toIntAlgebra K := Subsingleton.elim _ _
  have ef : algF = Ring.toIntAlgebra F := Subsingleton.elim _ _
  subst algK algF
  let : Field K := hK.toField
  let : Field F := hF.toField
  let : IsScalarTower ℤ K F := AddCommGroup.intIsScalarTower
  by_cases h : Algebra.IsSeparable K F
  · let : Algebra.IsSeparable K F := h
    let : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
    let D := ((Algebra.linearMap K F).compDer d).extendOfFormallyEtale F
    have hD (k : K) : D (algebraMap K F k) = algebraMap K F (d k) :=
      Derivation.extendOfFormallyEtale_algebraMap _ _
    refine ⟨D, fun h0 => hd (Derivation.ext fun k => ?_), Or.inl hD⟩
    apply (algebraMap K F).injective
    simp [← hD k, h0]
  · have hn : ¬ Subsingleton (Ω[F⁄K]) := fun H =>
      h ((Algebra.FormallyUnramified.iff_isSeparable K F).mp ⟨H⟩)
    have hD : ∃ x : F, KaehlerDifferential.D K F x ≠ 0 := by
      by_contra! hz
      apply hn
      apply (Submodule.subsingleton_iff F).mp
      apply subsingleton_iff_bot_eq_top.mp
      rw [eq_comm, ← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      exact hz x
    obtain ⟨x, hx⟩ := hD
    let b := Module.Free.chooseBasis F (Ω[F⁄K])
    obtain ⟨i, hi⟩ : ∃ i, b.repr (KaehlerDifferential.D K F x) i ≠ 0 := by
      by_contra! hz
      apply hx
      exact b.repr.injective (by ext j; simpa using hz j)
    let D := ((b.coord i).compDer (KaehlerDifferential.D K F)).restrictScalars ℤ
    refine ⟨D, ?_, Or.inr fun k => ?_⟩
    · intro he
      apply hi
      change D x = 0
      simp [he]
    · change b.coord i (KaehlerDifferential.D K F (algebraMap K F k)) = 0
      rw [Derivation.map_algebraMap, map_zero]

end Fields

section FractionDerivative

variable {B : Type*} [CommRing B] [IsDomain B]

private noncomputable def fractionDerivative (D : Derivation ℤ B B) :
    Derivation ℤ (FractionRing B) (FractionRing B) :=
  ((Algebra.linearMap B (FractionRing B)).compDer D).extendOfIsLocalization B⁰

omit [IsDomain B] in
private theorem fractionDerivative_algebraMap (D : Derivation ℤ B B) (b : B) :
    fractionDerivative D (algebraMap B (FractionRing B) b) =
      algebraMap B (FractionRing B) (D b) :=
  ((Algebra.linearMap B (FractionRing B)).compDer D).extendOfIsLocalization_algebraMap B⁰ b

end FractionDerivative

section PowerSeries

variable {Λ σ T : Type*} [CommRing Λ] [IsDomain Λ] [CommRing T] [IsDomain T]
  [Algebra (MvPowerSeries σ Λ) T] [Module.Finite (MvPowerSeries σ Λ) T]
  [FaithfulSMul (MvPowerSeries σ Λ) T]

open MvPowerSeries

include Λ in
/-- A domain finite over a power series subring has a nonzero derivation
of its fraction field preserving the domain, provided a variable is available. -/
theorem exists_powerSeries_bounded_derivation (i : σ) :
    ∃ d : Derivation ℤ (FractionRing T) (FractionRing T), d ≠ 0 ∧
      ∀ t : T, IsLocalization.IsInteger T (d (algebraMap T (FractionRing T) t)) := by
  let B := MvPowerSeries σ Λ
  let K := FractionRing B
  let F := FractionRing T
  let M := Algebra.algebraMapSubmonoid T B⁰
  let S := Localization M
  have hM : M ≤ T⁰ := Submonoid.map_le_iff_le_comap.mpr fun b h =>
    mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective B T)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp h))
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  let : Field S := (isField_of_isIntegral_of_isField' (R := K) (S := S) (Field.toIsField K)).toField
  let : IsFractionRing T S := IsFractionRing.of_semifield_isLocalization M S
  let E := IsLocalization.algEquiv T⁰ S F
  let : Algebra S F := E.toRingHom.toAlgebra
  let : Algebra K F := (E.toRingHom.comp (algebraMap K S)).toAlgebra
  let : IsScalarTower K S F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B K F := IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap T F (algebraMap B T b) = E (algebraMap K S (algebraMap B K b))
    rw [← IsScalarTower.algebraMap_apply B K S, IsScalarTower.algebraMap_apply B T S]
    exact (E.commutes _).symm
  let : Module.Finite K F := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K S F).toLinearMap E.surjective
  let : CommRing K := OreLocalization.instCommRing
  let : CommRing F := OreLocalization.instCommRing
  let : Algebra ℤ B := Ring.toIntAlgebra B
  let p := MvPowerSeries.pderiv (R := Λ) i
  let D : Derivation ℤ B B := Derivation.mk' (p.toLinearMap.restrictScalars ℤ) p.leibniz
  let d := fractionDerivative (B := B) D
  have hd : d ≠ 0 := by
    intro hz
    have hh := fractionDerivative_algebraMap (B := B) D (X i)
    change d (algebraMap B K (X i)) = algebraMap B K (MvPowerSeries.pderiv i (X i)) at hh
    simp [MvPowerSeries.pderiv_X_self, hz] at hh
  obtain ⟨e, he, hE⟩ := @exists_derivation_of_finite K F
    OreLocalization.instCommRing OreLocalization.instCommRing
    OreLocalization.instAlgebra OreLocalization.instAlgebra _ _
    (Field.toIsField K) (Field.toIsField F) d hd
  obtain ⟨c, hc⟩ := exists_mul_derivation_integral (B := B) (T := T) e fun b => by
    change IsLocalization.IsInteger T (e (algebraMap T F (algebraMap B T b)))
    rw [← IsScalarTower.algebraMap_apply B T F, IsScalarTower.algebraMap_apply B K F]
    rcases hE with hn | hz
    · rw [hn, fractionDerivative_algebraMap (B := B) D]
      exact ⟨algebraMap B T (D b),
        (IsScalarTower.algebraMap_apply B T F (D b)).symm.trans
          (IsScalarTower.algebraMap_apply B K F (D b))⟩
    · rw [hz]
      exact IsLocalization.isInteger_zero
  have hc0 := (map_ne_zero_iff _ (IsFractionRing.injective T F)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  refine ⟨algebraMap T F c • e, ?_, hc⟩
  intro hz
  exact he ((smul_eq_zero.mp hz).resolve_left hc0)

end PowerSeries

section Restrict

variable {T F : Type*} [CommRing T] [CommRing F] [Algebra T F] [IsFractionRing T F]

/-- A derivation preserving the image of the base ring restricts to that ring. -/
theorem exists_restrict_bounded_derivation (d : Derivation ℤ F F)
    (hd : ∀ t : T, IsLocalization.IsInteger T (d (algebraMap T F t))) :
    ∃ D : Derivation ℤ T T, ∀ t, algebraMap T F (D t) = d (algebraMap T F t) := by
  choose D hD using hd
  refine ⟨Derivation.mk' (LinearMap.mk (M := T) (M₂ := T)
    ⟨D, ?_⟩ ?_) ?_, hD⟩
  · intro x y
    apply IsFractionRing.injective T F
    simp [hD]
  · intro z x
    apply IsFractionRing.injective T F
    simp [hD]
  · intro x y
    apply IsFractionRing.injective T F
    simp [hD, d.leibniz, smul_eq_mul]

end Restrict

section Complete

open IsLocalRing

/-- A complete local domain of dimension at least two has a nonzero derivation
of its fraction field preserving the domain. -/
theorem exists_complete_bounded_derivation (T : Type*) [CommRing T] [IsDomain T]
    [IsLocalRing T] [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
    (hdim : 1 < ringKrullDim T) :
    ∃ d : Derivation ℤ (FractionRing T) (FractionRing T), d ≠ 0 ∧
      ∀ t : T, IsLocalization.IsInteger T (d (algebraMap T (FractionRing T) t)) := by
  obtain ⟨e, Λ, _, _, _, _, f, hfinj, hfin, _, hΛ⟩ :=
    exists_mvPowerSeries_injective_finite_dim_le_one T
  let : Algebra (MvPowerSeries (Fin e) Λ) T := f.toAlgebra
  let : FaithfulSMul (MvPowerSeries (Fin e) Λ) T := (faithfulSMul_iff_algebraMap_injective _ _).mpr hfinj
  let : Module.Finite (MvPowerSeries (Fin e) Λ) T := hfin
  have he : 0 < e := by
    by_contra! hz
    obtain rfl : e = 0 := Nat.eq_zero_of_le_zero hz
    apply hdim.not_ge
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := MvPowerSeries (Fin 0) Λ)]
    exact (ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) Λ).toRingEquiv).trans_le hΛ
  exact exists_powerSeries_bounded_derivation (Λ := Λ) (⟨0, he⟩ : Fin e)

end Complete

section Dense

open IsLocalRing

/-- A nonzero bounded derivation cannot vanish on a subring that is dense
in a local domain with the same fraction field. The containing ring
may be larger than the closure of that subring. -/
theorem exists_nonzero_derivation_apply_of_approx
    {A D T F : Type*} [CommRing A] [CommRing D] [CommRing T] [CommRing F]
    [IsLocalRing D] [IsLocalRing T] [IsHausdorff (maximalIdeal T) T]
    [Algebra A D] [Algebra D T] [IsLocalHom (algebraMap D T)] [Algebra T F]
    [Algebra D F] [IsScalarTower D T F] [IsFractionRing D F] [IsFractionRing T F]
    (approx : ∀ t : D, ∀ n : ℕ, ∃ a : A, t - algebraMap A D a ∈ maximalIdeal D ^ n)
    (d : Derivation ℤ F F) (hd : d ≠ 0)
    (hbounded : ∀ t : T, IsLocalization.IsInteger T (d (algebraMap T F t))) :
    ∃ a : A, d (algebraMap D F (algebraMap A D a)) ≠ 0 := by
  obtain ⟨δ, hδ⟩ := exists_restrict_bounded_derivation d hbounded
  by_contra! hz
  have hD (t : D) : δ (algebraMap D T t) = 0 := by
    have hmem : ∀ n : ℕ, δ (algebraMap D T t) ∈ maximalIdeal T ^ n := by
      intro n
      obtain ⟨a, ha⟩ := approx t (n + 1)
      have ha' : algebraMap D T (t - algebraMap A D a) ∈ maximalIdeal T ^ (n + 1) := by
        have h := Ideal.mem_map_of_mem (algebraMap D T) ha
        rw [Ideal.map_pow] at h
        exact (pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le (algebraMap D T))
          (n + 1)) h
      have hδa : δ (algebraMap D T (algebraMap A D a)) = 0 := by
        apply IsFractionRing.injective T F
        rw [hδ, ← IsScalarTower.algebraMap_apply D T F, hz, map_zero]
      have h := δ.apply_mem_pow_smul_top_of_mem_pow_succ ha'
      simpa [map_sub, hδa, Ideal.mul_top] using h
    have hs := (inferInstance : IsHausdorff (maximalIdeal T) T).iInf_pow_smul
    rw [← Submodule.mem_bot (R := T), ← hs, Submodule.mem_iInf]
    simpa [Ideal.mul_top] using hmem
  apply hd
  apply DFunLike.coe_injective
  apply IsLocalization.eq_of_leibniz D⁰ d.leibniz (0 : Derivation ℤ F F).leibniz
  intro t
  change d (algebraMap D F t) = 0
  rw [IsScalarTower.algebraMap_apply D T F, ← hδ, hD, map_zero]

end Dense

end DartLean.J2JapaneseSemiNoetherian

end
