module

public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.Slop.RingTheorems.T_101496
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_85
public import DartLean.Slop.RingTheorems.T_101476
public import DartLean.Slop.RingProperties.P_134.Meta
public import DartLean.Slop.RingProperties.P_132.Meta
public import DartLean.Slop.Dimension.CatenaryLocal
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer
public import DartLean.Slop.Excellence.J2ChainObstruction
public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

/-! # J-2 commutative FPF rings are universally catenary

Faith–Pillay, *Classification of Commutative FPF Rings* (1990), Theorem 2.21,
gives self-injectivity of the classical ring of fractions. The J-2 hypothesis
makes it Kasch and hence dual, so it is universally catenary.

At a prime localization the conductor to the localized classical ring of
fractions is either the whole ring or its maximal ideal. In the latter case the
coefficient is a J-2 valuation domain. The ascending-ideal obstruction to J-2
forces the conductor to vanish, reducing this case to a DVR. No published source for the
full implication is known.
-/

namespace DartLean

namespace J2FPF

open scoped nonZeroDivisors
open IsLocalRing

universe u

variable {R : Type u} [CommRing R]

private theorem uc_fractionRing (hJ : IsJ2 R) (hf : P_79.left R) :
    IsUniversallyCatenaryRing (FractionRing R) := by
  let Q := FractionRing R
  have hQ : P_134 Q := ⟨inferInstance, hJ.of_isLocalization R⁰ Q⟩
  have hI : Module.Injective Q Q := CommFPFHensel.injective_fractionRing hf
  exact (T_101476 ⟨hQ, p91_left_of_injective_of_kasch hI
    (T_101496 ⟨hQ, T_89 hI⟩).1⟩).2

private theorem multiple_principal_after_localizing {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra R A] {M : Submonoid R} [IsLocalization M A]
    (hf : P_79.left R) (L : Ideal R) (hL : L.FG)
    {d : R} (hd : d ∈ R⁰) (hdL : d ∈ L) :
    ∃ c ∈ L, ∀ x ∈ L, algebraMap R A c ∣ algebraMap R A x := by
  let hd' := show ∀ y, y * d = 0 → y = 0 from (mem_nonZeroDivisors_iff_right.mp hd)
  have faith : FaithfulSMul R L := ⟨fun {a b} h => by
    have hab := congrArg Subtype.val (h ⟨d, hdL⟩)
    exact sub_eq_zero.mp (hd' (a - b) (by rwa [sub_mul, sub_eq_zero]))⟩
  have : Module.Finite R L := Module.Finite.of_fg hL
  obtain ⟨n, f, hf⟩ := hf L inferInstance faith
  obtain ⟨v, hv⟩ := hf 1
  let g (i : Fin n) : L →ₗ[R] R := f ∘ₗ LinearMap.single R (fun _ => L) i
  have hsum : ∑ i, g i (v i) = 1 := by
    conv_rhs => rw [← hv, ← Finset.univ_sum_single v, map_sum]
    rfl
  have hunit : ∃ i, IsUnit (algebraMap R A (g i (v i))) := by
    by_contra! h
    have hm : (1 : A) ∈ maximalIdeal A := by
      rw [← map_one (algebraMap R A), ← hsum, map_sum]
      exact (maximalIdeal A).sum_mem fun i _ => mem_nonunits_iff.mp (h i)
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr hm)
  obtain ⟨i, u, hu⟩ := hunit
  refine ⟨v i, (v i).property, fun x hx => ⟨algebraMap R A (g i ⟨x, hx⟩) * ↑u⁻¹, ?_⟩⟩
  have hrel : (v i : R) * g i ⟨x, hx⟩ = x * g i (v i) := by
    have h : (v i : R) • (⟨x, hx⟩ : L) = x • v i := Subtype.ext (mul_comm _ _)
    simpa only [map_smul, smul_eq_mul] using congrArg (g i) h
  rw [← mul_assoc, ← map_mul, hrel, map_mul, ← hu, mul_assoc]
  simp

private theorem dvd_total_of_regular_span {A : Type u} [CommRing A] [IsLocalRing A]
    {a b c : A} (hc : c ∈ A⁰)
    (hspan : Ideal.span {a, b} = Ideal.span {c}) : a ∣ b ∨ b ∣ a := by
  have ha : a ∈ (Ideal.span {c} : Ideal A) := hspan ▸ Ideal.subset_span (by simp)
  have hb : b ∈ (Ideal.span {c} : Ideal A) := hspan ▸ Ideal.subset_span (by simp)
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb
  have hcm : c ∈ (Ideal.span {a, b} : Ideal A) := hspan.symm ▸ Ideal.mem_span_singleton_self c
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp hcm
  have hone : r * a' + s * b' = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_right.mp hc)
    linear_combination hrs - r * ha' - s * hb'
  by_cases hau : IsUnit a'
  · obtain ⟨u, rfl⟩ := hau
    left
    exact ⟨↑u⁻¹ * b', by rw [ha', hb']; simp [mul_assoc]⟩
  · have hbu : IsUnit b' := by
      by_contra hbu
      have hm := (maximalIdeal A).add_mem
        ((maximalIdeal A).mul_mem_left r (mem_nonunits_iff.mp hau))
        ((maximalIdeal A).mul_mem_left s (mem_nonunits_iff.mp hbu))
      exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr (hone ▸ hm))
    obtain ⟨u, rfl⟩ := hbu
    right
    exact ⟨↑u⁻¹ * a', by rw [ha', hb']; simp [mul_assoc]⟩

private theorem dvd_total_after_localizing {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra R A] {M : Submonoid R} [IsLocalization M A]
    (hf : P_79.left R) (a b : A) (d : R⁰) (hd : algebraMap R A d.val ∈ Ideal.span {a, b}) :
    a ∣ b ∨ b ∣ a := by
  classical
  obtain ⟨⟨a₀, s⟩, hs⟩ := IsLocalization.surj M a
  obtain ⟨⟨b₀, t⟩, ht⟩ := IsLocalization.surj M b
  let L : Ideal R := Ideal.span {a₀, b₀, d.val}
  have hL : L.FG := ⟨{a₀, b₀, d.val}, by simp [L]⟩
  have hdL : d.val ∈ L := Ideal.subset_span (by simp)
  obtain ⟨c, hc, hdiv⟩ := multiple_principal_after_localizing (A := A) (M := M) hf L hL d.property hdL
  let f := algebraMap R A
  have hmem {y : R} (hy : y ∈ L) : f y ∈ Ideal.span {f c} :=
    Ideal.mem_span_singleton.mpr (hdiv y hy)
  have heq : L.map f = Ideal.span {a, b} := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have ha : (Ideal.span {f a₀} : Ideal A) = Ideal.span {a} := by
      change a * f s.val = f a₀ at hs
      rw [← hs, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr
        (IsLocalization.map_units A s), Ideal.mul_top]
    have hb : (Ideal.span {f b₀} : Ideal A) = Ideal.span {b} := by
      change b * f t.val = f b₀ at ht
      rw [← ht, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr
        (IsLocalization.map_units A t), Ideal.mul_top]
    rw [Ideal.span_insert, Ideal.span_insert, ha, hb, ← sup_assoc, ← Ideal.span_insert]
    exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hd)
  have hspan : Ideal.span {a, b} = Ideal.span {f c} := by
    rw [← heq]
    exact le_antisymm (Ideal.map_le_iff_le_comap.mpr fun y hy => hmem hy)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem f hc))
  have hc' : f c ∈ A⁰ := by
    obtain ⟨y, hy⟩ := hdiv d.val hdL
    have hreg := IsLocalization.nonZeroDivisors_le_comap M A d.property
    change f d.val ∈ A⁰ at hreg
    rw [hy] at hreg
    exact (mul_mem_nonZeroDivisors.mp hreg).1
  exact dvd_total_of_regular_span hc' hspan

section Conductor

variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]

private def conductor (A T : Type u) [CommRing A] [CommRing T] [Algebra A T] : Ideal T where
  carrier := {x | ∀ t : T, x * t ∈ Set.range (algebraMap A T)}
  zero_mem' := fun t => ⟨0, by simp⟩
  add_mem' {x y} hx hy t := by
    obtain ⟨a, ha⟩ := hx t
    obtain ⟨b, hb⟩ := hy t
    exact ⟨a + b, by rw [map_add, ha, hb, add_mul]⟩
  smul_mem' r x hx t := by
    change (r * x) * t ∈ Set.range (algebraMap A T)
    rw [mul_comm r x, mul_assoc]
    exact hx (r * t)

private theorem conductor_mem_range {x : T} (hx : x ∈ conductor A T) :
    x ∈ Set.range (algebraMap A T) := by
  have := hx 1
  rwa [mul_one] at this

private theorem conductor_comap_iff {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T)) (a : A) :
    a ∈ (conductor A T).comap (algebraMap A T) ↔ ∀ d : S, d.val ∣ a := by
  let f := algebraMap A T
  constructor
  · intro ha d
    obtain ⟨b, hb⟩ := ha (IsLocalization.mk' T 1 d)
    refine ⟨b, hinj ?_⟩
    rw [map_mul, hb, mul_left_comm, mul_comm (f d.val), IsLocalization.mk'_spec, map_one, mul_one]
  · intro ha t
    obtain ⟨⟨x, d⟩, h⟩ := IsLocalization.surj S t
    obtain ⟨b, hb⟩ := ha d
    refine ⟨b * x, ?_⟩
    change t * f d.val = f x at h
    change f (b * x) = f a * t
    rw [map_mul, hb, map_mul, mul_comm (f d.val), mul_assoc, mul_comm (f d.val), h]

private theorem isUnit_of_not_mem_conductor {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T))
    (hcomp : ∀ a : A, ∀ d : S, a ∣ d.val ∨ d.val ∣ a)
    {t : T} (ht : t ∉ conductor A T) : IsUnit t := by
  let f := algebraMap A T
  obtain ⟨⟨a, d⟩, he⟩ := IsLocalization.surj S t
  change t * f d.val = f a at he
  suffices IsUnit (f a) by
    rw [← he, IsUnit.mul_iff] at this
    exact this.1
  have ha : a ∉ (conductor A T).comap f := by
    intro ha
    obtain ⟨u, hu⟩ := IsLocalization.map_units T d
    apply ht
    have hx : (f a) * ↑u⁻¹ ∈ conductor A T := (conductor A T).mul_mem_right _ ha
    convert hx using 1
    rw [← he, ← hu, mul_assoc]
    simp
  rw [conductor_comap_iff (S := S) hinj] at ha
  push Not at ha
  obtain ⟨s, hs⟩ := ha
  obtain ⟨b, hb⟩ := (hcomp a s).resolve_right hs
  have hu := IsLocalization.map_units T s
  change IsUnit (f s.val) at hu
  rw [hb, map_mul, IsUnit.mul_iff] at hu
  exact hu.1

private theorem conductor_maximal {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T))
    (hcomp : ∀ a : A, ∀ d : S, a ∣ d.val ∨ d.val ∣ a)
    (hns : ¬ Function.Surjective (algebraMap A T)) : (conductor A T).IsMaximal := by
  have hproper : conductor A T ≠ ⊤ := by
    intro h
    apply hns
    have hc : (1 : T) ∈ conductor A T := (Ideal.eq_top_iff_one _).mp h
    intro x
    simpa using hc x
  refine ⟨⟨hproper, fun J hJ => ?_⟩⟩
  obtain ⟨x, hxJ, hxC⟩ := IsConcreteLE.exists_of_lt hJ
  exact J.eq_top_of_isUnit_mem hxJ (isUnit_of_not_mem_conductor hinj hcomp hxC)

private theorem conductor_quotient_dvr [IsLocalRing A] {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T))
    (hJ : IsJ2 A) (hns : ¬ Function.Surjective (algebraMap A T))
    (hcomp : ∀ a : A, ∀ d : S, a ∣ d.val ∨ d.val ∣ a)
    (hpair : ∀ a b : A, (∃ d : S, d.val ∈ Ideal.span {a, b}) → a ∣ b ∨ b ∣ a) :
    let I := (conductor A T).comap (algebraMap A T)
    ∃ _hp : I.IsPrime, @IsDiscreteValuationRing (A ⧸ I) _ (Ideal.Quotient.isDomain I) := by
  intro I
  let f := algebraMap A T
  have hmax := conductor_maximal hinj hcomp hns
  let : I.IsPrime := hmax.isPrime.comap f
  let D := A ⧸ I
  have hpre : PreValuationRing D := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    by_cases ha : a ∈ I
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact ⟨0, Or.inr (mul_zero _)⟩
    have ha' := ha
    change a ∉ (conductor A T).comap f at ha'
    rw [conductor_comap_iff (S := S) hinj] at ha'
    push Not at ha'
    obtain ⟨s, hs⟩ := ha'
    have hsa := (hcomp a s).resolve_right hs
    have hsmem : s.val ∈ (Ideal.span {a, b} : Ideal A) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
        (Ideal.mem_span_singleton.mpr hsa)
    rcases (hpair a b ⟨s, hsmem⟩) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨Ideal.Quotient.mk I c, Or.inl (by rw [← map_mul, ← hc])⟩
    · exact ⟨Ideal.Quotient.mk I c, Or.inr (by rw [← map_mul, ← hc])⟩
  have : ValuationRing D := {}
  have hPID : IsPrincipalIdealRing D :=
    JTwoChain.isPrincipalIdealRing_of_isJ2 (hJ.of_finiteType inferInstance)
  obtain ⟨hlocal, hMq⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal ‹I.IsPrime›.ne_top)
  refine ⟨‹I.IsPrime›, { not_a_field' := ?_ }⟩
  intro hm
  have hdunit (d : S) : IsUnit d.val := by
    rw [← notMem_maximalIdeal]
    intro hd
    have hq : Ideal.Quotient.mk I d.val ∈ (maximalIdeal A).map (Ideal.Quotient.mk I) :=
      Ideal.mem_map_of_mem _ hd
    rw [← hMq hlocal, hm, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hq
    have hc : f d.val ∈ conductor A T := hq
    exact hmax.ne_top ((conductor A T).eq_top_of_isUnit_mem hc (IsLocalization.map_units T d))
  apply hns
  intro y
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj S y
  change y * f d.val = f a at h
  obtain ⟨u, hu⟩ := hdunit d
  refine ⟨a * ↑u⁻¹, ?_⟩
  rw [map_mul, ← h, ← hu, mul_assoc, ← map_mul]
  simp

private theorem away_of_conductor_dvr [IsLocalRing A] {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T))
    (hmax : (conductor A T).IsMaximal)
    (hunit : ∀ t ∉ conductor A T, IsUnit t)
    {I : Ideal A} (hI : I = (conductor A T).comap (algebraMap A T)) [I.IsPrime]
    [IsDiscreteValuationRing (A ⧸ I)] :
    ∃ π ∈ maximalIdeal A, IsLocalization.Away π T := by
  let f := algebraMap A T
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (A ⧸ I)
  obtain ⟨π, hπ⟩ := Ideal.Quotient.mk_surjective ϖ
  have hp0 : π ∉ I := fun h =>
    hϖ.ne_zero (hπ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hpu : IsUnit (f π) := hunit _ (by
    change π ∉ (conductor A T).comap f
    rwa [← hI])
  have hpm : π ∈ maximalIdeal A := by
    by_contra hp
    exact hϖ.not_isUnit (hπ ▸ (notMem_maximalIdeal.mp hp).map (Ideal.Quotient.mk I))
  refine ⟨π, hpm, ?_⟩
  apply (isLocalization_iff (Submonoid.powers π) T).mpr
  refine ⟨?_, ?_, fun h => ⟨1, by simp [hinj h]⟩⟩
  · intro y
    obtain ⟨n, hn⟩ := y.property
    change π ^ n = y.val at hn
    rw [← hn, map_pow]
    exact hpu.pow _
  · intro t
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj S t
    change t * f d.val = f a at h
    have hd0 : Ideal.Quotient.mk I d.val ≠ 0 := by
      intro hd
      have hdc : f d.val ∈ conductor A T := by
        rw [← Ideal.mem_comap, ← hI]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hd
      exact hmax.ne_top ((conductor A T).eq_top_of_isUnit_mem hdc (IsLocalization.map_units T d))
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hϖ
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : A ⧸ I)
    have hdvd : d.val ∣ π ^ n := by
      have herr : π ^ n - d.val * b ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, map_pow, hπ, map_mul, hv, hb, mul_right_comm]
        simp
      have hdiv : d.val ∣ π ^ n - d.val * b :=
        (conductor_comap_iff (S := S) hinj _).mp (hI ▸ herr) d
      have := dvd_add hdiv (dvd_mul_right d.val b)
      simpa only [sub_add_cancel] using this
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨⟨a * c, π ^ n, ⟨n, rfl⟩⟩, ?_⟩
    change t * f (π ^ n) = f (a * c)
    rw [hc, map_mul, ← mul_assoc, h, ← map_mul]

private theorem conductor_comap_eq_bot [IsLocalRing A] {π : A}
    [IsLocalization.Away π T] (hinj : Function.Injective (algebraMap A T))
    (hπ : π ∈ maximalIdeal A) (hJA : IsJ2 A) (hJT : IsJ2 T)
    (hmax : (conductor A T).IsMaximal)
    (hunit : ∀ t ∉ conductor A T, IsUnit t) {I : Ideal A}
    (hI : I = (conductor A T).comap (algebraMap A T)) [I.IsPrime]
    [IsRegularRing (A ⧸ I)] : I = ⊥ := by
  classical
  let f := algebraMap A T
  let C := conductor A T
  change I = C.comap f at hI
  have hIC (x : A) : x ∈ I ↔ f x ∈ C := by rw [hI]; rfl
  let : IsLocalRing T := IsLocalRing.of_unique_max_ideal ⟨C, hmax, fun P hP => by
    by_contra hn
    have hle : P ≤ C := by
      intro t ht
      by_contra ht'
      have : IsUnit t := hunit _ ht'
      exact hP.ne_top (P.eq_top_of_isUnit_mem ht this)
    exact hn (hP.eq_of_le hmax.ne_top hle)⟩
  have hfg : C.FG := by
    rw [show C = maximalIdeal T from IsLocalRing.eq_maximalIdeal hmax]
    exact NotJ2.fg_maximalIdeal_of_isJ2 hJT
  obtain ⟨s, hs⟩ := hfg
  have hpre (t : s) : ∃ a : A, f a = (t : T) := by
    apply conductor_mem_range
    change (t : T) ∈ C
    rw [← hs]
    exact Ideal.subset_span t.property
  choose g hg using hpre
  let L : Ideal A := Ideal.span (Set.range g)
  have hLfg : L.FG := Submodule.fg_span (Set.finite_range g)
  have hLC : L.map f = C := by
    rw [Ideal.map_span, ← Set.range_comp]
    convert hs using 2
    ext x
    simp [Function.comp_def, hg]
  have hLI : L ≤ I := by
    rw [hI, ← hLC]
    exact Ideal.le_comap_map
  let J (n : ℕ) : Ideal A := Submodule.comap (LinearMap.mulRight A (π ^ n)) L
  have hJp (n : ℕ) : J n ≤ I := by
    intro x hx
    change x * π ^ n ∈ L at hx
    have hmem : f (x * π ^ n) ∈ C := (hIC _).mp (hLI hx)
    have hu := IsLocalization.map_units T (⟨π ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers π)
    obtain ⟨u, hu⟩ := hu
    rw [map_mul, ← hu] at hmem
    have hm := C.mul_mem_right (↑u⁻¹ : T) hmem
    rw [mul_assoc, Units.mul_inv, mul_one] at hm
    exact (hIC _).mpr hm
  have hmono : Monotone J := monotone_nat_of_le_succ fun n x hx => by
    change x * π ^ n ∈ L at hx
    change x * π ^ (n + 1) ∈ L
    rw [pow_succ, ← mul_assoc]
    exact L.mul_mem_right _ hx
  have hcover (x : A) (hx : x ∈ I) : ∃ n, x ∈ J n := by
    have hx' : f x ∈ L.map f := by rw [hLC]; exact (hIC _).mp hx
    obtain ⟨⟨⟨a, ha⟩, d⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers π) T).mp hx'
    obtain ⟨n, hn⟩ := d.property
    change π ^ n = d.val at hn
    refine ⟨n, ?_⟩
    change x * π ^ n ∈ L
    rwa [show x * π ^ n = a from hinj (by rw [map_mul, hn]; exact he)]
  have hdiv (n : ℕ) (x : A) (hx : x ∈ I) : ∃ y ∈ I, y * π ^ n = x := by
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units T (⟨π ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers π)
    have hem : f x * ↑u⁻¹ ∈ C := C.mul_mem_right _ ((hIC _).mp hx)
    obtain ⟨y, hy⟩ := conductor_mem_range hem
    refine ⟨y, ?_, hinj ?_⟩
    · rw [hI]
      change f y ∈ C
      rwa [hy]
    · change f (y * π ^ n) = f x
      rw [map_mul, hy, ← hu, mul_assoc]
      simp
  by_contra hne
  refine NotJ2.not_isJ2_of_chain_ne I J hmono hJp hcover (fun n h => ?_) hJA
  have hIL : I ≤ L := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hdiv n x hx
    have : y ∈ J n := h ▸ hy
    exact this
  have hIFG : I.FG := (le_antisymm hIL hLI) ▸ hLfg
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {π}) I hIFG
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hdiv 1 x hx
    rw [pow_one]
    rw [mul_comm y π]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) hy
  · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hπ

private theorem uc_of_conductor [IsLocalRing A] {S : Submonoid A} [IsLocalization S T]
    (hinj : Function.Injective (algebraMap A T))
    (hJA : IsJ2 A) (hJT : IsJ2 T) (hUC : IsUniversallyCatenaryRing T)
    (hpair : ∀ a b : A, (∃ d : S, d.val ∈ Ideal.span {a, b}) → a ∣ b ∨ b ∣ a) :
    IsUniversallyCatenaryRing A := by
  by_cases hs : Function.Surjective (algebraMap A T)
  · exact hUC.of_ringEquiv (RingEquiv.ofBijective _ ⟨hinj, hs⟩).symm
  have hcomp (a : A) (d : S) : a ∣ d.val ∨ d.val ∣ a :=
    hpair a d.val ⟨d, Ideal.subset_span (by simp)⟩
  let I := (conductor A T).comap (algebraMap A T)
  obtain ⟨hp, hdvr⟩ := conductor_quotient_dvr hinj hJA hs hcomp hpair
  let : I.IsPrime := hp
  let : IsDiscreteValuationRing (A ⧸ I) := hdvr
  have hmax := conductor_maximal hinj hcomp hs
  have hunit := fun t (ht : t ∉ conductor A T) => isUnit_of_not_mem_conductor hinj hcomp ht
  obtain ⟨π, hπ, hloc⟩ := away_of_conductor_dvr (S := S) hinj hmax hunit (I := I) rfl
  let : IsLocalization.Away π T := hloc
  have hzero : I = ⊥ := conductor_comap_eq_bot hinj hπ hJA hJT hmax hunit rfl
  have hD : IsUniversallyCatenaryRing (A ⧸ I) := by
    refine UCPrufer.isUniversallyCatenaryRing_of_locallyChain ?_ fun q hq => ?_
    · rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)
    · let : q.IsPrime := hq
      let : ValuationRing (Localization.AtPrime q) := NotJ2.valuationRing_localization_atPrime q
      exact UCPrufer.locallyChain_of_valuationRing q
  exact hD.of_ringEquiv ((Ideal.quotEquivOfEq hzero).trans (RingEquiv.quotientBot A))

end Conductor

private theorem uc_localization (hJ : IsJ2 R) (hf : P_79.left R)
    (hUC : IsUniversallyCatenaryRing (FractionRing R))
    (p : Ideal R) [p.IsPrime] : IsUniversallyCatenaryRing (Localization.AtPrime p) := by
  let Q := FractionRing R
  let A := Localization.AtPrime p
  let M := p.primeCompl
  let N := M ⊔ R⁰
  let T := Localization N
  let : Algebra A T := IsLocalization.localizationAlgebraOfSubmonoidLe A T M N le_sup_left
  let : Algebra Q T := IsLocalization.localizationAlgebraOfSubmonoidLe Q T R⁰ N le_sup_right
  let : IsScalarTower R A T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A T M N le_sup_left
  let : IsScalarTower R Q T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le Q T R⁰ N le_sup_right
  have : IsLocalization (N.map (algebraMap R Q)) T :=
    IsLocalization.isLocalization_of_submonoid_le Q T R⁰ N le_sup_right
  have hUT := hUC.of_isLocalization (N.map (algebraMap R Q)) T
  have hJT := hJ.of_isLocalization N T
  have hJA := hJ.of_isLocalization M A
  let f := algebraMap R A
  let S := R⁰.map f
  have hS : S ≤ A⁰ := IsLocalization.map_nonZeroDivisors_le M A
  have : IsLocalization (N.map f) T :=
    IsLocalization.isLocalization_of_submonoid_le A T M N le_sup_left
  have : IsLocalization S T := by
    let T' := Localization S
    have hl : IsLocalization (N.map f) T' := by
      refine IsLocalization.isLocalization_of_is_exists_mul_mem T' S (N.map f)
        (Submonoid.monotone_map le_sup_right) ?_
      rintro ⟨_, x, hx, rfl⟩
      obtain ⟨m, hm, d, hd, rfl⟩ := Submonoid.mem_sup.mp hx
      obtain ⟨u, hu⟩ := IsLocalization.map_units A ⟨m, hm⟩
      refine ⟨↑u⁻¹, d, hd, ?_⟩
      change f d = ↑u⁻¹ * f (m * d)
      rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    exact IsLocalization.isLocalization_of_algEquiv _ (IsLocalization.algEquiv (N.map f) T' T)
  refine uc_of_conductor (S := S) (IsLocalization.injective T hS) hJA hJT hUT fun a b hd => ?_
  obtain ⟨⟨_, d, hd, rfl⟩, hmem⟩ := hd
  exact dvd_total_after_localizing (M := M) hf a b ⟨d, hd⟩ hmem

end J2FPF

/-- A commutative J-2 left FPF ring is universally catenary. -/
@[dart_ring_theorem]
theorem T_101786 {R : Type u} [Ring R] (h : P_134 R ∧ P_79.left R) : P_132 R := by
  obtain ⟨⟨hc, hJ⟩, hf⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, isUniversallyCatenaryRing_of_localization_atPrime (fun p _ => ?_)⟩
  exact J2FPF.uc_localization hJ hf (J2FPF.uc_fractionRing hJ hf) p

/-- The right FPF form of `T_101786`. -/
theorem T_101786_right {R : Type u} [Ring R] (h : P_134 R ∧ P_79.right R) : P_132 R :=
  T_101786 ⟨h.1, (RingProperty.left_iff_right_of_isMulCommutative h.1.1).mpr h.2⟩

end DartLean
