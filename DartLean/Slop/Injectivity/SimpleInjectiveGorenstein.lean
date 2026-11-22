module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import MathlibPRs.PR33379.RingTheory.Gorenstein.CohenMacaulay

@[expose] public section

universe u

namespace DartLean

namespace SimpleInjectiveGorenstein

open IsLocalRing CategoryTheory

/-! # Gorenstein rings are simple-injective (T_100422)

* `injective_self_of_maximalIdeal_ann` — a Gorenstein local ring whose maximal ideal annihilates
  a nonzero element (depth `0`) is self-injective: the maximal ideal is associated, hence minimal
  (Cohen–Macaulay), so the ring has Krull dimension `0` and injective dimension `0`.
-/

section Local

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
  [IsGorensteinLocalRing A]

theorem injective_self_of_maximalIdeal_ann {s : A} (hs : s ≠ 0)
    (hm : ∀ x ∈ maximalIdeal A, x * s = 0) : Module.Injective A A := by
  have hCM : IsCohenMacaulayLocalRing A := isCohenMacaulayLocalRing_of_isGorensteinLocalRing A
  have hcolon : maximalIdeal A = Submodule.colon ⊥ {s} := by
    refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
      exact hm x hx
    · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at hx
      by_contra hxm
      have hu : IsUnit x := by simpa using hxm
      exact hs (by simpa using hu.mul_left_cancel (by rw [hx, mul_zero]))
  have hass : maximalIdeal A ∈ associatedPrimes A A :=
    (isAssociatedPrime_iff).mpr ⟨inferInstance, s, hcolon⟩
  rw [associatedPrimes_self_eq_minimalPrimes] at hass
  have hdim0 : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun I hI => by
    have hle : I ≤ maximalIdeal A := le_maximalIdeal hI.ne_top
    have : I = maximalIdeal A := le_antisymm hle (hass.2 ⟨hI, bot_le⟩ hle)
    rw [this]; infer_instance
  have hdim : ringKrullDim A = 0 := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp hdim0
  have hinj := injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing A
  rw [hdim] at hinj
  have : Injective (ModuleCat.of A A) := ((injectiveDimension_eq_zero_iff _).mp hinj).1
  exact Module.injective_module_of_injective_object A A

end Local

section Descent

variable {R : Type u} [CommRing R]

/-- **A self-injective localization is injective over the base**, in Baer form: maps from an
ideal `I` of `R` into `S⁻¹R` extend.  The map extends uniquely to `S⁻¹I`, which is an ideal of the
self-injective ring `S⁻¹R`. -/
theorem baer_of_injective_localization (S : Submonoid R) (A : Type u) [CommRing A] [Algebra R A]
    [IsLocalization S A] [Module.Injective A A] : Module.Baer R A := by
  intro I g
  let IA : Ideal A := I.localized' A S (Algebra.linearMap R A)
  let ι : I →ₗ[R] IA := I.toLocalized' A S (Algebra.linearMap R A)
  let gA : IA →ₗ[R] A := IsLocalizedModule.lift S ι g
    (fun x => IsLocalizedModule.map_units (Algebra.linearMap R A) x)
  let gA' : IA →ₗ[A] A := gA.extendScalarsOfIsLocalization S A
  obtain ⟨h, hh⟩ := (Module.Baer.of_injective ‹_›) IA gA'
  refine ⟨(h.restrictScalars R).comp (Algebra.linearMap R A), fun x hx => ?_⟩
  have h1 := hh (algebraMap R A x) (ι ⟨x, hx⟩).property
  have h2 : gA (ι ⟨x, hx⟩) = g ⟨x, hx⟩ := IsLocalizedModule.lift_apply S ι g _ _
  exact h1.trans h2

/-- Over a Noetherian ring, a single `v ∉ p` kills the whole kernel of `R → R_p`. -/
theorem exists_notMem_mul_eq_zero [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] :
    ∃ v ∉ p, ∀ x : R, algebraMap R (Localization.AtPrime p) x = 0 → v * x = 0 := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian
    (RingHom.ker (algebraMap R (Localization.AtPrime p))) :)
  have hc : ∀ g ∈ G, ∃ m ∈ p.primeCompl, m * g = 0 := fun g hg => by
    have hgK : g ∈ RingHom.ker (algebraMap R (Localization.AtPrime p)) :=
      hG ▸ Submodule.subset_span hg
    obtain ⟨⟨m, hm⟩, hmg⟩ :=
      (IsLocalization.map_eq_zero_iff p.primeCompl _ g).mp (RingHom.mem_ker.mp hgK)
    exact ⟨m, hm, hmg⟩
  choose! c hcp hcg using hc
  refine ⟨∏ g ∈ G, c g, fun hv => ?_, fun x hx => ?_⟩
  · exact (Submonoid.prod_mem p.primeCompl fun g hg => hcp g hg) hv
  · have hxK : x ∈ Submodule.span R (G : Set R) := hG ▸ RingHom.mem_ker.mpr hx
    induction hxK using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c hg
      rw [hk, mul_comm (c g) k, mul_assoc, hcg g hg, mul_zero]
    | zero => rw [mul_zero]
    | add a b _ _ ha hb => rw [mul_add, ha (by simp_all), hb (by simp_all), add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_left_comm, ha (by simp_all), mul_zero]

/-- **A commutative Noetherian Gorenstein ring is (left) simple-injective.**

For `f : T → R` with simple image `R s ≅ R/𝔪`, the maximal ideal `𝔪 = ann s` is associated, so
`R_𝔪` is a Gorenstein local ring of depth `0`, hence self-injective
(`injective_self_of_maximalIdeal_ann`), hence an injective `R`-module
(`baer_of_injective_localization`).  So `T → R → R_𝔪` is multiplication by some `c/u`; clearing
the kernel of `R → R_𝔪` with one `v ∉ 𝔪` gives `v u f(x) = x v c`, and since `R s` is an
`R/𝔪`-vector space, inverting `v u` modulo `𝔪` gives `f(x) = x c'`. -/
theorem P_107_left_of_isGorensteinRing [IsNoetherianRing R] [IsGorensteinRing R] :
    P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  have hK := SimpleInjectiveRules.isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  set s := f ⟨t, htT⟩ with hsdef
  have hKs : LinearMap.range f = Ideal.span {s} :=
    SimpleInjectiveRules.eq_span_of_isAtom hK ⟨_, rfl⟩ hk0
  -- the maximal ideal `ann s`
  set m : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R s) with hmdef
  have hmem : ∀ x : R, x ∈ m ↔ x * s = 0 := fun x => by
    simp [hmdef, LinearMap.toSpanSingleton_apply]
  have hmax : m.IsMaximal := by
    have hr : LinearMap.range (LinearMap.toSpanSingleton R R s) = Ideal.span {s} :=
      (LinearMap.span_singleton_eq_range R R s).symm
    have hsim : IsSimpleModule R (Ideal.span {s}) := hKs ▸ hs
    have : IsSimpleModule R (R ⧸ m) := by
      rw [← hr] at hsim
      exact IsSimpleModule.congr (LinearMap.quotKerEquivRange _)
    exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp this)
  let A := Localization.AtPrime m
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A inferInstance
  have : IsGorensteinLocalRing A := IsGorensteinRing.isGorenstein_localize m inferInstance
  have hs' : algebraMap R A s ≠ 0 := by
    intro h
    obtain ⟨⟨u, hu⟩, hus⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl A s).mp h
    exact hu ((hmem u).mpr hus)
  have hmaxA : ∀ x ∈ maximalIdeal A, x * algebraMap R A s = 0 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m A]
    have : Ideal.map (algebraMap R A) m ≤ LinearMap.ker (LinearMap.toSpanSingleton A A
        (algebraMap R A s)) := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      simp [LinearMap.toSpanSingleton_apply, ← map_mul, (hmem x).mp hx]
    intro x hx
    simpa [LinearMap.toSpanSingleton_apply] using this hx
  have : Module.Injective A A := injective_self_of_maximalIdeal_ann hs' hmaxA
  obtain ⟨G, hG⟩ := baer_of_injective_localization m.primeCompl A T
    ((Algebra.linearMap R A).comp f)
  obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.mk'_surjective m.primeCompl (G 1)
  simp only at hcu
  obtain ⟨v, hv, hvker⟩ := exists_notMem_mul_eq_zero m
  have hkey : ∀ x (hx : x ∈ T), v * (u * f ⟨x, hx⟩ - x * c) = 0 := fun x hx => by
    refine hvker _ ?_
    have h1 : algebraMap R A (f ⟨x, hx⟩) = algebraMap R A x * G 1 := by
      have hGx := hG x hx
      rw [show (algebraMap R A) (f ⟨x, hx⟩) = G x from hGx.symm]
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, G.map_smul]
      rw [Algebra.smul_def]
    rw [map_sub, map_mul, map_mul, h1, ← hcu, mul_left_comm, IsLocalization.mk'_spec',
      sub_self]
  have hvu : v * u ∉ m := fun h => (hmax.isPrime.mem_or_mem h).elim hv u.property
  obtain ⟨z, i, hi, hzi⟩ := hmax.exists_inv hvu
  refine ⟨z * v * c, fun x hx => ?_⟩
  have hfx : f ⟨x, hx⟩ ∈ Ideal.span {s} := hKs ▸ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hfx
  have hi0 : i * f ⟨x, hx⟩ = 0 := by
    rw [← hr, mul_left_comm, (hmem i).mp hi, mul_zero]
  have h1 : f ⟨x, hx⟩ = z * (v * u) * f ⟨x, hx⟩ := by
    rw [← sub_eq_zero, ← one_sub_mul, ← hzi, add_sub_cancel_left, hi0]
  have h2 := hkey x hx
  calc f ⟨x, hx⟩ = z * (v * u) * f ⟨x, hx⟩ := h1
    _ = x * (z * v * c) := by linear_combination z * h2

end Descent

end SimpleInjectiveGorenstein

end DartLean
