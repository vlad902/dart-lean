module

public import DartLean.Slop.CommutativeAlgebra.LciCompletionIdeal

@[expose] public section

/-! # Complete intersections and hyperplane sections

`isCompleteIntersectionLocalRing_of_quotient`: if `x ∈ 𝔪 ∖ 𝔪²` is a nonzerodivisor of the
Noetherian local ring `R` and `R ⧸ xR` is a complete intersection, then so is `R`.

The numeric definition `ε₁ + dim = μ(𝔪)` (mathlib PR #46236) reduces this to
`ε₁(R) ≤ ε₁(R/xR)` (dimension and embedding dimension both drop by one).  Pass to the completion
`C = R̂` (`AdicCompletion.epsilon1_eq`, and `epsilon1_eq_of_flat` for `R/xR → C/xC`), present
`C = S/I` with `S` regular local (Cohen), lift `x` to `s ∈ 𝔪_S ∖ 𝔪_S²`, and compare the
formulas `ε₁ + dim S = μ(ker) + μ(𝔪)` for `S ↠ C` and `S ↠ C/xC`: the kernel of the latter is
`I + sS`, and `μ(I + sS) = μ(I') + 1 ≥ μ(I) + 1`, where `I'` is the image of `I` in `S/sS`
(Nakayama, using that `s` is regular modulo `I`). -/

namespace DartLean

open IsLocalRing

universe u

namespace LciHyperplane

/-- **Nakayama with a regular element.**  If `s ∈ 𝔪_S` and `s·t ∈ I ⟹ t ∈ I`, then
`μ(I) ≤ μ(I·(S/sS))`. -/
theorem spanFinrank_le_spanFinrank_map {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (I : Ideal S) {s : S} (hsm : s ∈ maximalIdeal S)
    (hreg : ∀ t, s * t ∈ I → t ∈ I) :
    I.spanFinrank ≤ (I.map (Ideal.Quotient.mk (Ideal.span {s}))).spanFinrank := by
  classical
  set K := Ideal.span {s}
  set mk := Ideal.Quotient.mk K
  set I' := I.map mk
  have hfg : I'.FG := I'.fg_of_isNoetherianRing
  set G := I'.generators
  have hGfin : G.Finite := Submodule.FG.finite_generators hfg
  have hGspan : Ideal.span G = I' := I'.span_generators
  have hGmem : ∀ y ∈ G, y ∈ I' := fun y hy => hGspan ▸ Ideal.subset_span hy
  have hlift : ∀ y : S ⧸ K, ∃ a : S, y ∈ I' → a ∈ I ∧ mk a = y := by
    intro y
    by_cases hy : y ∈ I'
    · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).1 hy
      exact ⟨a, fun _ => ⟨ha, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose lift hlift using hlift
  set L := lift '' G
  set I₀ := Ideal.span L
  have hI₀ : I₀ ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact (hlift y (hGmem y hy)).1
  have hmapI₀ : I₀.map mk = I' := by
    rw [Ideal.map_span, ← hGspan]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [(hlift z (hGmem z hz)).2]
      exact hz
    · intro hy
      exact ⟨lift y, ⟨y, hy, rfl⟩, (hlift y (hGmem y hy)).2⟩
  have hle : I ≤ I₀ ⊔ maximalIdeal S • I := by
    intro a ha
    have h2 : a ∈ (I₀.map mk).comap mk := by
      change mk a ∈ I₀.map mk
      rw [hmapI₀]
      exact Ideal.mem_map_of_mem mk ha
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h2
    obtain ⟨i₀, hi₀, k, hk, hik⟩ := Submodule.mem_sup.1 h2
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hk
    have ht : t ∈ I := by
      refine hreg t ?_
      have : t * s = a - i₀ := by rw [← hik]; ring
      rw [mul_comm, this]
      exact Ideal.sub_mem _ ha (hI₀ hi₀)
    refine Submodule.mem_sup.2 ⟨i₀, hi₀, s • t, Submodule.smul_mem_smul hsm ht, ?_⟩
    rw [← hik, smul_eq_mul, mul_comm]
  have hjac : maximalIdeal S ≤ Ring.jacobson S :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge
  have hII₀ : I ≤ I₀ :=
    Submodule.le_of_le_smul_of_le_jacobson I.fg_of_isNoetherianRing hjac hle
  have hEq : I = I₀ := le_antisymm hII₀ hI₀
  calc I.spanFinrank = I₀.spanFinrank := by rw [← hEq]
    _ ≤ L.ncard := Submodule.spanFinrank_span_le_ncard_of_finite (hGfin.image _)
    _ ≤ G.ncard := Set.ncard_image_le hGfin
    _ = I'.spanFinrank := Submodule.FG.generators_ncard hfg

/-- **The core inequality, for a quotient of a regular local ring.**  If `S` is regular local,
`f : S ↠ C`, and `x ∈ 𝔪_C ∖ 𝔪_C²` is a nonzerodivisor, then `ε₁(C) ≤ ε₁(C/xC)`. -/
theorem epsilon1_le_of_surjective {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C] (f : S →+* C)
    (hf : Function.Surjective f) {x : C} (hxm : x ∈ maximalIdeal C)
    (hx2 : x ∉ maximalIdeal C ^ 2) (hreg : ∀ y, x * y = 0 → y = 0)
    [IsLocalRing (C ⧸ Ideal.span {x})] :
    epsilon1 C ≤ epsilon1 (C ⧸ Ideal.span {x}) := by
  classical
  obtain ⟨s, hs⟩ := hf x
  set I := RingHom.ker f
  set K := Ideal.span {s}
  let g : S →+* C ⧸ Ideal.span {x} := (Ideal.Quotient.mk _).comp f
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hmapK : K.map f = Ideal.span {x} := by
    rw [Ideal.map_span, Set.image_singleton, hs]
  have hker : RingHom.ker g = I ⊔ K := by
    have h1 : RingHom.ker g = (Ideal.span {x}).comap f := by
      rw [← RingHom.comap_ker, Ideal.mk_ker]
    rw [h1, ← hmapK, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_comm]
  have hsm : s ∈ maximalIdeal S := by
    by_contra h
    have hu : IsUnit s := by simpa [mem_maximalIdeal, mem_nonunits_iff] using h
    exact (mem_maximalIdeal x).1 hxm (hs ▸ hu.map f)
  have hs2 : s ∉ maximalIdeal S ^ 2 := by
    intro h
    apply hx2
    rw [← map_maximalIdeal_of_surjective f hf, ← Ideal.map_pow, ← hs]
    exact Ideal.mem_map_of_mem f h
  -- the two `ε₁` formulas
  have e1 := epsilon1_add_ringKrullDim_eq_spanFinrank_add_spanFinrank_of_surjective S C f hf
  have e2 := epsilon1_add_ringKrullDim_eq_spanFinrank_add_spanFinrank_of_surjective S
    (C ⧸ Ideal.span {x}) g hg
  rw [hker] at e2
  -- `μ(𝔪_C) = μ(𝔪_{C/x}) + 1`
  have hcomapC : maximalIdeal C =
      (maximalIdeal (C ⧸ Ideal.span {x})).comap (Ideal.Quotient.mk _) := by
    have : ((maximalIdeal (C ⧸ Ideal.span {x})).comap (Ideal.Quotient.mk _)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    exact (IsLocalRing.eq_maximalIdeal this).symm
  have e3 := spanFinrank_comap C x _ _ hcomapC hxm (by rwa [← pow_two])
  -- `μ(I + sS) = μ(I') + 1`
  have hJ : I ⊔ K = ((I ⊔ K).map (Ideal.Quotient.mk K)).comap (Ideal.Quotient.mk K) := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_assoc, sup_idem]
  have hJm : I ⊔ K ≤ maximalIdeal S := by
    rw [← hker]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g)
  have e4 := spanFinrank_comap S s _ _ hJ hsm (fun h => hs2 (by
    rw [pow_two]; exact Ideal.mul_mono_right hJm h))
  -- `μ(I) ≤ μ(I')`
  have hmapJ : (I ⊔ K).map (Ideal.Quotient.mk K) = I.map (Ideal.Quotient.mk K) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq]
  have hreg' : ∀ t, s * t ∈ I → t ∈ I := by
    intro t ht
    rw [RingHom.mem_ker, map_mul, hs] at ht
    exact hreg _ ht
  have e5 : I.spanFinrank ≤ (I.map (Ideal.Quotient.mk K)).spanFinrank :=
    spanFinrank_le_spanFinrank_map I hsm hreg'
  rw [hmapJ] at e4
  -- arithmetic
  rw [← (isRegularLocalRing_iff S).mp ‹_›] at e1 e2
  have e1' : epsilon1 C + (maximalIdeal S).spanFinrank =
      I.spanFinrank + (maximalIdeal C).spanFinrank := by exact_mod_cast e1
  have e2' : epsilon1 (C ⧸ Ideal.span {x}) + (maximalIdeal S).spanFinrank =
      (I ⊔ K).spanFinrank + (maximalIdeal (C ⧸ Ideal.span {x})).spanFinrank := by
    exact_mod_cast e2
  omega

/-- `x̂ ∉ 𝔪̂²` in the completion when `x ∉ 𝔪²`. -/
theorem algebraMap_notMem_sq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx2 : x ∉ maximalIdeal R ^ 2) :
    algebraMap R (AdicCompletion (maximalIdeal R) R) x ∉
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ 2 := by
  intro h
  apply hx2
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow] at h
  have hle : (maximalIdeal R ^ 2).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) ≤
      RingHom.ker (AdicCompletion.evalₐ (maximalIdeal R) 2 :
        AdicCompletion (maximalIdeal R) R →+* R ⧸ maximalIdeal R ^ 2) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change AdicCompletion.evalₐ (maximalIdeal R) 2
      (algebraMap R (AdicCompletion (maximalIdeal R) R) r) = 0
    rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  have h1 := hle h
  rw [RingHom.mem_ker] at h1
  change AdicCompletion.evalₐ (maximalIdeal R) 2
    (algebraMap R (AdicCompletion (maximalIdeal R) R) x) = 0 at h1
  rwa [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h1

/-- **Hyperplane sections of complete intersections**: if `x ∈ 𝔪 ∖ 𝔪²` is a nonzerodivisor of
the Noetherian local ring `R` and `R ⧸ xR` is a complete intersection, so is `R`. -/
theorem isCompleteIntersectionLocalRing_of_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hxm : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hreg : x ∈ nonZeroDivisors R)
    (hci : IsCompleteIntersectionLocalRing (R ⧸ Ideal.span {x})) :
    IsCompleteIntersectionLocalRing R := by
  classical
  set I : Ideal R := Ideal.span {x}
  have hne : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).1 hxm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  set C := AdicCompletion (maximalIdeal R) R
  set y := algebraMap R C x
  have hyCm : y ∈ maximalIdeal C := by
    rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ hxm
  have hyC2 : y ∉ maximalIdeal C ^ 2 := algebraMap_notMem_sq hx2
  have hregC : ∀ z : C, y * z = 0 → z = 0 := by
    have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) hreg
    intro z hz
    have h1 : x • z = x • (0 : C) := by rw [smul_zero, Algebra.smul_def]; exact hz
    exact hr h1
  set J : Ideal C := I.map (algebraMap R C)
  have hJ : J = Ideal.span {y} := by
    rw [show J = (Ideal.span {x}).map (algebraMap R C) from rfl, Ideal.map_span,
      Set.image_singleton]
  have hneY : Ideal.span {y} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal _).1 hyCm
  have hneJ : J ≠ ⊤ := hJ ▸ hneY
  have : Nontrivial (C ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hneJ
  have : IsLocalRing (C ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Nontrivial (C ⧸ Ideal.span {y}) := Ideal.Quotient.nontrivial_iff.mpr hneY
  have : IsLocalRing (C ⧸ Ideal.span {y}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  -- the core inequality in the completion
  obtain ⟨S, _, _, f, hf, -⟩ := exist_isRegularLocalRing_surjective_adicCompletion_ker_le R
  have hcore : epsilon1 C ≤ epsilon1 (C ⧸ Ideal.span {y}) :=
    epsilon1_le_of_surjective f hf hyCm hyC2 hregC
  let eJ : (C ⧸ J) ≃+* (C ⧸ Ideal.span {y}) := Ideal.quotEquivOfEq hJ
  -- flat comparison `R/xR → C/xC`
  have hflat : (algebraMap (R ⧸ I) (C ⧸ J)).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).toLinearEquiv
  have hcomp : (algebraMap (R ⧸ I) (C ⧸ J)).comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp (algebraMap R C) := RingHom.ext fun r => rfl
  have hmax : maximalIdeal (C ⧸ J) =
      (maximalIdeal (R ⧸ I)).map (algebraMap (R ⧸ I) (C ⧸ J)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      Ideal.map_map, hcomp, ← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have hcomapR : maximalIdeal R = (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).symm
  have hcomapC : maximalIdeal C =
      (maximalIdeal (C ⧸ Ideal.span {y})).comap (Ideal.Quotient.mk _) :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).symm
  have hμR := spanFinrank_comap R x _ _ hcomapR hxm (by rwa [← pow_two])
  have hμC := spanFinrank_comap C y _ _ hcomapC hyCm (by rwa [← pow_two])
  have hμCJ : (maximalIdeal (C ⧸ J)).spanFinrank =
      (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank := by
    rw [← map_ringEquiv_maximalIdeal eJ, Ideal.spanFinrank_map_eq_of_ringEquiv]
  have hμRC : (maximalIdeal C).spanFinrank = (maximalIdeal R).spanFinrank :=
    AdicCompletion.spanFinrank_maximalIdeal_eq
  have hμ : (maximalIdeal (C ⧸ J)).spanFinrank = (maximalIdeal (R ⧸ I)).spanFinrank := by
    omega
  have hε : epsilon1 (C ⧸ J) = epsilon1 (R ⧸ I) := epsilon1_eq_of_flat _ _ _ hflat hmax hμ
  have hεJ : epsilon1 (C ⧸ J) = epsilon1 (C ⧸ Ideal.span {y}) := epsilon1_eq_of_ringEquiv eJ
  have hεC : epsilon1 C = epsilon1 R := AdicCompletion.epsilon1_eq R
  have hle : epsilon1 R ≤ epsilon1 (R ⧸ I) := by omega
  -- dimensions
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hreg) hxm
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ I) = d := by
    generalize hn : ringKrullDim (R ⧸ I) = n
    induction n with
    | bot => exact absurd hn ringKrullDim_ne_bot
    | coe n =>
        induction n with
        | top => exact absurd hn ringKrullDim_ne_top
        | coe n => exact ⟨n, rfl⟩
  have hci' := (isCompleteIntersectionLocalRing_def (R ⧸ I)).mp hci
  rw [hd] at hci' hdim
  have hci'' : epsilon1 (R ⧸ I) + d = (maximalIdeal (R ⧸ I)).spanFinrank := by
    exact_mod_cast hci'
  have hge := epsilon1_add_ringKrullDim_ge R
  rw [← hdim] at hge
  have hge' : (maximalIdeal R).spanFinrank ≤ epsilon1 R + (d + 1) := by exact_mod_cast hge
  rw [isCompleteIntersectionLocalRing_def, ← hdim]
  have : epsilon1 R + (d + 1) = (maximalIdeal R).spanFinrank := by omega
  exact_mod_cast this

end LciHyperplane

end DartLean
