module

public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import DartLean.Slop.Completion.LinearCompactPerfect
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Excellence.J2LocalDomainCone
public import DartLean.Slop.Completion.MarotLifting
public import DartLean.Slop.Completion.AdicCompletionLinearlyCompact

@[expose] public section

/-! # J-2 linearly compact domains are Noetherian

Shared statements for J-2 ∧ linearly compact ∧ domain ⟹ Noetherian and the rules
built on it (`T_101267`, `T_101268`: every `R ⧸ p` of a J-2 linearly compact ring is a complete
Noetherian local domain).

* `J2LC.eq_bot_of_isJ2_of_le_maximalIdeal_mul` (no linear compactness): let `(D, 𝔪)` be a J-2
  local domain and `I` an ideal with (a) `I = 𝔪 I`, (b) `D ⧸ I` Noetherian, (c) `D ⧸ I`
  complete for the `𝔪`-adic topology.  Then `I = 0`.  Cone reduction here; the rest is `J2LocalDomain.false_of_cone`
  (`J2LocalDomainCone.lean`).  (c) is used only through "`D ⧸ P` is universally Japanese for every
  prime `P ⊇ I`".
* `J2LC.isLocalRing_of_P_170` — a linearly compact domain is local.
* `J2LC.isAdicComplete_quotient_iInf_pow` — for a linearly compact local ring, `D ⧸ 𝔪^ω`
  (`𝔪^ω = ⋂ₙ 𝔪ⁿ`) is `𝔪`-adically complete; with J-2 it is Noetherian
  (`J2LC.isNoetherianRing_quotient_iInf_pow`).
* `J2LC.iInf_pow_le_mul` — hypothesis (a) for `I = 𝔪^ω`: `I/𝔪I` is a linearly compact vector space
  over `D/𝔪`, hence finite-dimensional; so `D ⧸ 𝔪I` is Noetherian and Krull's intersection theorem
  in it gives `I ⊆ 𝔪I`.
* `J2LC.iInf_pow_eq_bot_of_isJ2_of_P_170` and the main corollary
  `J2LC.isNoetherianRing_of_isJ2_of_P_170_of_isDomain`: a J-2 linearly compact domain is a
  Noetherian `𝔪`-adically complete local ring (`J2LC.isAdicComplete_of_isJ2_of_P_170_of_isDomain`).
-/

universe u

namespace DartLean

namespace J2LC

open IsLocalRing

variable {D : Type u} [CommRing D]

/-- Reduce a nonzero ideal `I = 𝔪 I` with Noetherian quotient to a prime quotient
in which every nonzero prime contains the nonzero image of `I`. -/
theorem eq_bot_of_isJ2_of_le_maximalIdeal_mul_of_cone [IsDomain D] [IsLocalRing D]
    (hJ : IsJ2 D) (I : Ideal D)
    (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (hcone : ∀ (Q : Ideal D) [Q.IsPrime] [IsLocalRing (D ⧸ Q)],
      let J := I.map (Ideal.Quotient.mk Q)
      IsJ2 (D ⧸ Q) → J ≠ ⊥ → J ≤ maximalIdeal (D ⧸ Q) * J → IsNoetherianRing ((D ⧸ Q) ⧸ J) →
      (∀ P : Ideal (D ⧸ Q), P.IsPrime → P ≠ ⊥ → J ≤ P) → False) : I = ⊥ := by
  by_contra hI0
  obtain ⟨𝔮, ⟨h𝔮p, hI𝔮⟩, hmax⟩ := J2LocalDomain.exists_maximal_prime_of_isJ2 hJ
    {Q : Ideal D | Q.IsPrime ∧ ¬ I ≤ Q} (fun Q hQ => hQ.1)
    ⟨⊥, Ideal.isPrime_bot, fun h => hI0 (le_bot_iff.mp h)⟩
  have : 𝔮.IsPrime := h𝔮p
  set π := Ideal.Quotient.mk 𝔮
  have h𝔮𝔪 : 𝔮 ≤ maximalIdeal D := le_maximalIdeal h𝔮p.ne_top
  have : Nontrivial (D ⧸ 𝔮) := Ideal.Quotient.nontrivial_iff.mpr h𝔮p.ne_top
  have : IsLocalRing (D ⧸ 𝔮) := .of_surjective' π Ideal.Quotient.mk_surjective
  have hmax' : (maximalIdeal D).map π = maximalIdeal (D ⧸ 𝔮) :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact h𝔮𝔪))
  have hJ' : IsJ2 (D ⧸ 𝔮) := IsJ2.of_finiteType hJ
    (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ D 𝔮) (Ideal.Quotient.mkₐ_surjective D 𝔮))
  set I' := I.map π
  have hI'0 : I' ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact hI𝔮
  have ha' : I' ≤ maximalIdeal (D ⧸ 𝔮) * I' := by
    rw [← hmax', ← Ideal.map_mul]; exact Ideal.map_mono ha
  have hb' : IsNoetherianRing ((D ⧸ 𝔮) ⧸ I') := by
    have e := DoubleQuot.quotQuotEquivQuotSup 𝔮 I
    have : IsNoetherianRing (D ⧸ 𝔮 ⊔ I) := isNoetherianRing_of_surjective (D ⧸ I) _
      (Ideal.Quotient.factor le_sup_right) (Ideal.Quotient.factor_surjective le_sup_right)
    exact isNoetherianRing_of_ringEquiv _ e.symm
  refine hcone 𝔮 hJ' hI'0 ha' hb' fun Q' hQ' hQ'0 => ?_
  rw [Ideal.map_le_iff_le_comap]
  by_contra hIQ
  have hQp : (Q'.comap π).IsPrime := Ideal.comap_isPrime Q' π
  have h𝔮Q : 𝔮 ≤ Q'.comap π := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q'.zero_mem
  have heq := hmax _ ⟨hQp, hIQ⟩ h𝔮Q
  apply hQ'0
  rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective Q', heq,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- A J-2 local domain with `I = 𝔪 I` and Noetherian complete quotient `D ⧸ I`
has `I = 0`: after cone reduction, completeness supplies the DVR charts. -/
theorem eq_bot_of_isJ2_of_le_maximalIdeal_mul [IsDomain D] [IsLocalRing D] (hJ : IsJ2 D) (I : Ideal D)
    (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (hc : IsAdicComplete ((maximalIdeal D).map (Ideal.Quotient.mk I)) (D ⧸ I)) : I = ⊥ := by
  refine eq_bot_of_isJ2_of_le_maximalIdeal_mul_of_cone hJ I ha hb fun Q _ _ hJ' hJ0 ha' hb' hcone => ?_
  refine J2LocalDomain.false_of_cone hJ' _ hJ0 ha' hb' (fun P hP hIP => ?_) hcone
  have hle : I ≤ P.comap (Ideal.Quotient.mk Q) := Ideal.map_le_iff_le_comap.mp hIP
  have : (P.comap (Ideal.Quotient.mk Q)).IsPrime := Ideal.comap_isPrime P (Ideal.Quotient.mk Q)
  exact P_139.well_defined (quotientQuotientComapEquiv Q P).symm
    (J2LocalDomain.P_139_quotient I hb hc _ hle)

/-- A linearly compact commutative domain is local. -/
theorem isLocalRing_of_P_170 [IsDomain D] (h : P_170.left D) : IsLocalRing D :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_contra hn
    push Not at hn
    exact LocNonLocal.not_P_170_of_add_eq_one (add_sub_cancel a 1) hn.1 hn.2 h

section Local

variable [IsLocalRing D]

/-- `𝔪^ω = ⋂ₙ 𝔪ⁿ`. -/
noncomputable def omegaIdeal (D : Type u) [CommRing D] [IsLocalRing D] : Ideal D :=
  ⨅ n : ℕ, maximalIdeal D ^ n

theorem omegaIdeal_le_pow (n : ℕ) : omegaIdeal D ≤ maximalIdeal D ^ n := iInf_le _ n

theorem omegaIdeal_le_maximalIdeal : omegaIdeal D ≤ maximalIdeal D := by
  simpa using omegaIdeal_le_pow (D := D) 1

/-- `D ⧸ 𝔪^ω` is `𝔪`-adically separated. -/
theorem isHausdorff_quotient_omegaIdeal :
    IsHausdorff ((maximalIdeal D).map (Ideal.Quotient.mk (omegaIdeal D))) (D ⧸ omegaIdeal D) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, omegaIdeal, Submodule.mem_iInf]
  intro n
  have h := hx n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
  obtain ⟨y, hy, hxy⟩ := h
  rw [Ideal.Quotient.eq] at hxy
  have := (maximalIdeal D ^ n).sub_mem hy (omegaIdeal_le_pow n hxy)
  simpa using this

/-- For a linearly compact local ring, `D ⧸ 𝔪^ω` is `𝔪`-adically complete. -/
theorem isAdicComplete_quotient_omegaIdeal (hLC : P_170.left D) :
    IsAdicComplete ((maximalIdeal D).map (Ideal.Quotient.mk (omegaIdeal D)))
      (D ⧸ omegaIdeal D) :=
  { toIsHausdorff := isHausdorff_quotient_omegaIdeal
    toIsPrecomplete := isPrecomplete_of_P_170 (P_170_left_quotient hLC _) _ }

/-- The quotient of a local ring by an ideal inside `𝔪` is local, with maximal ideal the image
of `𝔪`. -/
theorem isLocalRing_quotient {I : Ideal D} (hI : I ≤ maximalIdeal D) :
    IsLocalRing (D ⧸ I) ∧ ∀ _ : IsLocalRing (D ⧸ I),
      maximalIdeal (D ⧸ I) = (maximalIdeal D).map (Ideal.Quotient.mk I) := by
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal D).ne_top (top_le_iff.mp (h ▸ hI))
  have : Nontrivial (D ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  refine ⟨IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective, fun _ => ?_⟩
  have hmax : ((maximalIdeal D).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa using hI)
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

/-- For a J-2 linearly compact local ring, `D ⧸ 𝔪^ω` is Noetherian. -/
theorem isNoetherianRing_quotient_omegaIdeal (hJ : IsJ2 D) (hLC : P_170.left D) :
    IsNoetherianRing (D ⧸ omegaIdeal D) := by
  obtain ⟨hloc, hmax⟩ := isLocalRing_quotient (omegaIdeal_le_maximalIdeal (D := D))
  have hc := isAdicComplete_quotient_omegaIdeal hLC
  rw [← hmax hloc] at hc
  exact J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete (IsJ2.of_finiteType hJ inferInstance)

/-- An ideal `I` with `D ⧸ I` Noetherian, `I ⊆ 𝔪` and `I/𝔪I` finitely generated: `D ⧸ 𝔪I` is
Noetherian. -/
theorem isNoetherianRing_quotient_mul {I F : Ideal D} (hb : IsNoetherianRing (D ⧸ I))
    (hI : I ≤ maximalIdeal D) (hF : F.FG) (hFI : F ≤ I) (hIF : I ≤ F ⊔ maximalIdeal D * I) :
    IsNoetherianRing (D ⧸ maximalIdeal D * I) := by
  set J := maximalIdeal D * I
  set D' := D ⧸ J
  let π : D →+* D' := Ideal.Quotient.mk J
  set I' : Ideal D' := I.map π
  have hJI : J ≤ I := Ideal.mul_le.mpr fun _ _ _ h => I.mul_mem_left _ h
  -- `D' ⧸ I' ≅ D ⧸ I`
  have hq : IsNoetherianRing (D' ⧸ I') := by
    have e : (D' ⧸ I') ≃+* (D ⧸ I) := DoubleQuot.quotQuotEquivQuotOfLE hJI
    exact isNoetherianRing_of_ringEquiv _ e.symm
  -- `I'` is finitely generated and killed by `I'`
  obtain ⟨s, hs⟩ := hF
  have hI'span : I' = Ideal.span (π '' s) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨f, hf, j, hj, rfl⟩ := Submodule.mem_sup.mp (hIF hx)
      rw [Ideal.mem_comap, map_add, show π j = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hj,
        add_zero]
      rw [← hs] at hf
      have := Ideal.mem_map_of_mem π hf
      rwa [Ideal.map_span] at this
    · rw [← Ideal.map_span, hs]
      exact Ideal.map_mono hFI
  have hsq : I' * I' = ⊥ := by
    rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact Ideal.mul_mono_left hI
  -- `I'` is a Noetherian `D'`-module: it is the image of `(D' ⧸ I')^s`
  have hNI' : IsNoetherian D' I' := by
    have hfg : I'.FG := hI'span ▸ Submodule.fg_span ((Set.Finite.image _ s.finite_toSet))
    have : Module.Finite D' I' := Module.Finite.iff_fg.mpr hfg
    have hT : Module.IsTorsionBySet D' I' (I' : Set D') := fun x ⟨a, ha⟩ => by
      apply Subtype.ext
      have : a * (x : D') ∈ I' * I' := Ideal.mul_mem_mul ha x.property
      rw [hsq] at this
      simpa using this
    let := hT.module
    have : Module.Finite (D' ⧸ I') I' := Module.Finite.of_restrictScalars_finite D' _ _
    have : IsNoetherian (D' ⧸ I') I' := inferInstance
    exact isNoetherian_of_surjective_algebraMap Ideal.Quotient.mk_surjective this
  have : IsNoetherian D' D' := by
    rw [isNoetherian_iff_submodule_quotient I']
    exact ⟨hNI', isNoetherian_of_surjective_algebraMap (S := D' ⧸ I')
      Ideal.Quotient.mk_surjective (inferInstanceAs (IsNoetherian (D' ⧸ I') (D' ⧸ I')))⟩
  exact this

/-- **K1 for `I/𝔪I`.**  In a linearly compact local ring every ideal `I` has `I = F + 𝔪I` with `F ⊆ I`
finitely generated: `I/𝔪I` is a linearly compact vector space over `D/𝔪`, hence
finite-dimensional. -/
theorem exists_fg_sup_mul (hLC : P_170.left D) (I : Ideal D) :
    ∃ F : Ideal D, F.FG ∧ F ≤ I ∧ I ≤ F ⊔ maximalIdeal D * I := by
  classical
  set 𝔪 := maximalIdeal D
  let K : Submodule D ↥I := Submodule.comap (Submodule.subtype I) (𝔪 * I : Ideal D)
  let M := (↥I) ⧸ K
  have hT : Module.IsTorsionBySet D M (𝔪 : Set D) := fun x ⟨a, ha⟩ => by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_comap.mpr (by simpa using Ideal.mul_mem_mul ha y.property)
  let _ : Module (D ⧸ 𝔪) M := hT.module
  let _ : Field (D ⧸ 𝔪) := Ideal.Quotient.field _
  have h1 : IsLinearlyCompact D M :=
    (((p170_left_iff_isLinearlyCompact D).mp hLC).of_le I).of_surjective K.mkQ K.mkQ_surjective
  have h2 : IsLinearlyCompact (D ⧸ 𝔪) M := h1.of_restrictScalars
  have h3 : Module.Finite (D ⧸ 𝔪) M :=
    ((IsSemisimpleModule.finite_tfae (R := D ⧸ 𝔪) (M := I ⧸ K)).out 3 1).mp
      h2.isArtinian_of_isSemisimpleModule
  have : Module.Finite D M := Module.Finite.trans (D ⧸ 𝔪) _
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D) (M := I ⧸ K)
  choose g hg using fun s : I ⧸ K => K.mkQ_surjective s
  refine ⟨Ideal.span ((fun s => (g s : D)) '' (S : Set _)),
    Submodule.fg_span ((S.finite_toSet).image _), ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨s, -, rfl⟩
    exact (g s).property
  · intro x hx
    have hmem : K.mkQ ⟨x, hx⟩ ∈ (Submodule.span D (g '' (S : Set _))).map K.mkQ := by
      rw [Submodule.map_span, ← Set.image_comp]
      have : (K.mkQ ∘ g) = id := funext hg
      rw [this, Set.image_id, hS]
      exact Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : ((⟨x, hx⟩ : I) - y : I) ∈ K := (Submodule.Quotient.eq K).mp hyx.symm
    have hyF : (y : D) ∈ Ideal.span ((fun s => (g s : D)) '' (S : Set _)) := by
      have : (y : D) ∈ (Submodule.span D (g '' (S : Set _))).map (Submodule.subtype I) := ⟨y, hy, rfl⟩
      rw [Submodule.map_span, ← Set.image_comp] at this
      exact this
    have hxy' : x - (y : D) ∈ 𝔪 * I := by simpa using Submodule.mem_comap.mp hxy
    have : x = (y : D) + (x - y) := by ring
    rw [this]
    exact Submodule.add_mem_sup hyF hxy'

/-- **Hypothesis `I ≤ 𝔪 I` of `eq_bot_of_isJ2_of_le_maximalIdeal_mul` for `𝔪^ω`.**  In a J-2 linearly compact local ring,
`𝔪^ω = 𝔪 · 𝔪^ω`. -/
theorem omegaIdeal_le_mul (hJ : IsJ2 D) (hLC : P_170.left D) :
    omegaIdeal D ≤ maximalIdeal D * omegaIdeal D := by
  set I := omegaIdeal D
  set 𝔪 := maximalIdeal D
  obtain ⟨F, hF, hFI, hIF⟩ := exists_fg_sup_mul hLC I
  have hN := isNoetherianRing_quotient_mul (isNoetherianRing_quotient_omegaIdeal hJ hLC)
    omegaIdeal_le_maximalIdeal hF hFI hIF
  have hJ𝔪 : 𝔪 * I ≤ 𝔪 := Ideal.mul_le_right.trans omegaIdeal_le_maximalIdeal
  obtain ⟨hloc, hmax⟩ := isLocalRing_quotient hJ𝔪
  let π : D →+* D ⧸ 𝔪 * I := Ideal.Quotient.mk _
  have hkrull := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := D ⧸ 𝔪 * I) (𝔪.map π)
    (by rw [← hmax hloc]; exact (maximalIdeal.isMaximal _).ne_top)
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change π x = 0
  rw [← Ideal.mem_bot, ← hkrull, Submodule.mem_iInf]
  intro n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem π (omegaIdeal_le_pow n hx)

/-- **Main corollary, local form.**  In a J-2 linearly compact local domain, `⋂ₙ 𝔪ⁿ = 0`. -/
theorem omegaIdeal_eq_bot [IsDomain D] (hJ : IsJ2 D) (hLC : P_170.left D) :
    omegaIdeal D = ⊥ :=
  eq_bot_of_isJ2_of_le_maximalIdeal_mul hJ _ (omegaIdeal_le_mul hJ hLC) (isNoetherianRing_quotient_omegaIdeal hJ hLC)
    (isAdicComplete_quotient_omegaIdeal hLC)

end Local

/-- **A J-2 linearly compact commutative domain is a Noetherian complete local ring** (local form
of the conclusion). -/
theorem isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170 [IsDomain D] (hJ : IsJ2 D)
    (hLC : P_170.left D) :
    ∃ _ : IsLocalRing D, IsNoetherianRing D ∧ IsAdicComplete (maximalIdeal D) D := by
  have hloc := isLocalRing_of_P_170 hLC
  refine ⟨hloc, ?_⟩
  have h0 := omegaIdeal_eq_bot hJ hLC
  have hN := isNoetherianRing_quotient_omegaIdeal hJ hLC
  rw [h0] at hN
  have hN' : IsNoetherianRing D := isNoetherianRing_of_ringEquiv _ (RingEquiv.quotientBot D)
  refine ⟨hN', ?_⟩
  have hH : IsHausdorff (maximalIdeal D) D := by
    refine ⟨fun x hx => ?_⟩
    have : x ∈ omegaIdeal D := by
      rw [omegaIdeal, Submodule.mem_iInf]
      intro n
      have h := hx n
      rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h
    rwa [h0, Ideal.mem_bot] at this
  exact { toIsHausdorff := hH, toIsPrecomplete := isPrecomplete_of_P_170 hLC _ }

/-- **Core.**  A J-2 linearly compact commutative domain is Noetherian. -/
theorem isNoetherianRing_of_isJ2_of_P_170_of_isDomain [IsDomain D] (hJ : IsJ2 D)
    (hLC : P_170.left D) : IsNoetherianRing D :=
  (isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170 hJ hLC).2.1

end J2LC

end DartLean
