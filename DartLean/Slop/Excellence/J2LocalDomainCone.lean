module

public import DartLean.Slop.Excellence.J2LocalDomainHelpers
public import DartLean.Slop.Excellence.J2LocalDomainDVR
public import DartLean.Slop.Excellence.NagataTheorem

@[expose] public section

/-! # J-2 local domains: the cone case

`J2LocalDomain.false_of_cone`: a J-2 local domain `(D, 𝔪)` with a nonzero ideal `I` such that
`I = 𝔪 I`, `D ⧸ I` Noetherian, `D ⧸ P` universally Japanese for every prime `P ⊇ I`, and every
nonzero prime containing `I`, does not exist.  (`J2LC.eq_bot_of_isJ2_of_le_maximalIdeal_mul` reduces to this by passing to
`D ⧸ 𝔮` for a prime `𝔮` maximal among those not containing `I`.)

Proof.  Take `0 ≠ a ∈ I` and `P` minimal over `aD`, so `I ⊆ P` and `PA = √(aA)` in `A = D_P`.
`exists_notMem_pow_of_isJ2` gives `a ∉ (PA)ⁿ`, hence `IA ≠ PA · IA`.  If `P = 𝔪` this
contradicts `I = 𝔪 I`.  Otherwise `B = D ⧸ P` is not a field and `exists_dvr` (inside
`κ(P) = Frac B`) gives `B'' = B[s] ⊆ κ(P)` and `𝔓 ⊇ 𝔪 B''` with `B''_𝔓` a DVR.  Lift `s` to
`A`, put `D'' = D[lifts] ⊆ A`, `ρ : D'' ↠ B''` the residue map, `𝔔 = ρ⁻¹ 𝔓`, `Λ = D''_𝔔` and
`p = ker (Λ ↠ B''_𝔓)`.  Then `Λ` is J-2, `Λ ⧸ p` is a DVR, `Λ ⧸ IΛ` is Noetherian, `IΛ = 𝔐_Λ IΛ`,
and `IΛ ≠ p IΛ` (map `Λ → A`, which sends `p` into `PA`).  `false_of_layer` concludes.
-/

universe u

namespace DartLean

namespace J2LocalDomain

open IsLocalRing

theorem le_pow_mul_of_le_mul {R : Type*} [CommRing R] {𝔪 J : Ideal R} (h : J ≤ 𝔪 * J) :
    ∀ n : ℕ, J ≤ 𝔪 ^ n * J
  | 0 => by simp
  | n + 1 => (le_pow_mul_of_le_mul h n).trans (by
      rw [pow_succ, mul_assoc]; exact Ideal.mul_mono_right h)

variable {D : Type u} [CommRing D]

/-- **A Noetherian complete local ring is universally Japanese** (Nagata's theorem with
Stacks 032W for its prime quotients). -/
theorem P_139_of_isAdicComplete (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : P_139 R := by
  refine P_139_of_isN2_quotient R fun q hq => ?_
  have : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hq.ne_top
  have : IsLocalRing (R ⧸ q) := .of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal (R ⧸ q)) (R ⧸ q) := isAdicComplete_quotient q
  exact isN2_of_isAdicComplete (R ⧸ q)

/-- If `D ⧸ I` is a Noetherian ring complete for the image of `𝔪`, then `D ⧸ P` is universally
Japanese for every prime `P ⊇ I`. -/
theorem P_139_quotient [IsLocalRing D] (I : Ideal D) (hb : IsNoetherianRing (D ⧸ I))
    (hc : IsAdicComplete ((maximalIdeal D).map (Ideal.Quotient.mk I)) (D ⧸ I))
    (P : Ideal D) [P.IsPrime] (hIP : I ≤ P) : P_139 (D ⧸ P) := by
  have hI𝔪 : I ≤ maximalIdeal D := hIP.trans (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
  have : Nontrivial (D ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hIP)
  have : IsLocalRing (D ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal D).map (Ideal.Quotient.mk I) = maximalIdeal (D ⧸ I) :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI𝔪))
  rw [hmax] at hc
  set J := P.map (Ideal.Quotient.mk I)
  have hJ : J.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hIP)
  have : Nontrivial ((D ⧸ I) ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ.ne_top
  have : IsLocalRing ((D ⧸ I) ⧸ J) :=
    .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal ((D ⧸ I) ⧸ J)) ((D ⧸ I) ⧸ J) := isAdicComplete_quotient J
  exact P_139.well_defined (DoubleQuot.quotQuotEquivQuotOfLE hIP)
    (P_139_of_isAdicComplete ((D ⧸ I) ⧸ J))

/-- If `P` is minimal over `aD`, then in `A = D_P` every element of `PA` has a power divisible
by `a`. -/
theorem dvd_pow_of_mem_minimalPrimes {P : Ideal D} [P.IsPrime] {a : D}
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) :
    ∀ x ∈ maximalIdeal (Localization.AtPrime P),
      ∃ q : ℕ, algebraMap D (Localization.AtPrime P) a ∣ x ^ q := by
  set A := Localization.AtPrime P
  set f := algebraMap D A
  intro x hx
  by_contra! h
  have hxr : x ∉ (Ideal.span {f a}).radical := by
    rintro ⟨q, hq⟩
    exact h q (Ideal.mem_span_singleton.mp hq)
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxr
  push Not at hxr
  obtain ⟨Q', ⟨hQ'a, hQ'p⟩, hxQ'⟩ := hxr
  set Q := Ideal.comap f Q'
  have hQp : Q.IsPrime := Ideal.comap_isPrime f Q'
  have haQ : a ∈ Q := by
    rw [Ideal.mem_comap]; exact hQ'a (Ideal.mem_span_singleton_self _)
  have hQP : Q ≤ P := by
    have h1 : Q' ≤ maximalIdeal A := le_maximalIdeal hQ'p.ne_top
    have h2 := Ideal.comap_mono (f := f) h1
    exact h2.trans_eq Localization.AtPrime.under_maximalIdeal
  have hPQ : P ≤ Q :=
    hP.2 ⟨hQp, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact haQ⟩ hQP
  have hQ'eq : Q' = maximalIdeal A := by
    rw [← IsLocalization.map_under P.primeCompl A Q', show Ideal.under D Q' = P from
      le_antisymm hQP hPQ, Localization.AtPrime.map_eq_maximalIdeal]
  exact hxQ' (hQ'eq ▸ hx)

/-- **The final step of `false_of_cone`**, with all rings abstract (this keeps instance paths
uniform).  `Λ = D''_𝔔` (`𝔔 = ρ⁻¹ 𝔓`) maps onto the DVR `V = B''_𝔓`; `ι : D'' → A` extends to
`θ : Λ → A` sending `ker (Λ → V)` into `𝔪_A`, so the rank condition `IA ≠ 𝔪_A · IA` lifts to
`IΛ ≠ p IΛ`; then `false_of_layer_of_surjective`. -/
theorem final_step {D D'' B'' A Λ V : Type u} [CommRing D] [IsLocalRing D] [CommRing D'']
    [CommRing B''] [IsDomain B''] [CommRing A] [IsLocalRing A] [CommRing Λ] [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V]
    (hJ : IsJ2 D) [Algebra D D''] (hft : Algebra.FiniteType D D'')
    (I : Ideal D) (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (ρ : D'' →+* B'') (hρ : Function.Surjective ρ) (𝔓 : Ideal B'') [𝔓.IsPrime]
    [Algebra B'' V] [IsLocalization.AtPrime V 𝔓]
    [Algebra D'' Λ] [IsLocalization.AtPrime Λ (𝔓.comap ρ)]
    (hρI : ∀ i ∈ I, ρ (algebraMap D D'' i) = 0)
    (hρ𝔪 : ∀ m ∈ maximalIdeal D, ρ (algebraMap D D'' m) ∈ 𝔓)
    (ι : D'' →+* A) (hιu : ∀ e, ρ e ∉ 𝔓 → IsUnit (ι e))
    (hι0 : ∀ d, ρ d = 0 → ι d ∈ maximalIdeal A)
    (hrankA : ¬ I.map (ι.comp (algebraMap D D'')) ≤
      maximalIdeal A * I.map (ι.comp (algebraMap D D''))) : False := by
  set 𝔔 := 𝔓.comap ρ
  have : IsLocalRing Λ := IsLocalization.AtPrime.isLocalRing Λ 𝔔
  have hJΛ : IsJ2 Λ := (IsJ2.of_finiteType hJ hft).of_isLocalization 𝔔.primeCompl Λ
  -- `φ : Λ ↠ V`
  have hφu : ∀ e : 𝔔.primeCompl, IsUnit ((algebraMap B'' V).comp ρ e) := fun e =>
    IsLocalization.map_units V (⟨ρ e, e.property⟩ : 𝔓.primeCompl)
  let φ : Λ →+* V := IsLocalization.lift (M := 𝔔.primeCompl) hφu
  have hφ : ∀ d, φ (algebraMap D'' Λ d) = algebraMap B'' V (ρ d) := fun d =>
    IsLocalization.lift_eq hφu d
  have hφmk : ∀ d (e : 𝔔.primeCompl), φ (IsLocalization.mk' Λ d e) * algebraMap B'' V (ρ e) =
      algebraMap B'' V (ρ d) := fun d e => by
    rw [← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl y
    obtain ⟨d, rfl⟩ := hρ b
    obtain ⟨e, he⟩ := hρ t
    have he' : e ∈ 𝔔.primeCompl := by
      change ρ e ∉ 𝔓; rw [he]; exact t.property
    refine ⟨IsLocalization.mk' Λ d ⟨e, he'⟩, ?_⟩
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← he]
    exact (hφmk d ⟨e, he'⟩).symm
  set fΛ := (algebraMap D'' Λ).comp (algebraMap D D'')
  set 𝔦 := I.map fΛ
  have h𝔦p : 𝔦 ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro i hi
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hφ, hρI i hi, map_zero]
  have hN : IsNoetherianRing (Λ ⧸ 𝔦) := by
    set I'' : Ideal D'' := I.map (algebraMap D D'')
    have h𝔦 : 𝔦 = I''.map (algebraMap D'' Λ) := by rw [Ideal.map_map]
    have : Algebra.FiniteType D (D'' ⧸ I'') :=
      Algebra.FiniteType.trans hft (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ D'' I'')
        (Ideal.Quotient.mkₐ_surjective D'' I''))
    have : Algebra.FiniteType (D ⧸ I) (D'' ⧸ I'') :=
      Algebra.FiniteType.of_restrictScalars_finiteType D (D ⧸ I) (D'' ⧸ I'')
    have : IsNoetherianRing (D'' ⧸ I'') := Algebra.FiniteType.isNoetherianRing (D ⧸ I) _
    rw [h𝔦]
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (D'' ⧸ I'') 𝔔.primeCompl)
      (Λ ⧸ I''.map (algebraMap D'' Λ)) this
  have hdiv : 𝔦 ≤ maximalIdeal Λ * 𝔦 := by
    have h1 : 𝔦 ≤ (maximalIdeal D).map fΛ * 𝔦 := by
      rw [← Ideal.map_mul]; exact Ideal.map_mono ha
    refine h1.trans (Ideal.mul_mono_left ?_)
    rw [Ideal.map_le_iff_le_comap]
    intro m hm
    rw [Ideal.mem_comap, RingHom.comp_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff Λ 𝔔]
    exact hρ𝔪 m hm
  -- `θ : Λ → A`
  let θ : Λ →+* A := IsLocalization.lift (M := 𝔔.primeCompl) (g := ι) fun e => hιu e e.property
  have hθ : ∀ d, θ (algebraMap D'' Λ d) = ι d := fun d => IsLocalization.lift_eq _ d
  have hθD : θ.comp fΛ = ι.comp (algebraMap D D'') := by
    ext d; simp only [fΛ, RingHom.comp_apply, hθ]
  have hθp : (RingHom.ker φ).map θ ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨⟨d, e⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔔.primeCompl x
    rw [RingHom.mem_ker] at hx
    have hd : ρ d = 0 := by
      have h1 := hφmk d e
      rw [hx, zero_mul, eq_comm] at h1
      exact (IsLocalization.injective V 𝔓.primeCompl_le_nonZeroDivisors)
        (by rw [h1, map_zero])
    have h2 : θ (IsLocalization.mk' Λ d e) * ι e = ι d := by
      rw [← hθ, ← hθ, ← map_mul, IsLocalization.mk'_spec]
    rw [Ideal.mem_comap]
    have h3 : θ (IsLocalization.mk' Λ d e) * ι e ∈ maximalIdeal A := h2 ▸ hι0 d hd
    exact (Ideal.mul_unit_mem_iff_mem _ (hιu e e.property)).mp h3
  have hrank : ¬ 𝔦 ≤ RingHom.ker φ * 𝔦 := by
    intro h
    apply hrankA
    have h1 : I.map (ι.comp (algebraMap D D'')) = 𝔦.map θ := by rw [Ideal.map_map, hθD]
    rw [h1]
    calc 𝔦.map θ ≤ (RingHom.ker φ * 𝔦).map θ := Ideal.map_mono h
      _ = (RingHom.ker φ).map θ * 𝔦.map θ := Ideal.map_mul _ _ _
      _ ≤ maximalIdeal A * 𝔦.map θ := Ideal.mul_mono_left hθp
  exact false_of_layer_of_surjective hJΛ φ hφsurj 𝔦 h𝔦p hN hdiv hrank

variable [IsDomain D] [IsLocalRing D]

/-- The cone obstruction only needs a finite-type birational DVR chart for the
non-field prime quotients above `I`. -/
theorem false_of_cone_of_dvr_chart (hJ : IsJ2 D) (I : Ideal D) (hI0 : I ≠ ⊥)
    (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (hchart : ∀ (P : Ideal D) [P.IsPrime] [IsLocalRing (D ⧸ P)],
      I ≤ P → ¬ IsField (D ⧸ P) →
      ∃ B : Subalgebra (D ⧸ P) P.ResidueField, B.FG ∧
        ∃ Q : Ideal B, ∃ _ : Q.IsPrime,
          (maximalIdeal (D ⧸ P)).map (algebraMap (D ⧸ P) B) ≤ Q ∧
          IsDiscreteValuationRing (Localization.AtPrime Q))
    (hcone : ∀ Q : Ideal D, Q.IsPrime → Q ≠ ⊥ → I ≤ Q) : False := by
  classical
  have hI𝔪 : I ≤ maximalIdeal D := ha.trans Ideal.mul_le_left
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have haspan : Ideal.span {a} ≠ ⊤ := by
    intro h
    have : Ideal.span {a} ≤ maximalIdeal D := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hI𝔪 haI
    exact (maximalIdeal.isMaximal D).ne_top (top_le_iff.mp (h ▸ this))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ haspan
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hPp : P.IsPrime := hPmin.1.1
  have haP : a ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self a)
  have hP0 : P ≠ ⊥ := fun h => ha0 (by rw [h] at haP; simpa using haP)
  have hIP : I ≤ P := hcone P hPp hP0
  set A := Localization.AtPrime P
  have hJA : IsJ2 A := hJ.of_isLocalization P.primeCompl A
  set fA := algebraMap D A
  have hinjA : Function.Injective fA :=
    IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  -- `exists_notMem_pow_of_isJ2` at `A`
  have hamax : fA a ∈ maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ haP
  have hanil : ¬ IsNilpotent (fA a) := by
    rintro ⟨k, hk⟩
    exact ha0 (hinjA (by rw [map_zero]; exact pow_eq_zero_iff'.mp hk |>.1))
  obtain ⟨n, hn⟩ := exists_notMem_pow_of_isJ2 hJA hamax hanil (dvd_pow_of_mem_minimalPrimes hPmin)
  have hrankA : ¬ I.map fA ≤ maximalIdeal A * I.map fA := fun h =>
    hn (Ideal.mul_le_left (le_pow_mul_of_le_mul h n (Ideal.mem_map_of_mem fA haI)))
  -- the case `P = 𝔪`
  by_cases hPm : P = maximalIdeal D
  · apply hrankA
    have := Ideal.map_mono (f := fA) ha
    rwa [Ideal.map_mul, ← hPm, Localization.AtPrime.map_eq_maximalIdeal] at this
  -- `B = D ⧸ P`
  set B := D ⧸ P
  have hBnf : ¬ IsField B := by
    intro h
    have : P.IsMaximal := Ideal.Quotient.maximal_of_isField P h
    exact hPm (IsLocalRing.eq_maximalIdeal this)
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  set K := P.ResidueField
  obtain ⟨B'', hB''fg, 𝔓, h𝔓, h𝔪𝔓, hDVR⟩ :=
    hchart P hIP hBnf
  obtain ⟨s, hs⟩ := hB''fg
  -- the residue map and lifts
  have hDK : ∀ d : D, algebraMap A K (fA d) = algebraMap B K (Ideal.Quotient.mk P d) := by
    intro d
    rw [← IsScalarTower.algebraMap_apply D A K, IsScalarTower.algebraMap_apply D B K,
      Ideal.Quotient.algebraMap_eq]
  choose lift hlift using fun y : K => IsLocalRing.residue_surjective (R := A) y
  set D'' : Subalgebra D A := Algebra.adjoin D ((s.image lift : Finset A) : Set A)
  have hρmem : ∀ x : D'', algebraMap A K x ∈ B'' := by
    intro x
    have hle : D'' ≤ (B''.restrictScalars D).comap (IsScalarTower.toAlgHom D A K) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      change algebraMap A K (lift t) ∈ B''
      rw [show algebraMap A K (lift t) = t from hlift t, ← hs]
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr ht)
    exact hle x.property
  let ρ : D'' →+* B'' := ((algebraMap A K).comp (D''.val : D'' →+* A)).codRestrict B'' hρmem
  have hρ : ∀ x : D'', (ρ x : K) = algebraMap A K x := fun _ => rfl
  have hρsurj : Function.Surjective ρ := by
    rintro ⟨k, hk⟩
    suffices H : ∃ d : D'', algebraMap A K d = k by
      obtain ⟨d, hd⟩ := H; exact ⟨d, Subtype.ext hd⟩
    have hk' : k ∈ Algebra.adjoin B (s : Set K) := hs ▸ hk
    clear hk
    induction hk' using Algebra.adjoin_induction with
    | mem y hy =>
      exact ⟨⟨lift y, Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))⟩, hlift y⟩
    | algebraMap b =>
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨algebraMap D D'' d, hDK d⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd⟩ := hx; obtain ⟨e, he⟩ := hy
      exact ⟨d + e, by rw [Subalgebra.coe_add, map_add, hd, he]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨d, hd⟩ := hx; obtain ⟨e, he⟩ := hy
      exact ⟨d * e, by rw [Subalgebra.coe_mul, map_mul, hd, he]⟩
  have hρD : ∀ d : D, ρ (algebraMap D D'' d) = algebraMap B B'' (Ideal.Quotient.mk P d) :=
    fun d => Subtype.ext (hDK d)
  -- the final step, with `Λ = D''_𝔔` and `V = B''_𝔓`
  refine final_step (Λ := Localization.AtPrime (𝔓.comap ρ)) (V := Localization.AtPrime 𝔓) hJ
    ((Subalgebra.fg_iff_finiteType _).mp ⟨_, rfl⟩) I ha hb ρ hρsurj 𝔓
    (fun i hi => by rw [hρD, Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hi), map_zero])
    (fun m hm => by
      rw [hρD]
      apply h𝔪𝔓
      apply Ideal.mem_map_of_mem
      rw [mem_maximalIdeal]
      exact fun hu => (mem_maximalIdeal m).mp hm (isUnit_of_isUnit_mk P hu))
    (D''.val : D'' →+* A) (fun e he => ?_) (fun d hd => ?_) ?_
  · by_contra hne
    apply he
    have h0 : ρ e = 0 := by
      apply Subtype.ext
      rw [hρ, ZeroMemClass.coe_zero]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hne)
    rw [h0]; exact 𝔓.zero_mem
  · rw [← IsLocalRing.residue_eq_zero_iff]
    have := congrArg Subtype.val hd
    rwa [hρ, ZeroMemClass.coe_zero] at this
  · exact hrankA

/-- The cone obstruction when every prime quotient above `I` is universally Japanese. -/
theorem false_of_cone (hJ : IsJ2 D) (I : Ideal D) (hI0 : I ≠ ⊥)
    (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (hP139 : ∀ P : Ideal D, P.IsPrime → I ≤ P → P_139 (D ⧸ P))
    (hcone : ∀ Q : Ideal D, Q.IsPrime → Q ≠ ⊥ → I ≤ Q) : False :=
  false_of_cone_of_dvr_chart hJ I hI0 ha hb
    (fun P hP _ hIP hnf => by
      have : IsNoetherianRing (D ⧸ P) := isNoetherianRing_of_surjective (D ⧸ I) _
        (Ideal.Quotient.factor hIP) (Ideal.Quotient.factor_surjective hIP)
      exact exists_dvr (hP139 P hP hIP) hnf) hcone

end J2LocalDomain

end DartLean
