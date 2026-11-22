module

public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.Slop.ChainConditions.EventuallyKilledNotFG
public import DartLean.Slop.Rings.R_212.Properties

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is not J-0 (`PROP_000142`)

Let `0 ≠ f = a/s ∈ R_212`.  By Frohn's decomposition `a ∉ P_i = 𝔓 (V i)` for some `i`, so the
translate of a lift of `a` has a monomial `m` avoiding `V i`.  Let `N ≥ i` exceed the `A`-indices
of `m` and `W = V i ∪ {A_n : n > N}`; then `a ∉ 𝔓 W`, so `f ∉ q = 𝔓 W · R`.

`R_q` is not Noetherian, hence `q` is not a regular point (`notMem_regularLocus_of_bounds`): for
`M > N` the map `R₀ → F⟦t⟧` (`F` the fraction field of `K[variables ∉ W]`) sending the variables in
`W` to `0`, the others to themselves, except `A_M ↦ t`, kills `I` (this is where `B_n ∈ W` for
`n > N` is used) and sends elements outside `𝔓 W` to units, so it extends to `R_q`.  Every element
of the maximal ideal is killed for `M` large, but `x_M` (in the maximal ideal) maps to `t`
(`not_fg_of_eventually_killed`).  `not_P_142_of_dense_singular` concludes. -/

namespace R_212

variable (prm : R_212.Param.{u})

section Kill

variable (W : Set (ℕ ⊕ ℕ))

open scoped Classical in
/-- Set the variables in `W` to `0`, landing in the polynomial ring on the others. -/
noncomputable def killW : R_212Poly prm →+* MvPolynomial (Wᶜ : Set (ℕ ⊕ ℕ)) prm.K :=
  (aeval fun j => if h : j ∈ W then 0 else X (⟨j, h⟩ : (Wᶜ : Set (ℕ ⊕ ℕ)))).toRingHom

theorem killW_X_of_mem {j : ℕ ⊕ ℕ} (h : j ∈ W) : killW prm W (X j) = 0 := by
  simp [killW, h]

theorem killW_C (c : prm.K) : killW prm W (C c) = C c := by
  simp [killW]

theorem killW_eq_zero_of_mem {G : R_212Poly prm} (hG : G ∈ Ideal.span (X '' W)) :
    killW prm W G = 0 := by
  have hle : Ideal.span (X '' W : Set (R_212Poly prm)) ≤ RingHom.ker (killW prm W) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact killW_X_of_mem prm W hj
  exact hle hG

theorem mem_of_killW_eq_zero {G : R_212Poly prm} (hG : killW prm W G = 0) :
    G ∈ Ideal.span (X '' W) := by
  classical
  set J : Ideal (R_212Poly prm) := Ideal.span (X '' W)
  set e : R_212Poly prm →ₐ[prm.K] R_212Poly prm := aeval fun j => if j ∈ W then 0 else X j
  have he : ∀ G, rename Subtype.val (killW prm W G) = e G := by
    intro G
    have : (rename (Subtype.val : (Wᶜ : Set (ℕ ⊕ ℕ)) → ℕ ⊕ ℕ)).comp
        (aeval fun j => if h : j ∈ W then 0 else X (⟨j, h⟩ : (Wᶜ : Set (ℕ ⊕ ℕ)))) = e := by
      refine MvPolynomial.algHom_ext fun j => ?_
      by_cases h : j ∈ W <;> simp [e, h]
    exact congrArg (fun φ : R_212Poly prm →ₐ[prm.K] R_212Poly prm => φ G) this
  have hq : (Ideal.Quotient.mkₐ prm.K J).comp e = Ideal.Quotient.mkₐ prm.K J := by
    refine MvPolynomial.algHom_ext fun j => ?_
    by_cases h : j ∈ W
    · simp only [AlgHom.comp_apply, e, aeval_X, h, ite_true, map_zero]
      have hj : (X j : R_212Poly prm) ∈ J := Ideal.subset_span ⟨j, h, rfl⟩
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hj]
    · simp [e, h]
  have h1 : Ideal.Quotient.mkₐ prm.K J G = Ideal.Quotient.mkₐ prm.K J (e G) :=
    (congrArg (fun φ : R_212Poly prm →ₐ[prm.K] _ => φ G) hq).symm
  rw [← he, hG, map_zero, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

end Kill

section Family

variable (W : Set (ℕ ⊕ ℕ)) (hW : Good W) (N : ℕ)
  (hA : ∀ M, N < M → Sum.inl M ∈ W) (hB : ∀ n, N < n → Sum.inr n ∈ W)

/-- The fraction field of `K[variables ∉ W]`. -/
abbrev FW := FractionRing (MvPolynomial (Wᶜ : Set (ℕ ⊕ ℕ)) prm.K)

/-- `ψ = C ∘ (K[vars] → F) ∘ killW`. -/
noncomputable def ψW : R_212Poly prm →+* PowerSeries (FW prm W) :=
  (PowerSeries.C.comp (algebraMap _ (FW prm W))).comp (killW prm W)

theorem ψW_C (c : prm.K) : ψW prm W (C c) = algebraMap prm.K (PowerSeries (FW prm W)) c := by
  simp only [ψW, RingHom.comp_apply, killW_C]
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  simp [PowerSeries.algebraMap_apply]

theorem aeval_ψW (G : R_212Poly prm) : aeval (fun j => ψW prm W (X j)) G = ψW prm W G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [aeval_C, ψW_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X]

open scoped Classical in
/-- The `F⟦t⟧`-point at level `M`: `ψ` on all variables except `A_M ↦ t`. -/
noncomputable def ptJ (M : ℕ) : ℕ ⊕ ℕ → PowerSeries (FW prm W) :=
  fun j => if j = Sum.inl M then PowerSeries.X else ψW prm W (X j)

/-- The polynomial-level map at level `M`: translate, then evaluate at `ptJ M`. -/
noncomputable def ρJPoly (M : ℕ) : R_212Poly prm →+* PowerSeries (FW prm W) :=
  (aeval (R := prm.K) (ptJ prm W M)).toRingHom.comp (trans212 prm)

include hW hB in
theorem ρJPoly_I (M : ℕ) (hM : N < M) : I_212 prm ≤ RingHom.ker (ρJPoly prm W M) := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, n, hkn, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, ρJPoly, RingHom.comp_apply, trans212_gen]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X]
  have hz : ∀ j, j ∈ W → j ≠ Sum.inl M → ptJ prm W M j = 0 := by
    intro j hj hjM
    simp [ptJ, hjM, ψW, killW_X_of_mem prm W hj]
  by_cases hk : k = M
  · subst hk
    rw [hz _ (hB n (by omega)) (by simp), mul_zero]
  · rcases hW k n hkn with h | h
    · rw [hz _ h (by simpa using hk), zero_mul]
    · rw [hz _ h (by simp), mul_zero]

theorem constantCoeff_ρJPoly (M : ℕ) (hM : Sum.inl M ∈ W) (G : R_212Poly prm) :
    PowerSeries.constantCoeff (ρJPoly prm W M G)
      = algebraMap _ (FW prm W) (killW prm W (trans212 prm G)) := by
  have : (PowerSeries.constantCoeff).comp (aeval (R := prm.K) (ptJ prm W M)).toRingHom
      = (algebraMap _ (FW prm W)).comp (killW prm W) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHom_C,
        killW_C]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp [PowerSeries.algebraMap_apply]
    · by_cases h : j = Sum.inl M
      · subst h
        simp [ptJ, killW_X_of_mem prm W hM]
      · simp [ptJ, h, ψW]
  exact RingHom.congr_fun this (trans212 prm G)

/-- `ρ_M` on `R₀`. -/
noncomputable def ρJBase (M : ℕ) (hM : N < M) : R_212Base prm →+* PowerSeries (FW prm W) :=
  Ideal.Quotient.lift (I_212 prm) (ρJPoly prm W M)
    fun _ ha => RingHom.mem_ker.mp (ρJPoly_I prm W hW N hB M hM ha)

include hA in
theorem isUnit_ρJBase (M : ℕ) (hM : N < M) {a : R_212Base prm} (ha : a ∉ frohnPrime prm W) :
    IsUnit (ρJBase prm W hW N hB M hM a) := by
  obtain ⟨A, rfl⟩ := π_212_surjective prm a
  rw [mem_frohnPrime_iff prm hW] at ha
  rw [PowerSeries.isUnit_iff_constantCoeff]
  change IsUnit (PowerSeries.constantCoeff (ρJPoly prm W M A))
  rw [constantCoeff_ρJPoly prm W M (hA M hM)]
  refine isUnit_iff_ne_zero.mpr ?_
  intro h0
  have := (IsFractionRing.injective _ (FW prm W)) (h0.trans (map_zero _).symm)
  exact ha (mem_of_killW_eq_zero prm W this)

/-- `ρ_M` on `R_212`. -/
noncomputable def ρJLoc (M : ℕ) (hM : N < M) : R_212 prm →+* PowerSeries (FW prm W) :=
  IsLocalization.lift (M := S_212 prm) fun s =>
    isUnit_ρJBase prm W hW N hA hB M hM fun h =>
      (mem_pairPrimeCompl.mp s.property).2 (frohnPrime_le_Q prm hW h)

theorem ρJLoc_algebraMap (M : ℕ) (hM : N < M) (a : R_212Base prm) :
    ρJLoc prm W hW N hA hB M hM (algebraMap _ _ a) = ρJBase prm W hW N hB M hM a :=
  IsLocalization.lift_eq _ a

theorem isUnit_ρJLoc (M : ℕ) (hM : N < M) {r : R_212 prm} (hr : r ∉ frohnPrime' prm W) :
    IsUnit (ρJLoc prm W hW N hA hB M hM r) := by
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
  have hspec := IsLocalization.mk'_spec (R_212 prm) a t
  have ha : a ∉ frohnPrime prm W := fun h => hr (by
    have : algebraMap _ (R_212 prm) a ∈ frohnPrime' prm W := Ideal.mem_map_of_mem _ h
    rw [← hspec] at this
    have hF : Fact (Good W) := ⟨hW⟩
    exact ((isPrime_frohnPrime' prm).mem_or_mem this).resolve_right (fun ht =>
      (mem_pairPrimeCompl.mp t.property).2 (frohnPrime_le_Q prm hW (by
        rw [← comap_frohnPrime' prm (W := W)]; exact ht))))
  have h1 := congrArg (ρJLoc prm W hW N hA hB M hM) hspec
  rw [map_mul, ρJLoc_algebraMap, ρJLoc_algebraMap] at h1
  have hu := isUnit_ρJBase prm W hW N hA hB M hM ha
  rw [← h1] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- The localization `R_q`, `q = 𝔓 W · R`. -/
abbrev RqW (hW : Good W) := Localization.AtPrime (specPt prm W hW).asIdeal

/-- `ρ_M` on `R_q`. -/
noncomputable def ρJ (M : ℕ) (hM : N < M) : RqW prm W hW →+* PowerSeries (FW prm W) :=
  IsLocalization.lift (M := (specPt prm W hW).asIdeal.primeCompl) fun r =>
    isUnit_ρJLoc prm W hW N hA hB M hM r.property

theorem ρJ_algebraMap (M : ℕ) (hM : N < M) (r : R_212 prm) :
    ρJ prm W hW N hA hB M hM (algebraMap _ _ r) = ρJLoc prm W hW N hA hB M hM r :=
  IsLocalization.lift_eq _ r

include hA hB in
/-- **The maximal ideal of `R_q` is not finitely generated.** -/
theorem not_fg_maximalIdeal :
    ¬ (IsLocalRing.maximalIdeal (RqW prm W hW)).FG := by
  have hFact : Fact (Good W) := ⟨hW⟩
  set ρ : ∀ M : ℕ, RqW prm W hW →+* PowerSeries (FW prm W) :=
    fun M => ρJ prm W hW N hA hB (M + N + 1) (by omega)
  refine not_fg_of_eventually_killed _ ρ ?_
    (fun M => algebraMap (R_212 prm) (RqW prm W hW)
      (algebraMap (R_212Base prm) (R_212 prm) (x_212 prm (M + N + 1)))) ?_ ?_
  · intro z hz
    obtain ⟨⟨r, u⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (specPt prm W hW).asIdeal.primeCompl z
    have hspec := IsLocalization.mk'_spec (RqW prm W hW) r u
    have hr : r ∈ (specPt prm W hW).asIdeal := by
      have : algebraMap (R_212 prm) (RqW prm W hW) r ∈ IsLocalRing.maximalIdeal _ := by
        rw [← hspec]; exact Ideal.mul_mem_right _ _ hz
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (RqW prm W hW)
        (specPt prm W hW).asIdeal r).mp this
    change r ∈ frohnPrime' prm W at hr
    obtain ⟨⟨⟨a, haW⟩, t⟩, hat⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (S_212 prm) (R_212 prm)).mp hr
    obtain ⟨A, rfl⟩ := π_212_surjective prm a
    have hAW := (mem_frohnPrime_iff prm hW A).mp haW
    obtain ⟨N0, hN0⟩ := exists_forall_aeval_eq (K := prm.K) (Sum.elim id id)
      (fun M => ptJ prm W (M + N + 1)) (fun j => ψW prm W (X j))
      (fun M j hj => by
        rcases j with k | n
        · simp only [Sum.elim_inl, id] at hj
          simp [ptJ, show k ≠ M + N + 1 by omega]
        · simp [ptJ]) (trans212 prm A)
    refine ⟨N0, fun M hM => ?_⟩
    have hlim : aeval (fun j => ψW prm W (X j)) (trans212 prm A) = 0 := by
      rw [aeval_ψW, ψW, RingHom.comp_apply, killW_eq_zero_of_mem prm W hAW, map_zero]
    have h0 : ρJBase prm W hW N hB (M + N + 1) (by omega) (π_212 prm A) = 0 := by
      change aeval (ptJ prm W (M + N + 1)) (trans212 prm A) = 0
      rw [hN0 M hM, hlim]
    have h1 := congrArg (ρJLoc prm W hW N hA hB (M + N + 1) (by omega)) hat
    rw [map_mul, ρJLoc_algebraMap, ρJLoc_algebraMap, h0] at h1
    have hr0 : ρJLoc prm W hW N hA hB (M + N + 1) (by omega) r = 0 :=
      (isUnit_ρJBase prm W hW N hA hB _ _ fun h =>
        (mem_pairPrimeCompl.mp t.property).2 (frohnPrime_le_Q prm hW h)).mul_left_eq_zero.mp h1
    have h2 := congrArg (ρ M) hspec
    simp only [ρ] at h2
    rw [map_mul, ρJ_algebraMap, ρJ_algebraMap, hr0] at h2
    exact (isUnit_ρJLoc prm W hW N hA hB _ _ u.property).mul_left_eq_zero.mp h2
  · intro M
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (RqW prm W hW)
      (specPt prm W hW).asIdeal _).mpr ?_
    exact Ideal.mem_map_of_mem _
      ((x_mem_frohnPrime_iff prm hW _).mpr (hA _ (by omega)))
  · intro M
    simp only [ρ]
    rw [ρJ_algebraMap, ρJLoc_algebraMap]
    change aeval (ptJ prm W (M + N + 1)) (trans212 prm (X (Sum.inl (M + N + 1)))) ≠ 0
    rw [trans212_X_inl, aeval_X]
    simp [ptJ, PowerSeries.X_ne_zero]

include hA hB in
theorem notMem_regularLocus_of_bounds : specPt prm W hW ∉ regularLocus (R_212 prm) := by
  intro hreg
  have hR : IsRegularLocalRing (RqW prm W hW) := hreg
  exact not_fg_maximalIdeal prm W hW N hA hB (IsNoetherian.noetherian _)

end Family

end R_212

/-- **`RING_000212` is not J-0.** -/
@[dart_ring_property]
theorem not_P_142_R_212 (prm : R_212.Param.{u}) : ¬ P_142 (R_212 prm) := by
  refine not_P_142_of_dense_singular _ fun f hf => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) f
  have hspec := IsLocalization.mk'_spec (R_212 prm) a s
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hspec
    exact hf ((IsLocalization.map_units (R_212 prm) s).mul_left_eq_zero.mp hspec)
  obtain ⟨i, hi⟩ : ∃ i, a ∉ R_212.frohnPrime prm (R_212.V i) := by
    by_contra h
    push Not at h
    exact ha0 (R_212.eq_zero_of_forall_mem_frohnPrime prm a h)
  obtain ⟨A, rfl⟩ := π_212_surjective prm a
  rw [R_212.mem_frohnPrime_iff prm (R_212.good_V i), mem_ideal_span_X_image] at hi
  push Not at hi
  obtain ⟨m, hm, hmV⟩ := hi
  set N := max i (m.support.sup (Sum.elim id id))
  set W : Set (ℕ ⊕ ℕ) := R_212.V i ∪ {j | Sum.elim (fun n => N < n) (fun _ => False) j}
  have hW : R_212.Good W := fun k n hkn =>
    (R_212.good_V i k n hkn).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  have hA : ∀ M, N < M → Sum.inl M ∈ W := fun M hM => Or.inr hM
  have hB : ∀ n, N < n → Sum.inr n ∈ W := fun n hn =>
    Or.inl (show i ≤ n from le_trans (le_max_left _ _) hn.le)
  refine ⟨R_212.specPt prm W hW, fun hfq => ?_, R_212.notMem_regularLocus_of_bounds prm W hW N hA hB⟩
  -- `a ∉ 𝔓 W`
  have haW : π_212 prm A ∉ R_212.frohnPrime prm W := by
    rw [R_212.mem_frohnPrime_iff prm hW, mem_ideal_span_X_image]
    push Not
    refine ⟨m, hm, fun j hj => ?_⟩
    rcases hj with hj | hj
    · exact hmV j hj
    · rcases j with n | n
      · by_contra hne
        have hmem : Sum.inl n ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have := Finset.le_sup (f := Sum.elim id id) hmem
        simp only [Sum.elim_inl, id] at this
        have hn : N < n := hj
        omega
      · exact hj.elim
  have : Fact (R_212.Good W) := ⟨hW⟩
  apply haW
  rw [← R_212.comap_frohnPrime' prm (W := W), Ideal.mem_comap, ← hspec]
  exact Ideal.mul_mem_right _ _ hfq

end DartLean
