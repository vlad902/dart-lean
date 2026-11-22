module

public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_154.Def
public import DartLean.Slop.RingTheorems.T_74

@[expose] public section

universe u

namespace DartLean

open PowerSeries

/-! # `R⟦X⟧` is never uniserial / serial / distributive, even over a DVR

`MP_14` infrastructure.  Companion to
`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean` which established that this family of
ideal-lattice properties needs a **base ring of Krull dimension `≥ 1`** — a field is useless,
because `k⟦X⟧` is itself a DVR and so has a totally ordered (hence distributive) ideal lattice.

Everything here comes from the two incomparable ideals

  `(C a)` and `(X)` of `S⟦X⟧`,   `a` a nonzero nonunit of a commutative ring `S`,

`C a ∉ (X)` (nonzero constant coefficient) and `X ∉ (C a)` (`a` would have to be a unit).  Taking
`S` to be the DVR `PSDvrWitness = (ULift ℚ)⟦t⟧` of `PowerSeriesPrincipal.lean` and `a = t` gives a **uniserial domain**
(a valuation ring: `ValuationRing.le_total_ideal`) whose power series ring is not even uniserial,
which refutes `MP_14` for `P_76` (uniserial), `P_154` (uniserial domain), `P_77` (serial) and
`P_104` (distributive) at once.

For `P_77` (serial) the extra ingredient is `exists_eq_top_of_iSupIndep_of_isLocalRing`: over a
**local** ring the regular module is indecomposable, for the elementary reason that two proper
ideals cannot sum to `⊤`, so any "direct sum of uniserial ideals" decomposition of a local ring is
the trivial one and serial collapses to uniserial.  `S⟦X⟧` is local whenever `S` is
(`isLocalRing_powerSeries`).

For `P_104` (distributive) the failing instance is
`(C a) ⊓ ((X) ⊔ (C a + X)) ≠ ((C a) ⊓ (X)) ⊔ ((C a) ⊓ (C a + X))`: the left side contains `C a`,
while both meets on the right are contained in `(C a) · 𝔪` (two coefficient comparisons), which
does not contain `C a` by cancellation.
-/

section Incomparable

variable {S : Type*} [CommRing S]

/-- `C a ∉ (X)` for `a ≠ 0`: the constant coefficient of an element of `(X)` vanishes. -/
theorem C_notMem_span_X {a : S} (ha : a ≠ 0) :
    (C a : S⟦X⟧) ∉ Ideal.span {(X : S⟦X⟧)} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have h0 := congrArg constantCoeff hg
  simp only [map_mul, constantCoeff_X, constantCoeff_C, zero_mul] at h0
  exact ha h0

/-- `X ∉ (C a)` for `a` a nonunit: the degree-one coefficient would exhibit an inverse of `a`. -/
theorem X_notMem_span_C {a : S} (hau : ¬ IsUnit a) :
    (X : S⟦X⟧) ∉ Ideal.span {(C a : S⟦X⟧)} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 : (1 : S) = a * coeff 1 g := by
    have := congrArg (coeff 1) hg
    simpa [coeff_C_mul] using this
  exact hau (IsUnit.of_mul_eq_one _ h1.symm)

/-- **`S⟦X⟧` is never uniserial** once `S` has a nonzero nonunit: `(C a)` and `(X)` are
incomparable ideals. -/
theorem not_P_76_powerSeries {a : S} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ¬ P_76.left S⟦X⟧ := by
  intro h
  rcases h (Ideal.span {(C a : S⟦X⟧)}) (Ideal.span {(X : S⟦X⟧)}) with hle | hle
  · exact C_notMem_span_X ha0 (hle (Ideal.mem_span_singleton_self _))
  · exact X_notMem_span_C hau (hle (Ideal.mem_span_singleton_self _))

end Incomparable

section Serial

/-- **The regular module of a local ring is indecomposable**, in the elementary form: an
independent family of ideals whose supremum is `⊤` has a member equal to `⊤`.  Two proper ideals
both lie in the maximal ideal, so they cannot sum to `⊤`; and the complement of a `⊤` member is
forced to be `⊥` by independence. -/
theorem exists_eq_top_of_iSupIndep_of_isLocalRing {T : Type*} [CommRing T] [IsLocalRing T]
    {ι : Type*} {f : ι → Ideal T} (hindep : iSupIndep f) (hsup : ⨆ i, f i = ⊤) :
    ∃ i, f i = ⊤ := by
  -- some member is nonzero, else the supremum would be `⊥ ≠ ⊤`
  have hne : ∃ i, f i ≠ ⊥ := by
    by_contra hcon
    have hcon : ∀ i, f i = ⊥ := fun i => not_not.mp fun hne => hcon ⟨i, hne⟩
    have : (⊤ : Ideal T) = ⊥ := by
      rw [← hsup]
      simp [hcon]
    exact (bot_ne_top this.symm : False)
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  set B : Ideal T := ⨆ (j) (_ : j ≠ i), f j with hB
  have hsplit : f i ⊔ B = ⊤ := by rw [hB, ← iSup_split_single f i, hsup]
  have hdisj : Disjoint (f i) B := hindep i
  by_contra hfi
  -- `f i ≠ ⊤`, so `f i ≤ 𝔪`; then `B = ⊤` (else the sum lies in `𝔪`), and independence kills `f i`
  have hBtop : B = ⊤ := by
    by_contra hBne
    have h1 : f i ≤ IsLocalRing.maximalIdeal T := IsLocalRing.le_maximalIdeal hfi
    have h2 : B ≤ IsLocalRing.maximalIdeal T := IsLocalRing.le_maximalIdeal hBne
    have : (⊤ : Ideal T) ≤ IsLocalRing.maximalIdeal T := by
      rw [← hsplit]; exact sup_le h1 h2
    exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top (top_le_iff.mp this)
  rw [hBtop] at hdisj
  exact hi (hdisj.eq_bot_of_le le_top)

end Serial

section Distributive

variable {S : Type*} [CommRing S] [IsDomain S] [IsLocalRing S]

/-- **`S⟦X⟧` is never distributive** for a local domain `S` with a nonzero nonunit `a`.

The failing instance is `I ⊓ (J ⊔ K)` versus `(I ⊓ J) ⊔ (I ⊓ K)` for `I = (C a)`, `J = (X)`,
`K = (C a + X)`: `C a = (C a + X) - X` lies in the left side, but both meets on the right are
contained in `(C a) · 𝔪`. -/
theorem not_P_104_powerSeries {a : S} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ¬ P_104.left S⟦X⟧ := by
  have hloc : IsLocalRing S⟦X⟧ := isLocalRing_powerSeries S
  intro h
  set α : S⟦X⟧ := C a with hα
  have hα0 : α ≠ 0 := fun hc => ha0 (by simpa [hα] using congrArg constantCoeff hc)
  set I : Ideal S⟦X⟧ := Ideal.span {α} with hI
  set J : Ideal S⟦X⟧ := Ideal.span {(X : S⟦X⟧)} with hJ
  set K : Ideal S⟦X⟧ := Ideal.span {α + X} with hK
  set 𝔪 : Ideal S⟦X⟧ := IsLocalRing.maximalIdeal S⟦X⟧ with hm
  -- the two meets both land in `(α) * 𝔪`
  have key : ∀ f : S⟦X⟧, ¬ IsUnit f → α * f ∈ I * 𝔪 := by
    intro f hf
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (IsLocalRing.mem_maximalIdeal f |>.mpr hf)
  have hIJ : I ⊓ J ≤ I * 𝔪 := by
    rintro h' ⟨hI', hJ'⟩
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hI'
    -- `constantCoeff h' = 0` since `h' ∈ (X)`, and it equals `a * constantCoeff f`
    have hc0 : constantCoeff h' = 0 := by
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hJ'
      simpa using congrArg constantCoeff hg
    have hf0 : constantCoeff f = 0 := by
      have : a * constantCoeff f = 0 := by
        rw [← hc0, hf]; simp [hα]
      exact (mul_eq_zero.mp this).resolve_left ha0
    have hfu : ¬ IsUnit f := by
      intro hu
      have := hu.map (constantCoeff (R := S))
      rw [hf0] at this
      exact not_isUnit_zero this
    rw [hf]; exact key f hfu
  have hIK : I ⊓ K ≤ I * 𝔪 := by
    rintro h' ⟨hI', hK'⟩
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hI'
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hK'
    have heq : α * f = (α + X) * g := by rw [← hf, ← hg]
    -- constant coefficients: `a * f₀ = a * g₀`
    have h0 : a * constantCoeff f = a * constantCoeff g := by
      have := congrArg constantCoeff heq
      simpa [hα, add_mul] using this
    -- degree one: `a * f₁ = a * g₁ + g₀`
    have h1 : a * coeff 1 f = a * coeff 1 g + constantCoeff g := by
      have := congrArg (coeff 1) heq
      simpa [hα, add_mul, coeff_C_mul, coeff_succ_X_mul] using this
    have hdvd : a ∣ constantCoeff f := by
      have hg0 : constantCoeff g = a * (coeff 1 f - coeff 1 g) := by
        rw [mul_sub]; linear_combination -h1
      have : constantCoeff f = constantCoeff g :=
        mul_left_cancel₀ ha0 h0
      exact ⟨coeff 1 f - coeff 1 g, by rw [this, hg0]⟩
    have hfu : ¬ IsUnit f := by
      intro hu
      exact hau (isUnit_of_dvd_unit hdvd (hu.map (constantCoeff (R := S))))
    rw [hf]; exact key f hfu
  -- `α` is on the left but not on the right
  have hmemL : α ∈ I ⊓ (J ⊔ K) := by
    refine ⟨Ideal.mem_span_singleton_self _, ?_⟩
    have : α = (α + X) - X := by ring
    rw [this]
    exact sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rw [h I J K] at hmemL
  have hmemR : α ∈ I * 𝔪 := sup_le hIJ hIK hmemL
  rw [hI, Ideal.mem_span_singleton_mul] at hmemR
  obtain ⟨z, hz, hzα⟩ := hmemR
  have hzero : α * (1 - z) = 0 := by rw [mul_sub, mul_one, hzα]; ring
  have hz1 : z = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hα0)).symm
  exact (IsLocalRing.maximalIdeal.isMaximal S⟦X⟧).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hz1 ▸ hz) isUnit_one)

end Distributive

section Bridges

variable {R : Type u} [Ring R]

/-- **Uniserial ⟹ serial**: take the one-summand decomposition `R = R`. -/
theorem P_77_left_of_P_76_left (h : P_76.left R) : P_77.left R := by
  refine ⟨PUnit, fun _ => ⊤, ?_, ?_, fun _ J K _ _ => h J K⟩
  · intro i
    have hbot : (⨆ (j : PUnit) (_ : j ≠ i), (⊤ : Ideal R)) = ⊥ :=
      iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => absurd (Subsingleton.elim j i) hj
    rw [hbot]
    exact disjoint_bot_right
  · exact iSup_const

end Bridges

/-! ## The witness: a DVR is a uniserial domain, its power series ring is not even uniserial -/

section Witness

/-- `t = X` is a nonzero element of the DVR `PSDvrWitness = k⟦t⟧`. -/
theorem psDvr_t_ne_zero : (X : PSDvrWitness.{u}) ≠ 0 := X_ne_zero

/-- `t = X` is a nonunit of the DVR `PSDvrWitness = k⟦t⟧`. -/
theorem psDvr_t_not_isUnit : ¬ IsUnit (X : PSDvrWitness.{u}) := by
  intro h
  rw [isUnit_iff_constantCoeff, constantCoeff_X] at h
  exact not_isUnit_zero h

/-- **A discrete valuation ring is uniserial**: its ideals are totally ordered
(`ValuationRing.le_total_ideal`). -/
theorem P_76_psDvrWitness : P_76.left PSDvrWitness.{u} :=
  fun I J => total_of (· ≤ ·) I J

/-- A DVR is a uniserial **domain**. -/
theorem P_154_psDvrWitness : P_154.left PSDvrWitness.{u} :=
  ⟨inferInstance, P_76_psDvrWitness⟩

theorem P_77_psDvrWitness : P_77.left PSDvrWitness.{u} :=
  P_77_left_of_P_76_left P_76_psDvrWitness

theorem P_104_psDvrWitness : P_104.left PSDvrWitness.{u} :=
  DartLean.T_74 P_76_psDvrWitness

theorem not_P_76_psDvrPowerSeries : ¬ P_76.left (PowerSeries PSDvrWitness.{u}) :=
  not_P_76_powerSeries psDvr_t_ne_zero psDvr_t_not_isUnit

theorem not_P_154_psDvrPowerSeries : ¬ P_154.left (PowerSeries PSDvrWitness.{u}) :=
  fun h => not_P_76_psDvrPowerSeries h.2

theorem not_P_104_psDvrPowerSeries : ¬ P_104.left (PowerSeries PSDvrWitness.{u}) :=
  have : IsLocalRing PSDvrWitness.{u} := inferInstance
  not_P_104_powerSeries psDvr_t_ne_zero psDvr_t_not_isUnit

/-- **A local ring is serial iff it is uniserial**, so `S⟦X⟧` for `S` local is not serial either. -/
theorem not_P_77_powerSeries {S : Type u} [CommRing S] [IsLocalRing S] {a : S}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) : ¬ P_77.left S⟦X⟧ := by
  have hloc : IsLocalRing S⟦X⟧ := isLocalRing_powerSeries S
  rintro ⟨ι, f, hindep, hsup, hchain⟩
  obtain ⟨i, hi⟩ := exists_eq_top_of_iSupIndep_of_isLocalRing hindep hsup
  exact not_P_76_powerSeries ha0 hau fun J K => hchain i J K (hi ▸ le_top) (hi ▸ le_top)

theorem not_P_77_psDvrPowerSeries : ¬ P_77.left (PowerSeries PSDvrWitness.{u}) :=
  not_P_77_powerSeries psDvr_t_ne_zero psDvr_t_not_isUnit

end Witness

end DartLean
