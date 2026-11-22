module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # Power series over a complete local ring are complete

The main result is `isAdicComplete_maximalIdeal_mvPowerSeries`: for a complete local ring `V`,
the power series ring `V⟦x₁,…,x_n⟧` is again `maximalIdeal`-adically complete.

The proof is an induction on `n` through `MvPowerSeries.finSuccEquiv`, reducing everything to the
one-variable statement `isAdicComplete_maximalIdeal_powerSeries`.  That one is proved by hand from
the coefficientwise description of the powers of `maximalIdeal A⟦X⟧`:
`f ∈ maximalIdeal A⟦X⟧ ^ k ↔ ∀ j, coeff j f ∈ maximalIdeal A ^ (k - j)`
(`pow_maximalIdeal_le_coeffFiltration` and `coeffFiltration_le_pow_maximalIdeal`).

Note that *no* Noetherian hypothesis is needed anywhere: the one-variable result only asks that
`A` be local and `maximalIdeal A`-adically complete.
-/

/-! ## The coefficient filtration on `A⟦X⟧` -/

section OneVariable

open PowerSeries

variable {A : Type u} [CommRing A]

/-- The ideal of power series `f` all of whose coefficients satisfy `coeff j f ∈ J ^ (k - j)`.
For `J` the maximal ideal of a local ring this is exactly `maximalIdeal A⟦X⟧ ^ k`; see
`pow_maximalIdeal_le_coeffFiltration` and `coeffFiltration_le_pow_maximalIdeal`. -/
def coeffFiltration (J : Ideal A) (k : ℕ) : Ideal A⟦X⟧ where
  carrier := {f | ∀ j, coeff j f ∈ J ^ (k - j)}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro a b ha hb j
    simpa using Ideal.add_mem _ (ha j) (hb j)
  smul_mem' := by
    intro c f hf j
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf p.2))

@[simp] lemma mem_coeffFiltration {J : Ideal A} {k : ℕ} {f : A⟦X⟧} :
    f ∈ coeffFiltration J k ↔ ∀ j, coeff j f ∈ J ^ (k - j) := Iff.rfl

variable [IsLocalRing A]

lemma mem_maximalIdeal_powerSeries {f : A⟦X⟧} :
    f ∈ maximalIdeal A⟦X⟧ ↔ constantCoeff f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

lemma map_C_maximalIdeal_le : Ideal.map (C : A →+* A⟦X⟧) (maximalIdeal A) ≤ maximalIdeal A⟦X⟧ := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_maximalIdeal_powerSeries, constantCoeff_C]
  exact hx

lemma C_mem_pow_maximalIdeal {a : A} {k : ℕ} (ha : a ∈ maximalIdeal A ^ k) :
    (C a : A⟦X⟧) ∈ maximalIdeal A⟦X⟧ ^ k := by
  have h2 := Ideal.mem_map_of_mem (C : A →+* A⟦X⟧) ha
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono map_C_maximalIdeal_le k h2

/-- Powers of the maximal ideal of `A⟦X⟧` are contained in the coefficient filtration. -/
theorem pow_maximalIdeal_le_coeffFiltration (k : ℕ) :
    maximalIdeal A⟦X⟧ ^ k ≤ coeffFiltration (maximalIdeal A) k := by
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih le_rfl).trans (Ideal.mul_le.2 ?_)
    intro f hf g hg
    rw [mem_coeffFiltration] at hf ⊢
    intro j
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · have hg0 : coeff p.2 g ∈ maximalIdeal A := by
        rw [h, coeff_zero_eq_constantCoeff_apply]
        exact mem_maximalIdeal_powerSeries.mp hg
      have hmem : coeff p.1 f * coeff p.2 g ∈ maximalIdeal A ^ (k - p.1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (hf p.1) hg0
      exact Ideal.pow_le_pow_right (by omega) hmem
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hf p.1))

/-- The coefficient filtration is contained in the powers of the maximal ideal of `A⟦X⟧`. -/
theorem coeffFiltration_le_pow_maximalIdeal (k : ℕ) :
    coeffFiltration (maximalIdeal A) k ≤ maximalIdeal A⟦X⟧ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro f hf
    rw [mem_coeffFiltration] at hf
    have hg : (mk fun p => coeff (p + 1) f) ∈ coeffFiltration (maximalIdeal A) k := by
      rw [mem_coeffFiltration]
      intro j
      simpa using hf (j + 1)
    have h1 : (X : A⟦X⟧) * (mk fun p => coeff (p + 1) f) ∈ maximalIdeal A⟦X⟧ ^ (k + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul TauCeti.PowerSeries.X_mem_maximalIdeal (ih hg)
    have h2 : (C (constantCoeff f) : A⟦X⟧) ∈ maximalIdeal A⟦X⟧ ^ (k + 1) := by
      refine C_mem_pow_maximalIdeal ?_
      simpa [coeff_zero_eq_constantCoeff_apply] using hf 0
    have h3 := Ideal.add_mem _ h1 h2
    rwa [← eq_X_mul_shift_add_const f] at h3

theorem mem_pow_maximalIdeal_powerSeries_iff {k : ℕ} {f : A⟦X⟧} :
    f ∈ maximalIdeal A⟦X⟧ ^ k ↔ ∀ j, coeff j f ∈ maximalIdeal A ^ (k - j) :=
  ⟨fun h => mem_coeffFiltration.mp (pow_maximalIdeal_le_coeffFiltration k h),
    fun h => coeffFiltration_le_pow_maximalIdeal k (mem_coeffFiltration.mpr h)⟩

/-! ## Completeness in one variable -/

theorem isHausdorff_maximalIdeal_powerSeries [IsHausdorff (maximalIdeal A) A] :
    IsHausdorff (maximalIdeal A⟦X⟧) A⟦X⟧ := by
  rw [isHausdorff_iff]
  intro f hf
  refine PowerSeries.ext fun j => ?_
  rw [map_zero]
  refine IsHausdorff.haus ‹IsHausdorff (maximalIdeal A) A› (coeff j f) fun m => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  have h := hf (m + j)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at h
  simpa using mem_pow_maximalIdeal_powerSeries_iff.mp h j

theorem isPrecomplete_maximalIdeal_powerSeries [IsPrecomplete (maximalIdeal A) A] :
    IsPrecomplete (maximalIdeal A⟦X⟧) A⟦X⟧ := by
  rw [isPrecomplete_iff]
  intro f hf
  have hf' : ∀ {m n : ℕ}, m ≤ n → ∀ j, coeff j (f m) - coeff j (f n) ∈ maximalIdeal A ^ (m - j) := by
    intro m n hmn j
    have h := hf hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    have := mem_pow_maximalIdeal_powerSeries_iff.mp h j
    rwa [map_sub] at this
  choose L hL using fun j : ℕ =>
    IsPrecomplete.prec ‹IsPrecomplete (maximalIdeal A) A›
      (f := fun t => coeff j (f (t + j)))
      (by
        intro s t hst
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        simpa using hf' (Nat.add_le_add_right hst j) j)
  refine ⟨mk L, fun m => ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_pow_maximalIdeal_powerSeries_iff]
  intro j
  rw [map_sub, coeff_mk]
  rcases le_or_gt j m with hj | hj
  · have h := hL j (m - j)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    rwa [Nat.sub_add_cancel hj] at h
  · rw [Nat.sub_eq_zero_of_le hj.le, pow_zero, Ideal.one_eq_top]
    trivial

/-- **The power series ring over a complete local ring is complete.** -/
theorem isAdicComplete_maximalIdeal_powerSeries (A : Type u) [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal A⟦X⟧) A⟦X⟧ where
  toIsHausdorff := isHausdorff_maximalIdeal_powerSeries
  toIsPrecomplete := isPrecomplete_maximalIdeal_powerSeries

/-- The maximal ideal of `A⟦X⟧` is generated by `X` together with the maximal ideal of `A`. -/
theorem maximalIdeal_powerSeries_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    maximalIdeal A⟦X⟧ =
      Ideal.span {(X : A⟦X⟧)} ⊔ Ideal.map (C : A →+* A⟦X⟧) (maximalIdeal A) := by
  refine le_antisymm (fun f hf => ?_) (sup_le ?_ map_C_maximalIdeal_le)
  · have h1 : (X : A⟦X⟧) * (mk fun p => coeff (p + 1) f) ∈
        Ideal.span {(X : A⟦X⟧)} ⊔ Ideal.map (C : A →+* A⟦X⟧) (maximalIdeal A) :=
      Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have h2 : (C (constantCoeff f) : A⟦X⟧) ∈
        Ideal.span {(X : A⟦X⟧)} ⊔ Ideal.map (C : A →+* A⟦X⟧) (maximalIdeal A) :=
      Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (mem_maximalIdeal_powerSeries.mp hf))
    have h3 := Ideal.add_mem _ h1 h2
    rwa [← eq_X_mul_shift_add_const f] at h3
  · rw [Ideal.span_le]
    rintro _ rfl
    exact TauCeti.PowerSeries.X_mem_maximalIdeal

end OneVariable

/-! ## Several variables -/

section MultiVariable

open MvPowerSeries

variable {V : Type u} [CommRing V]

lemma mem_maximalIdeal_mvPowerSeries {σ : Type*} [IsLocalRing V] {f : MvPowerSeries σ V} :
    f ∈ maximalIdeal (MvPowerSeries σ V) ↔ constantCoeff f ∈ maximalIdeal V := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]

lemma map_C_maximalIdeal_le_mv {σ : Type*} [IsLocalRing V] :
    Ideal.map (C : V →+* MvPowerSeries σ V) (maximalIdeal V) ≤
      maximalIdeal (MvPowerSeries σ V) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_maximalIdeal_mvPowerSeries, MvPowerSeries.constantCoeff_C]
  exact hx

/-- The ring homomorphism `V⟦x₁,…,x_n⟧⟦X⟧ → V⟦x₁,…,x_{n+1}⟧` inverse to
`MvPowerSeries.finSuccEquiv`. -/
noncomputable def finSuccHom (V : Type u) [CommRing V] (n : ℕ) :
    PowerSeries (MvPowerSeries (Fin n) V) →+* MvPowerSeries (Fin (n + 1)) V :=
  (MvPowerSeries.finSuccEquiv V n).symm.toRingHom

lemma finSuccHom_apply (n : ℕ) (f : PowerSeries (MvPowerSeries (Fin n) V)) :
    finSuccHom V n f = (MvPowerSeries.finSuccEquiv V n).symm f := rfl

lemma finSuccHom_X (n : ℕ) :
    finSuccHom V n PowerSeries.X = (X 0 : MvPowerSeries (Fin (n + 1)) V) := by
  rw [finSuccHom_apply, AlgEquiv.symm_apply_eq, MvPowerSeries.finSuccEquiv_X_zero]

lemma finSuccHom_C_X {n : ℕ} (j : Fin n) :
    finSuccHom V n (PowerSeries.C (X j)) = (X j.succ : MvPowerSeries (Fin (n + 1)) V) := by
  rw [finSuccHom_apply, AlgEquiv.symm_apply_eq, MvPowerSeries.finSuccEquiv_X_succ]

lemma finSuccHom_comp_C (n : ℕ) :
    (finSuccHom V n).comp ((PowerSeries.C).comp (C : V →+* MvPowerSeries (Fin n) V)) =
      (C : V →+* MvPowerSeries (Fin (n + 1)) V) :=
  MvPowerSeries.finSuccEquiv_comp_C

lemma finSuccHom_surjective (n : ℕ) : Function.Surjective (finSuccHom V n) :=
  (MvPowerSeries.finSuccEquiv V n).symm.surjective

/-- The maximal ideal of `V⟦x₁,…,x_n⟧` is generated by the variables together with the maximal
ideal of `V`. -/
theorem maximalIdeal_mvPowerSeries_eq (V : Type u) [CommRing V] [IsLocalRing V] (n : ℕ) :
    maximalIdeal (MvPowerSeries (Fin n) V) =
      Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) V)) ⊔
        Ideal.map (C : V →+* MvPowerSeries (Fin n) V) (maximalIdeal V) := by
  induction n with
  | zero =>
    have hrange : (Set.range (X : Fin 0 → MvPowerSeries (Fin 0) V)) = ∅ := by
      ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact i.elim0
    rw [hrange, Ideal.span_empty, bot_sup_eq]
    refine le_antisymm (fun f hf => ?_) map_C_maximalIdeal_le_mv
    have hfC : f = C (constantCoeff f) := by
      refine MvPowerSeries.ext fun α => ?_
      have hα : α = 0 := Finsupp.ext fun i => i.elim0
      subst hα
      simp
    rw [hfC]
    exact Ideal.mem_map_of_mem _ (mem_maximalIdeal_mvPowerSeries.mp hf)
  | succ n ih =>
    have key : Ideal.map (finSuccHom V n) (maximalIdeal (PowerSeries (MvPowerSeries (Fin n) V))) =
        maximalIdeal (MvPowerSeries (Fin (n + 1)) V) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ (finSuccHom_surjective n)
    rw [← key, maximalIdeal_powerSeries_eq (MvPowerSeries (Fin n) V), Ideal.map_sup,
      Ideal.map_span, Ideal.map_map, ih, Ideal.map_sup, Ideal.map_span, Ideal.map_map,
      RingHom.comp_assoc, finSuccHom_comp_C]
    have hset1 : ((finSuccHom V n) '' {(PowerSeries.X : PowerSeries (MvPowerSeries (Fin n) V))}) =
        {(X 0 : MvPowerSeries (Fin (n + 1)) V)} := by
      rw [Set.image_singleton, finSuccHom_X]
    have hset2 : (((finSuccHom V n).comp PowerSeries.C) ''
          Set.range (X : Fin n → MvPowerSeries (Fin n) V)) =
        Set.range (fun j : Fin n => (X j.succ : MvPowerSeries (Fin (n + 1)) V)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j => finSuccHom_C_X j)
    rw [hset1, hset2, ← sup_assoc, ← Ideal.span_union]
    congr 2
    ext y
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩

/-- For a field `k`, the maximal ideal of `k⟦x₁,…,x_n⟧` is generated by the variables. -/
theorem maximalIdeal_mvPowerSeries_of_field {n : ℕ} (k : Type u) [Field k] :
    maximalIdeal (MvPowerSeries (Fin n) k) = Ideal.span (Set.range MvPowerSeries.X) := by
  rw [maximalIdeal_mvPowerSeries_eq k n, IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot,
    sup_bot_eq]

/-- **A power series ring in finitely many variables over a Noetherian complete local ring is a
Noetherian complete local ring.**  (Noetherianness of `MvPowerSeries (Fin n) V` is
`MvPowerSeries.isNoetherianRing`; the Noetherian hypothesis is in fact not needed for the
completeness statement below.) -/
theorem isAdicComplete_maximalIdeal_mvPowerSeries (n : ℕ) (V : Type u) [CommRing V]
    [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V] :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) V)) (MvPowerSeries (Fin n) V) := by
  induction n with
  | zero =>
    have e : V ≃+* MvPowerSeries (Fin 0) V :=
      (MvPowerSeries.isEmptyEquiv (σ := Fin 0) (R := V)).symm.toRingEquiv
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, IsAdicComplete.congr_ringEquiv]
    infer_instance
  | succ n ih =>
    have e : MvPowerSeries (Fin (n + 1)) V ≃+* PowerSeries (MvPowerSeries (Fin n) V) :=
      (MvPowerSeries.finSuccEquiv V n).toRingEquiv
    rw [← IsAdicComplete.congr_ringEquiv (maximalIdeal (MvPowerSeries (Fin (n + 1)) V)) e,
      IsLocalRing.map_ringEquiv_maximalIdeal]
    exact @isAdicComplete_maximalIdeal_powerSeries _ _ _ ih

end MultiVariable

end DartLean
