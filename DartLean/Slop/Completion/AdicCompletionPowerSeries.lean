module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

open PowerSeries IsLocalRing AdicCompletion

/-! # The `𝔪`-adic completion of `R⟦X⟧`

For a **local** ring `R` with maximal ideal `𝔪`, write `𝔫 = maximalIdeal R⟦X⟧` (`R⟦X⟧` is local by
`isLocalRing_powerSeries`).  This file proves the *unconditional* isomorphism

`AdicCompletion 𝔫 R⟦X⟧ ≃+* (AdicCompletion 𝔪 R)⟦X⟧`

("the completion of the power series ring is the power series ring over the completion"), with **no
Noetherian / finitely-generated hypothesis on `𝔪`**.

The naive proof *does* need `𝔪` finitely generated: it wants
`𝔪 · R⟦X⟧ = 𝔪⟦X⟧` (coefficientwise), which fails badly for non-f.g. `𝔪`.  The proof below avoids
that step entirely.  The key computation (`mem_nId_pow_iff`) is the **exact** description

`𝔫 ^ n = {f | ∀ k < n, coeff k f ∈ 𝔪 ^ (n - k)}`

— no condition at all on the coefficients in degrees `≥ n`.  The `⊆` half is
`𝔫 ^ n = Σ_{i+j=n} 𝔪 ^ i X ^ j R⟦X⟧` together with the (always true, non-f.g.-free) containment
`𝔪 ^ i R⟦X⟧ ⊆ 𝔪 ^ i⟦X⟧`; the `⊇` half splits `f = Σ_{k<n} (coeff k f) X ^ k + X ^ n g`, where the
first summand is a *finite* sum and so lands in `Σ 𝔪 ^ (n-k) X ^ k R⟦X⟧` without any f.g. input.

From that description, `R⟦X⟧ ⧸ 𝔫 ^ n` is presented by "the coefficients below `n`, the `k`-th one
taken mod `𝔪 ^ (n-k)`", and the inverse limit over `n` reassembles into `(AdicCompletion 𝔪 R)⟦X⟧`.

The map is built in the direction `Ψ : (AdicCompletion 𝔪 R)⟦X⟧ →+* AdicCompletion 𝔫 R⟦X⟧`, because
that is the direction in which each level `n` is a *ring* homomorphism obtained from a universal
property (`RingHom.liftOfSurjective` applied to `PowerSeries.map (R → R ⧸ 𝔪 ^ n)`), so no
multiplicativity has to be checked by hand.  `Ψ` is then shown bijective and inverted.

Downstream: `MP_14 P_120` (analytically unramified is stable under `R ↦ R⟦X⟧`), in
`DartLean/Slop/RingProperties/P_120/Meta.lean`. -/

namespace AdicCompletionPowerSeries

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Level-`n` evaluation of an adic completion, packaged as a **ring** homomorphism in the
`I ^ n • ⊤` presentation that `AdicCompletion` actually uses (Mathlib's `AdicCompletion.evalₐ`
targets `R ⧸ I ^ n` instead, forcing a `quotientEquivAlgOfEq` conversion at every step).  All four
`RingHom` fields are definitional. -/
noncomputable def valHom (I : Ideal R) (n : ℕ) :
    AdicCompletion I R →+* R ⧸ (I ^ n • ⊤ : Ideal R) where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsLocalRing R] in
@[simp] theorem valHom_apply (I : Ideal R) (n : ℕ) (x : AdicCompletion I R) :
    valHom I n x = x.val n := rfl

omit [IsLocalRing R] in
theorem smul_top_eq (I : Ideal R) : (I • ⊤ : Ideal R) = I := by ext x; simp

variable (R) in
/-- The maximal ideal of `R⟦X⟧`, described concretely as `constantCoeff ⁻¹ 𝔪`.  Using this
description rather than `maximalIdeal R⟦X⟧` keeps the statements below free of the
(non-instance) `IsLocalRing R⟦X⟧` argument; `nId_eq_maximalIdeal` identifies the two. -/
noncomputable def nId : Ideal R⟦X⟧ := Ideal.comap (constantCoeff (R := R)) (maximalIdeal R)

theorem mem_nId {f : R⟦X⟧} : f ∈ nId R ↔ constantCoeff f ∈ maximalIdeal R := Iff.rfl

theorem nId_eq_maximalIdeal [IsLocalRing R⟦X⟧] : nId R = maximalIdeal R⟦X⟧ := by
  ext f
  rw [mem_nId, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem X_mem_nId : (X : R⟦X⟧) ∈ nId R := by
  rw [mem_nId, constantCoeff_X]; exact Submodule.zero_mem _

/-- `C` maps `𝔪 ^ j` into `𝔫 ^ j`. -/
theorem C_mem_nId_pow {a : R} {j : ℕ} (ha : a ∈ maximalIdeal R ^ j) :
    (C a : R⟦X⟧) ∈ nId R ^ j := by
  have hmap : (maximalIdeal R).map (C (R := R)) ≤ nId R := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simpa [mem_nId] using hx
  have h1 : (C a : R⟦X⟧) ∈ ((maximalIdeal R) ^ j).map (C (R := R)) := Ideal.mem_map_of_mem _ ha
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hmap j h1

/-- **Half of the exact description of `𝔫 ^ n`.**  If `f ∈ 𝔫 ^ n` then `coeff k f ∈ 𝔪 ^ (n - k)`
for every `k` (vacuous for `k ≥ n`, where `𝔪 ^ 0 = ⊤`). -/
theorem coeff_mem_of_mem_nId_pow :
    ∀ (n : ℕ) {f : R⟦X⟧}, f ∈ nId R ^ n → ∀ k, coeff k f ∈ maximalIdeal R ^ (n - k) := by
  intro n
  induction n with
  | zero => intro f _ k; simp
  | succ n ih =>
    intro f hf k
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun p hp => ?_
      have hp' : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
      · have hi : p.1 = k := by omega
        have hb0 : coeff 0 b ∈ maximalIdeal R := by
          rw [coeff_zero_eq_constantCoeff_apply]; exact hb
        have hmul : coeff p.1 a * coeff p.2 b ∈ maximalIdeal R ^ (n - k + 1) := by
          rw [pow_succ, hi, h0]
          exact Ideal.mul_mem_mul (ih ha k) hb0
        exact Ideal.pow_le_pow_right (by omega) hmul
      · have hle : n + 1 - k ≤ n - p.1 := by omega
        exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hle (ih ha p.1))
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- **The other half.**  If `coeff k f ∈ 𝔪 ^ (n - k)` for every `k < n` then `f ∈ 𝔫 ^ n`.  Note
there is no condition on the coefficients of degree `≥ n`. -/
theorem mem_nId_pow_of_coeff_mem {n : ℕ} {f : R⟦X⟧}
    (h : ∀ k < n, coeff k f ∈ maximalIdeal R ^ (n - k)) : f ∈ nId R ^ n := by
  classical
  set p : R⟦X⟧ := ∑ k ∈ Finset.range n, C (coeff k f) * X ^ k with hp
  have hcoeff : ∀ m < n, coeff m p = coeff m f := by
    intro m hm
    rw [hp, map_sum]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range n) m (fun k => coeff k f)]
    simp [Finset.mem_range.mpr hm]
  have hpmem : p ∈ nId R ^ n := by
    refine Ideal.sum_mem _ fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have h1 : (C (coeff k f) : R⟦X⟧) ∈ nId R ^ (n - k) := C_mem_nId_pow (h k hk')
    have h2 : (X : R⟦X⟧) ^ k ∈ nId R ^ k := Ideal.pow_mem_pow X_mem_nId k
    have h3 := Ideal.mul_mem_mul h1 h2
    rwa [← pow_add, Nat.sub_add_cancel hk'.le] at h3
  have hdvd : (X : R⟦X⟧) ^ n ∣ f - p := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hcoeff m hm, sub_self]
  obtain ⟨g, hg⟩ := hdvd
  have hfp : f = p + X ^ n * g := by rw [← hg]; ring
  rw [hfp]
  exact Ideal.add_mem _ hpmem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow X_mem_nId n))

/-- **The exact description of the powers of the maximal ideal of `R⟦X⟧`.** -/
theorem mem_nId_pow_iff {n : ℕ} {f : R⟦X⟧} :
    f ∈ nId R ^ n ↔ ∀ k < n, coeff k f ∈ maximalIdeal R ^ (n - k) :=
  ⟨fun h k _ => coeff_mem_of_mem_nId_pow n h k, mem_nId_pow_of_coeff_mem⟩

/-! ### The level-`n` maps -/

variable (R) in
/-- Reduction of all coefficients mod `𝔪 ^ n`. -/
noncomputable def Qmap (n : ℕ) :
    R⟦X⟧ →+* (R ⧸ (maximalIdeal R ^ n • ⊤ : Ideal R))⟦X⟧ :=
  PowerSeries.map (Ideal.Quotient.mk _)

theorem Qmap_surjective (n : ℕ) : Function.Surjective (Qmap R n) :=
  PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective

theorem ker_Qmap_le (n : ℕ) :
    RingHom.ker (Qmap R n) ≤ RingHom.ker (Ideal.Quotient.mk (nId R ^ n • ⊤ : Ideal R⟦X⟧)) := by
  intro f hf
  rw [RingHom.mem_ker, PowerSeries.ext_iff] at hf
  rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq]
  refine mem_nId_pow_of_coeff_mem fun k _ => ?_
  have := hf k
  rw [Qmap, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq] at this
  exact Ideal.pow_le_pow_right (Nat.sub_le n k) this

variable (R) in
/-- The induced surjection `(R ⧸ 𝔪 ^ n)⟦X⟧ →+* R⟦X⟧ ⧸ 𝔫 ^ n`.  It exists because
`𝔪 ^ n⟦X⟧ ⊆ 𝔫 ^ n` — the one containment between the two filtrations that always holds. -/
noncomputable def alpha (n : ℕ) :
    (R ⧸ (maximalIdeal R ^ n • ⊤ : Ideal R))⟦X⟧ →+*
      R⟦X⟧ ⧸ (nId R ^ n • ⊤ : Ideal R⟦X⟧) :=
  (Qmap R n).liftOfSurjective (Qmap_surjective n) ⟨Ideal.Quotient.mk _, ker_Qmap_le n⟩

theorem alpha_Qmap (n : ℕ) (u : R⟦X⟧) :
    alpha R n (Qmap R n u) = Ideal.Quotient.mk _ u :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ u

variable (R) in
/-- The level-`n` component of `Ψ`. -/
noncomputable def Theta (n : ℕ) :
    (AdicCompletion (maximalIdeal R) R)⟦X⟧ →+* R⟦X⟧ ⧸ (nId R ^ n • ⊤ : Ideal R⟦X⟧) :=
  (alpha R n).comp (PowerSeries.map (valHom (maximalIdeal R) n))

/-- The characterizing property of `Theta`: any `u : R⟦X⟧` whose `k`-th coefficient reduces to the
level-`n` component of the `k`-th coefficient of `F`, *for every* `k`, represents `Theta n F`. -/
theorem Theta_eq {n : ℕ} {F : (AdicCompletion (maximalIdeal R) R)⟦X⟧} {u : R⟦X⟧}
    (hu : ∀ k, (coeff k F).val n = Submodule.Quotient.mk (coeff k u)) :
    Theta R n F = Submodule.Quotient.mk u := by
  have hQ : Qmap R n u = PowerSeries.map (valHom (maximalIdeal R) n) F := by
    ext k
    rw [Qmap, coeff_map, coeff_map, valHom_apply, hu k]
    rfl
  rw [Theta, RingHom.comp_apply, ← hQ, alpha_Qmap]
  rfl

theorem exists_Theta_lift (n : ℕ) (F : (AdicCompletion (maximalIdeal R) R)⟦X⟧) :
    ∃ u : R⟦X⟧, ∀ k, (coeff k F).val n = Submodule.Quotient.mk (coeff k u) := by
  obtain ⟨u, hu⟩ := Qmap_surjective (R := R) n (PowerSeries.map (valHom (maximalIdeal R) n) F)
  refine ⟨u, fun k => ?_⟩
  have := congrArg (coeff k) hu
  rw [Qmap, coeff_map, coeff_map, valHom_apply] at this
  exact this.symm

theorem Theta_compat {m n : ℕ} (hmn : m ≤ n) (F : (AdicCompletion (maximalIdeal R) R)⟦X⟧) :
    AdicCompletion.transitionMap (nId R) R⟦X⟧ hmn (Theta R n F) = Theta R m F := by
  obtain ⟨u, hu⟩ := exists_Theta_lift n F
  obtain ⟨v, hv⟩ := exists_Theta_lift m F
  rw [Theta_eq hu, Theta_eq hv]
  rw [show (Submodule.Quotient.mk u : R⟦X⟧ ⧸ (nId R ^ n • ⊤ : Ideal R⟦X⟧)) =
      Submodule.mkQ _ u from rfl, Submodule.factor_mk]
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq, smul_top_eq]
  refine mem_nId_pow_of_coeff_mem fun k _ => ?_
  have hstep : (coeff k F).val m = Submodule.Quotient.mk (coeff k u) := by
    rw [← (coeff k F).property hmn, hu k]
    exact Submodule.factor_mk _ _
  have : (Submodule.Quotient.mk (coeff k u) : R ⧸ (maximalIdeal R ^ m • ⊤ : Ideal R)) =
      Submodule.Quotient.mk (coeff k v) := by rw [← hstep, hv k]
  rw [Submodule.Quotient.eq, smul_top_eq] at this
  rw [map_sub]
  exact Ideal.pow_le_pow_right (Nat.sub_le m k) this

variable (R) in
/-- **`Ψ : (AdicCompletion 𝔪 R)⟦X⟧ →+* AdicCompletion 𝔫 R⟦X⟧`.** -/
noncomputable def Psi :
    (AdicCompletion (maximalIdeal R) R)⟦X⟧ →+* AdicCompletion (nId R) R⟦X⟧ where
  toFun F := ⟨fun n => Theta R n F, fun hmn => Theta_compat hmn F⟩
  map_one' := Subtype.ext (funext fun n => map_one (Theta R n))
  map_mul' x y := Subtype.ext (funext fun n => map_mul (Theta R n) x y)
  map_zero' := Subtype.ext (funext fun n => map_zero (Theta R n))
  map_add' x y := Subtype.ext (funext fun n => map_add (Theta R n) x y)

@[simp] theorem Psi_val (F : (AdicCompletion (maximalIdeal R) R)⟦X⟧) (n : ℕ) :
    (Psi R F).val n = Theta R n F := rfl

theorem Psi_injective : Function.Injective (Psi R) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  refine AdicCompletion.ext fun j => ?_
  rw [AdicCompletion.val_zero_apply]
  obtain ⟨u, hu⟩ := exists_Theta_lift (R := R) (k + j) F
  have hzero : Theta R (k + j) F = 0 := by rw [← Psi_val F (k + j), hF]; rfl
  rw [Theta_eq hu] at hzero
  have humem : u ∈ nId R ^ (k + j) := by
    have := (Submodule.Quotient.mk_eq_zero _).mp hzero
    rwa [smul_top_eq] at this
  have hcoeff : coeff k u ∈ maximalIdeal R ^ j := by
    have := coeff_mem_of_mem_nId_pow (k + j) humem k
    simpa using this
  have hjle : j ≤ k + j := Nat.le_add_left j k
  rw [← (coeff k F).property hjle, hu k]
  rw [show (Submodule.Quotient.mk (coeff k u) :
      R ⧸ (maximalIdeal R ^ (k + j) • ⊤ : Ideal R)) = Submodule.mkQ _ (coeff k u) from rfl,
    Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_top_eq]
  · exact hcoeff

theorem Psi_surjective : Function.Surjective (Psi R) := by
  classical
  intro ξ
  choose u hu using fun n => Submodule.Quotient.mk_surjective
    (nId R ^ n • ⊤ : Ideal R⟦X⟧) (ξ.val n)
  -- the chosen representatives form a Cauchy sequence for the `𝔫`-adic filtration
  have hcompat : ∀ {m n : ℕ}, m ≤ n → u n - u m ∈ nId R ^ m := by
    intro m n hmn
    have h1 : (Submodule.Quotient.mk (u n) : R⟦X⟧ ⧸ (nId R ^ m • ⊤ : Ideal R⟦X⟧))
        = Submodule.Quotient.mk (u m) := by
      rw [hu m, ← ξ.property hmn, ← hu n]
      exact (Submodule.factor_mk _ _).symm
    rw [Submodule.Quotient.eq, smul_top_eq] at h1
    exact h1
  -- coefficientwise this gives, for each `k`, an `𝔪`-adic Cauchy sequence in `R`
  have hcauchy : ∀ k : ℕ, IsAdicCauchy (maximalIdeal R) R
      (fun j => coeff k (u (k + j))) := by
    intro k i j hij
    rw [SModEq.sub_mem, smul_top_eq]
    have h3 := coeff_mem_of_mem_nId_pow (k + i)
      (hcompat (show k + i ≤ k + j by omega)) k
    rw [map_sub] at h3
    have h2 : coeff k (u (k + j)) - coeff k (u (k + i)) ∈ maximalIdeal R ^ i := by simpa using h3
    have h4 := neg_mem h2
    rwa [neg_sub] at h4
  set c : ℕ → AdicCompletion (maximalIdeal R) R := fun k =>
    AdicCompletion.mk (maximalIdeal R) R ⟨fun j => coeff k (u (k + j)), hcauchy k⟩ with hc
  have hcval : ∀ k j : ℕ, (c k).val j = Submodule.Quotient.mk (coeff k (u (k + j))) := by
    intro k j; rfl
  refine ⟨PowerSeries.mk c, ?_⟩
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨w, hw⟩ := exists_Theta_lift (R := R) n (PowerSeries.mk c)
  rw [Psi_val, Theta_eq hw, ← hu n, Submodule.Quotient.eq, smul_top_eq]
  refine mem_nId_pow_of_coeff_mem fun k hk => ?_
  -- `coeff k w ≡ coeff k (u (k+n))` mod `𝔪 ^ n` …
  have e1 : coeff k (u (k + n)) - coeff k w ∈ maximalIdeal R ^ n := by
    have := hw k
    rw [coeff_mk, hcval k n] at this
    rw [← smul_top_eq (maximalIdeal R ^ n), ← Submodule.Quotient.eq]
    exact this
  -- … and `coeff k (u (k+n)) ≡ coeff k (u n)` mod `𝔪 ^ (n - k)`
  have e2 : coeff k (u (k + n)) - coeff k (u n) ∈ maximalIdeal R ^ (n - k) := by
    have h3 := coeff_mem_of_mem_nId_pow n (hcompat (Nat.le_add_left n k)) k
    rwa [map_sub] at h3
  have e1' : coeff k (u (k + n)) - coeff k w ∈ maximalIdeal R ^ (n - k) :=
    Ideal.pow_le_pow_right (Nat.sub_le n k) e1
  have : coeff k w - coeff k (u n) =
      (coeff k (u (k + n)) - coeff k (u n)) - (coeff k (u (k + n)) - coeff k w) := by ring
  rw [map_sub, this]
  exact Ideal.sub_mem _ e2 e1'

variable (R) in
/-- **The `𝔪`-adic completion of `R⟦X⟧` is the power series ring over the completion of `R`.**

`AdicCompletion 𝔫 R⟦X⟧ ≃+* (AdicCompletion 𝔪 R)⟦X⟧`, where `𝔫 = nId R = maximalIdeal R⟦X⟧`.

Valid for **every** local ring `R`: no Noetherian hypothesis, and in particular `𝔪` need not be
finitely generated. -/
noncomputable def adicCompletionPowerSeriesEquiv :
    AdicCompletion (nId R) R⟦X⟧ ≃+* (AdicCompletion (maximalIdeal R) R)⟦X⟧ :=
  (RingEquiv.ofBijective (Psi R) ⟨Psi_injective, Psi_surjective⟩).symm

end AdicCompletionPowerSeries

end DartLean
