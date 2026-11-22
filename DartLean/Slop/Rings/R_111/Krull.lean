module

public import DartLean.Slop.Rings.R_111.P_154
public import DartLean.Slop.Rings.R_111.Subsets
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Rings.R_111.Properties
public import DartLean.Slop.Rings.R_153.Krull

@[expose] public section

/-! # The prime ideals of `RING_000111`

Work in `S = R_111Op prm = A[[x; φ]]` (Puninski convention, `a x = x φ(a)`; `R_111 = Sᵒᵖ`).
The primes of `S` are exactly `0 ⊊ P₁ = {f₀ = 0} ⊊ P₂ = {f₀ ∈ yA}`, so the classical Krull
dimension is `2`.

* A prime `P` containing `f` with `f₀ = u ≠ 0`: every `g` with `u ∣ g₀` lies in `f S`
  (`R_111.exists_unit_mul_y_pow`, `R_111.exists_mul_right`), `u ∣ yᵉ`, and halving (`g r g` has
  constant term divisible by `y^{2j}` if `yʲ ∣ g₀`) brings this down to `y ∣ g₀`: `P = P₂`.
* A nonzero prime `P ⊆ P₁`: if `f ∈ P` has order `n` then `f x` has order `n + 1` with **unit**
  leading coefficient `φ(fₙ)` (`R_111.isUnit_phi`), so every series of order `> n` lies in
  `f x S ⊆ P`; halving on orders gives `P₁ ⊆ P`.
-/

namespace DartLean

namespace R_111

open SkewPowerSeries R_111 R_111

universe u

variable (prm : R_111.Param.{u})

/-- Shortcut: instance search for `NonUnitalNonAssocSemiring ↥(Aalg prm)` through the generic
subalgebra/`RatFunc` paths takes seconds per call. -/
noncomputable local instance (priority := high) instNUNASAalg :
    NonUnitalNonAssocSemiring (Aalg prm) :=
  (Aalg prm).toCommRing.toNonUnitalNonAssocSemiring

noncomputable local instance (priority := high) instRingAalg : Ring (Aalg prm) :=
  (Aalg prm).toRing

/-- `S = A[[x; φ]]`. -/
abbrev S : Type u := SkewPowerSeries (Aalg prm) (φ prm)

instance : IsDomain (S prm) := SkewPowerSeries.isDomain_of_injective (φ_injective prm)

/-- Coefficients below `k` vanish. -/
def Low (k : ℕ) (f : S prm) : Prop := ∀ q < k, f.coeff q = 0

variable {prm}

theorem low_mul {f g : S prm} {a b : ℕ} (hf : Low prm a f) (hg : Low prm b g) :
    Low prm (a + b) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq => ?_
  rw [Finset.mem_antidiagonal] at hpq
  rcases lt_or_ge pq.1 a with h | h
  · rw [hf _ h, iterate_map_zero (φ prm), zero_mul]
  · rw [hg _ (by omega), mul_zero]

variable (prm)

/-- The constant coefficient `S → A`. -/
noncomputable abbrev c0 : S prm →+* Aalg prm := constantCoeff

/-- `S → A → F`. -/
noncomputable abbrev c1 : S prm →+* F prm := (ev0 prm).comp (c0 prm)

/-- `P₁ = {f₀ = 0}`. -/
noncomputable def P1 : TwoSidedIdeal (S prm) := TwoSidedIdeal.ker (c0 prm)

/-- `P₂ = {f₀ ∈ yA}`. -/
noncomputable def P2 : TwoSidedIdeal (S prm) := TwoSidedIdeal.ker (c1 prm)

variable {prm}

theorem ev0_yA : ev0 prm (yA prm) = 0 := by
  rw [yA, ev0_algebraMap, Polynomial.coeff_X_zero]

/-- `ev0 a = 0 ↔ y ∣ a`. -/
theorem ev0_eq_zero_iff (a : Aalg prm) : ev0 prm a = 0 ↔ yA prm ∣ a := by
  constructor
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · exact dvd_zero _
    obtain ⟨n, v, hv, rfl⟩ := exists_unit_mul_y_pow prm ha
    rcases n with _ | n
    · exact absurd (by simpa using h) ((isUnit_iff_ev0_ne_zero prm v).mp hv)
    · exact ⟨v * yA prm ^ n, by ring⟩
  · rintro ⟨b, rfl⟩
    rw [map_mul, ev0_yA, zero_mul]

theorem eq_P2 {P : TwoSidedIdeal (S prm)} (hP : IsPrimeIdeal P) {f : S prm} (hf : f ∈ P)
    (hf0 : f.coeff 0 ≠ 0) : P = P2 prm := by
  obtain ⟨e, v, hv, hfe⟩ := exists_unit_mul_y_pow prm hf0
  let Q : ℕ → Prop := fun j => ∀ g : S prm, yA prm ^ j ∣ g.coeff 0 → g ∈ P
  have hQ1 : Q 1 := by
    refine DartLean.R_153.Krull.halving e (fun j hj g hg => ?_) (fun j hQ g hg => ?_)
    · obtain ⟨c, hc⟩ := exists_mul_right prm (a := g) (b := f) (m := 0) hf0
        (fun q hq => absurd hq (Nat.not_lt_zero _)) (fun q hq => absurd hq (Nat.not_lt_zero _))
        (by
          rw [hfe, hv.mul_left_dvd]
          exact (pow_dvd_pow _ hj).trans hg)
      rw [← hc]
      exact P.mul_mem_right _ _ hf
    · refine (hP.2 g g fun r => hQ _ ?_).elim id id
      obtain ⟨d, hd⟩ := hg
      refine ⟨d * r.coeff 0 * d, ?_⟩
      change constantCoeff (g * r * g) = _
      rw [map_mul, map_mul, constantCoeff_apply, constantCoeff_apply, hd]
      ring
  apply le_antisymm
  · intro g hg
    change g ∈ TwoSidedIdeal.ker (c1 prm)
    rw [TwoSidedIdeal.mem_ker]
    by_contra hne
    apply hP.1
    have hu : IsUnit g := by
      rw [isUnit_iff_isUnit_constantCoeff, constantCoeff_apply, isUnit_iff_ev0_ne_zero]
      exact hne
    obtain ⟨g', hg'⟩ := hu.exists_left_inv
    exact TwoSidedIdeal.eq_top _ (hg' ▸ P.mul_mem_left _ _ hg)
  · intro g hg
    change g ∈ TwoSidedIdeal.ker (c1 prm) at hg
    rw [TwoSidedIdeal.mem_ker] at hg
    exact hQ1 g (by rw [pow_one]; exact (ev0_eq_zero_iff _).mp hg)

theorem coeff_mul_X_succ (f : S prm) (n : ℕ) (hf : Low prm n f) :
    (f * (X : S prm)).coeff (n + 1) = φ prm (f.coeff n) := by
  have h := coeff_add_ord_mul (f := (f : SkewPowerSeries (Aalg prm) (φ prm)))
    (g := (X : SkewPowerSeries (Aalg prm) (φ prm))) (a := n) (b := 1) hf
    (fun q hq => by obtain rfl : q = 0 := by omega
                    simp [coeff_X])
  rw [h]
  simp [coeff_X]

theorem eq_P1 {P : TwoSidedIdeal (S prm)} (hP : IsPrimeIdeal P) (hle : P ≤ P1 prm) (hne : P ≠ ⊥) :
    P = P1 prm := by
  obtain ⟨f, hfP, hf0⟩ : ∃ f ∈ P, f ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  obtain ⟨n, hn, hnlt⟩ := exists_ord hf0
  have hfx : f * (X : S prm) ∈ P := P.mul_mem_right _ _ hfP
  have hlow : Low prm (n + 1) (f * (X : S prm)) := by
    have := low_mul (prm := prm) (f := f) (g := X) (a := n) (b := 1) hnlt (fun q hq => by
      obtain rfl : q = 0 := by omega
      simp [coeff_X])
    exact this
  have hlead : (f * (X : S prm)).coeff (n + 1) = φ prm (f.coeff n) :=
    coeff_mul_X_succ f n hnlt
  have hunit : IsUnit ((f * (X : S prm)).coeff (n + 1)) := hlead ▸ isUnit_phi prm hn
  let Q : ℕ → Prop := fun j => ∀ g : S prm, Low prm j g → g ∈ P
  have hQ1 : Q 1 := by
    refine DartLean.R_153.Krull.halving (n + 1) (fun j hj g hg => ?_) (fun j hQ g hg => ?_)
    · obtain ⟨c, hc⟩ := exists_mul_right prm (a := g) (b := f * X) (m := n + 1) hunit.ne_zero
        hlow (fun q hq => hg q (by omega)) hunit.dvd
      rw [← hc]
      exact P.mul_mem_right _ _ hfx
    · refine (hP.2 g g fun r => hQ _ ?_).elim id id
      have := low_mul (low_mul hg (fun q hq => absurd hq (Nat.not_lt_zero _) : Low prm 0 r)) hg
      rwa [add_zero, ← two_mul] at this
  apply le_antisymm hle
  intro g hg
  change g ∈ TwoSidedIdeal.ker (c0 prm) at hg
  rw [TwoSidedIdeal.mem_ker] at hg
  exact hQ1 g fun q hq => by
    obtain rfl : q = 0 := by omega
    exact hg

variable (prm)

theorem bot_isPrime : IsPrimeIdeal (⊥ : TwoSidedIdeal (S prm)) := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have : (1 : S prm) ∈ (⊥ : TwoSidedIdeal (S prm)) := h ▸ TwoSidedIdeal.mem_top (x := (1 : S prm))
    exact one_ne_zero ((TwoSidedIdeal.mem_bot _).mp this)
  · have h1 := (TwoSidedIdeal.mem_bot _).mp (hab 1)
    rw [mul_one] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ((TwoSidedIdeal.mem_bot _).mpr h)
    · exact Or.inr ((TwoSidedIdeal.mem_bot _).mpr h)

theorem bot_lt_P1 : (⊥ : TwoSidedIdeal (S prm)) < P1 prm := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have hX : (X : S prm) ∈ P1 prm := by
    change (X : S prm) ∈ TwoSidedIdeal.ker (c0 prm)
    rw [TwoSidedIdeal.mem_ker, constantCoeff_apply, coeff_X]; rfl
  rw [← h] at hX
  exact X_ne_zero ((TwoSidedIdeal.mem_bot _).mp hX)

theorem P1_lt_P2 : P1 prm < P2 prm := by
  refine lt_of_le_of_ne (fun g hg => ?_) fun h => ?_
  · change g ∈ TwoSidedIdeal.ker (c0 prm) at hg
    change g ∈ TwoSidedIdeal.ker (c1 prm)
    rw [TwoSidedIdeal.mem_ker] at hg ⊢
    rw [RingHom.comp_apply, hg, map_zero]
  · have hy : (C (yA prm) : S prm) ∈ P2 prm := by
      change (C (yA prm) : S prm) ∈ TwoSidedIdeal.ker (c1 prm)
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply]
      simp [ev0_yA]
    rw [← h] at hy
    change (C (yA prm) : S prm) ∈ TwoSidedIdeal.ker (c0 prm) at hy
    rw [TwoSidedIdeal.mem_ker, constantCoeff_apply, coeff_C, ite_eq_left rfl] at hy
    exact DartLean.R_111.yA_ne_zero (prm := prm) hy

/-- **`dim A[[x; φ]] = 2`.** -/
theorem ringClassicalKrullDim_S : ringClassicalKrullDim (S prm) = 2 := by
  change ringClassicalKrullDim (S prm) = ((2 : ℕ) : WithBot ℕ∞)
  refine ringClassicalKrullDim_eq_of_primes_chain ![⊥, P1 prm, P2 prm] ?_ ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact bot_lt_P1 prm
    · exact P1_lt_P2 prm
  · intro k
    fin_cases k
    · exact bot_isPrime prm
    · refine ⟨fun h => ?_, fun a b hab => ?_⟩
      · have h' : P1 prm = ⊤ := h
        have h1 : (1 : S prm) ∈ P1 prm := h' ▸ TwoSidedIdeal.mem_top (x := (1 : S prm))
        change (1 : S prm) ∈ TwoSidedIdeal.ker (c0 prm) at h1
        rw [TwoSidedIdeal.mem_ker, map_one] at h1
        exact one_ne_zero h1
      · have h1 := hab 1
        change a * 1 * b ∈ TwoSidedIdeal.ker (c0 prm) at h1
        rw [TwoSidedIdeal.mem_ker, mul_one, map_mul] at h1
        rcases mul_eq_zero.mp h1 with h | h
        · exact Or.inl ((TwoSidedIdeal.mem_ker (c0 prm)).mpr h)
        · exact Or.inr ((TwoSidedIdeal.mem_ker (c0 prm)).mpr h)
    · exact isPrimeIdeal_ker (c1 prm)
  · intro P hP
    by_cases h : ∃ f ∈ P, f.coeff 0 ≠ 0
    · obtain ⟨f, hf, hf0⟩ := h
      exact ⟨2, eq_P2 hP hf hf0⟩
    · push Not at h
      by_cases hb : P = ⊥
      · exact ⟨0, hb⟩
      · refine ⟨1, eq_P1 hP (fun f hf => ?_) hb⟩
        change f ∈ TwoSidedIdeal.ker (c0 prm)
        rw [TwoSidedIdeal.mem_ker]
        exact h f hf

end R_111

end DartLean
