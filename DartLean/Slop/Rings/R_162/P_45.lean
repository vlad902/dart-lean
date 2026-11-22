module

public import DartLean.Slop.Rings.R_162.RankCompletion
public import DartLean.Slop.BaerStar.HatRank
public import DartLean.Slop.Regular.RankNilpotentSum

@[expose] public section

/-! # `RING_000162` is not strongly π-regular (`PROP_000045`)

`R_162 prm ≅ Ŝ` (`R_162.Param.hatEquiv`), the rank completion of the AW\*-factor `S`, and we
apply `RankNilpotentSum.not_P_45_of_blocks` in `Ŝ` with blocks built in `S` from the dyadic
scales `s⁽ⁿ⁾` of the dimension theory (`BaerStar.DimensionAxioms.scale`, refining each other:
`s⁽ⁿ⁺ʲ⁾(2ʲ k) = s⁽ⁿ⁾(k)`):

* `T j = s⁽ʲ⁾(2ʲ - 1)` is an increasing chain of projections, `e j = T (j+1) - T j`
  (`D (e j) = 2^{-(j+1)}`) are orthogonal;
* at level `m = 2j + 2`, `T j = s⁽ᵐ⁾(α)` and `T (j+1) = s⁽ᵐ⁾(β)` with `β - α = 2^{j+1} ≥ j + 2`,
  so `e j` contains the `j + 2` consecutive scale pieces `p t = s⁽ᵐ⁾(α+t+1) - s⁽ᵐ⁾(α+t)`; all
  pieces are `~ s⁽ᵐ⁾(1)`, so there are partial isometries `w t` with `w t w t* = p t`,
  `w t* w t = p (t+1)`, and `b j = Σ_{t ≤ j} w t` has `b j ^ (j+1) ≠ 0 = b j ^ (j+2)`
  (`RankNilpotentSum.chain_*`).

Everything is pushed into `Ŝ` along the injective ring map `toHat`. -/

namespace DartLean

open BaerStar RankNilpotentSum

namespace R_162

section Generic

variable {A : Type*} [Ring A] [StarRing A] (hA : DimensionAxioms A)

/-- Products along an increasing chain of projections. -/
theorem scale_mul_of_le {n : ℕ} (T : Scale A n) {i j : ℕ} (h : i ≤ j) :
    T.s j * T.s i = T.s i ∧ T.s i * T.s j = T.s i :=
  ⟨T.le_of_le h, PLE.mul_left (T.proj i) (T.proj j) (T.le_of_le h)⟩

/-- A scale piece inside an interval of the scale. -/
theorem interval_mul_piece {n : ℕ} (T : Scale A n) {a c k : ℕ} (hak : a ≤ k) (hkc : k + 1 ≤ c) :
    (T.s c - T.s a) * (T.s (k + 1) - T.s k) = T.s (k + 1) - T.s k ∧
      (T.s (k + 1) - T.s k) * (T.s c - T.s a) = T.s (k + 1) - T.s k := by
  have h1 := scale_mul_of_le T hkc
  have h2 := scale_mul_of_le T (show k ≤ c by omega)
  have h3 := scale_mul_of_le T (show a ≤ k + 1 by omega)
  have h4 := scale_mul_of_le T hak
  constructor
  · rw [sub_mul, mul_sub, mul_sub, h1.1, h2.1, h3.2, h4.2]; abel
  · rw [sub_mul, mul_sub, mul_sub, h1.2, h2.2, h3.1, h4.1]; abel

/-- The block chain `T j = s⁽ʲ⁾(2ʲ - 1)`. -/
noncomputable def Tc (j : ℕ) : A := (hA.scale j).s (2 ^ j - 1)

theorem Tc_proj (j : ℕ) : IsStarProjection (Tc hA j) := (hA.scale j).proj _

theorem Tc_mono (j : ℕ) : Tc hA j ≤ₚ Tc hA (j + 1) := by
  have h := hA.scale_two_mul j (2 ^ j - 1)
  rw [Tc, Tc, ← h]
  apply (hA.scale (j + 1)).le_of_le
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- The block idempotents. -/
noncomputable def eB (j : ℕ) : A := Tc hA (j + 1) - Tc hA j

theorem eB_proj (j : ℕ) : IsStarProjection (eB hA j) :=
  isStarProjection_sub (Tc_proj hA j) (Tc_proj hA (j + 1)) (Tc_mono hA j)

theorem eB_orth {i j : ℕ} (h : i ≠ j) : eB hA i * eB hA j = 0 :=
  chain_orth (Tc_proj hA) (Tc_mono hA) h

/-- The fine level of block `j`. -/
abbrev lev (j : ℕ) : ℕ := j + (j + 2)

/-- Start of block `j` at its fine level. -/
abbrev α (j : ℕ) : ℕ := 2 ^ (j + 2) * (2 ^ j - 1)

/-- End of block `j` at its fine level. -/
abbrev β (j : ℕ) : ℕ := 2 ^ (j + 1) * (2 ^ (j + 1) - 1)

theorem Tc_eq_α (j : ℕ) : Tc hA j = (hA.scale (lev j)).s (α j) :=
  (hA.scale_pow_mul j (j + 2) (2 ^ j - 1)).symm

theorem Tc_succ_eq_β (j : ℕ) : Tc hA (j + 1) = (hA.scale (lev j)).s (β j) := by
  have h := hA.scale_pow_mul (j + 1) (j + 1) (2 ^ (j + 1) - 1)
  rw [show j + 1 + (j + 1) = j + (j + 2) by omega] at h
  exact h.symm

theorem α_add_le_β (j : ℕ) : α j + (j + 2) ≤ β j := by
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ j = Q + 1 := ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  have hjQ : j ≤ Q := by have := Nat.lt_two_pow_self (n := j); omega
  simp only [α, β, pow_succ, hQ]
  rw [show (Q + 1) * 2 - 1 = 2 * Q + 1 by omega, show Q + 1 - 1 = Q by omega]
  nlinarith

theorem β_le (j : ℕ) : β j ≤ 2 ^ lev j := by
  simp only [β, lev]
  calc 2 ^ (j + 1) * (2 ^ (j + 1) - 1) ≤ 2 ^ (j + 1) * 2 ^ (j + 1) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 ^ (j + (j + 2)) := by rw [← pow_add]; ring_nf

/-- The scale pieces of block `j`. -/
noncomputable def pp (j t : ℕ) : A :=
  (hA.scale (lev j)).s (α j + t + 1) - (hA.scale (lev j)).s (α j + t)

theorem pp_proj (j t : ℕ) : IsStarProjection (pp hA j t) :=
  (hA.scale (lev j)).sub_proj (Nat.le_succ _)

theorem pp_orth (j : ℕ) {s t : ℕ} (h : s ≠ t) : pp hA j s * pp hA j t = 0 :=
  chain_orth (hA.scale (lev j)).proj (hA.scale (lev j)).mono (by omega)

theorem pp_ne_zero [Nontrivial A] (j t : ℕ) (ht : t ≤ j + 1) : pp hA j t ≠ 0 := by
  have := α_add_le_β j
  have := β_le j
  exact sub_ne_zero.mpr ((hA.scale (lev j)).piece_ne hA.baer (by omega))

theorem pp_sequiv (j t : ℕ) (ht : t ≤ j) : SEquiv (pp hA j t) (pp hA j (t + 1)) := by
  have := α_add_le_β j
  have := β_le j
  have h1 := (hA.scale (lev j)).piece (α j + t) (by omega)
  have h2 := (hA.scale (lev j)).piece (α j + (t + 1)) (by omega)
  exact SEquiv.trans hA.baer (pp_proj hA j t) h1 h2.symm

theorem eB_mul_pp (j t : ℕ) (ht : t ≤ j + 1) :
    eB hA j * pp hA j t = pp hA j t ∧ pp hA j t * eB hA j = pp hA j t := by
  have := α_add_le_β j
  rw [eB, Tc_succ_eq_β, Tc_eq_α]
  exact interval_mul_piece _ (by omega) (by omega)

/-- The partial isometries `p t → p (t+1)`. -/
noncomputable def wv (j t : ℕ) : A :=
  Classical.epsilon fun w : A ↦ w * star w = pp hA j t ∧ star w * w = pp hA j (t + 1)

theorem wv_spec (j t : ℕ) (ht : t ≤ j) :
    wv hA j t * star (wv hA j t) = pp hA j t ∧ star (wv hA j t) * wv hA j t = pp hA j (t + 1) :=
  Classical.epsilon_spec (p := fun w : A ↦ w * star w = pp hA j t ∧
    star w * w = pp hA j (t + 1)) (pp_sequiv hA j t ht)

theorem pp_mul_wv (j t : ℕ) (ht : t ≤ j) : pp hA j t * wv hA j t = wv hA j t := by
  have h := hA.baer.mul_eq_of_star_mul (w := star (wv hA j t)) (pp_proj hA j t)
    (by rw [star_star]; exact (wv_spec hA j t ht).1)
  have := congrArg star h
  rwa [star_mul, star_star, proj_star (pp_proj hA j t)] at this

theorem wv_mul_pp (j t : ℕ) (ht : t ≤ j) : wv hA j t * pp hA j (t + 1) = wv hA j t :=
  hA.baer.mul_eq_of_star_mul (pp_proj hA j (t + 1)) (wv_spec hA j t ht).2

theorem pp_mul_wv' (j : ℕ) (s t : ℕ) (ht : t < j + 1) :
    pp hA j s * wv hA j t = if s = t then wv hA j t else 0 := by
  by_cases hst : s = t
  · subst hst; rw [ite_eq_left rfl, pp_mul_wv hA j s (by omega)]
  · rw [ite_eq_right hst, ← pp_mul_wv hA j t (by omega), ← mul_assoc, pp_orth hA j hst, zero_mul]

theorem star_chainProd_mul (j : ℕ) : ∀ n, n ≤ j →
    star (chainProd (wv hA j) 0 (n + 1)) * chainProd (wv hA j) 0 (n + 1) = pp hA j (n + 1)
  | 0, _ => by simp [chainProd, (wv_spec hA j 0 (Nat.zero_le _)).2]
  | n + 1, h => by
    have ih := star_chainProd_mul j n (by omega)
    change star (chainProd (wv hA j) 0 (n + 1) * wv hA j (0 + (n + 1))) *
      (chainProd (wv hA j) 0 (n + 1) * wv hA j (0 + (n + 1))) = _
    rw [zero_add, star_mul]
    calc star (wv hA j (n + 1)) * star (chainProd (wv hA j) 0 (n + 1)) *
          (chainProd (wv hA j) 0 (n + 1) * wv hA j (n + 1))
        = star (wv hA j (n + 1)) * (star (chainProd (wv hA j) 0 (n + 1)) *
          chainProd (wv hA j) 0 (n + 1)) * wv hA j (n + 1) := by simp only [mul_assoc]
      _ = pp hA j (n + 1 + 1) := by
        rw [ih, mul_assoc, pp_mul_wv hA j (n + 1) h, (wv_spec hA j (n + 1) h).2]

/-- The nilpotent of block `j`. -/
noncomputable def bB (j : ℕ) : A := ∑ t ∈ Finset.range (j + 1), wv hA j t

theorem eB_mul_bB (j : ℕ) : eB hA j * bB hA j = bB hA j :=
  chain_mul_sum_of_forall fun t ht ↦ by
    rw [← pp_mul_wv hA j t (by omega), ← mul_assoc, (eB_mul_pp hA j t (by omega)).1]

theorem bB_mul_eB (j : ℕ) : bB hA j * eB hA j = bB hA j :=
  chain_sum_mul_of_forall fun t ht ↦ by
    rw [← wv_mul_pp hA j t (by omega), mul_assoc, (eB_mul_pp hA j (t + 1) (by omega)).2]

theorem bB_isNilpotent (j : ℕ) : IsNilpotent (bB hA j) :=
  chain_isNilpotent (pp_mul_wv' hA j) fun t ht ↦ wv_mul_pp hA j t (by omega)

theorem bB_pow_ne_zero [Nontrivial A] (j : ℕ) : bB hA j ^ j ≠ 0 := by
  refine pow_ne_zero_of_le (chain_pow_ne_zero (pp_mul_wv' hA j)
    (fun t ht ↦ wv_mul_pp hA j t (by omega)) (by omega) fun h ↦ ?_) (Nat.le_succ j)
  have := star_chainProd_mul hA j j le_rfl
  rw [h, star_zero, zero_mul] at this
  exact pp_ne_zero hA j (j + 1) le_rfl this.symm

end Generic

/-- The rank completion `Ŝ` of `R_162`'s AW\*-factor is not strongly π-regular. -/
theorem not_P_45_hat (prm : R_162.Param) : ¬ P_45 prm.baerDimData.Hat := by
  set H := prm.baerDimData
  have hA := prm.dimensionAxioms
  refine not_P_45_of_blocks H.hatRankFunction H.isRankFunction_hatRankFunction
    H.isNComplete_hatRankFunction (e := fun j ↦ H.toHat (eB hA j))
    (b := fun j ↦ H.toHat (bB hA j)) (fun j ↦ ?_) (fun i j h ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    (fun j ↦ (bB_isNilpotent hA j).map H.toHat) (fun n ↦ ⟨n, fun h ↦ ?_⟩)
  · rw [← map_mul, proj_mul_self (eB_proj hA j)]
  · rw [← map_mul, eB_orth hA h, map_zero]
  · rw [← map_mul, eB_mul_bB]
  · rw [← map_mul, bB_mul_eB]
  · rw [← map_pow, ← map_zero H.toHat] at h
    exact bB_pow_ne_zero hA n (H.toHat_injective h)

end R_162

/-- `PROP_000045` (strongly π-regular) fails for `RING_000162`. -/
@[dart_ring_property]
theorem not_P_45_R_162 (prm : R_162.Param.{u}) : ¬ P_45 (R_162 prm) := fun h ↦
  R_162.not_P_45_hat prm (P_45.well_defined prm.hatEquiv.symm h)

end DartLean
