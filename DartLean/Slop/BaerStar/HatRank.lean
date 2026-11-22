module

public import DartLean.Slop.BaerStar.QuotientIso

@[expose] public section

/-! # `N̂` is a rank function on the rank completion `Ŝ`

Setting: `H : BaerDimData A` (a Baer \*-ring with the weak EP-axiom, `LP ~* RP` and a dimension
function `D`), `N x = D (LP x)`, `Ŝ = H.Hat` its `N`-completion, `N̂ = H.hatRank`.

`Ŝ` is regular (`isVonNeumannRegular_hat`, via `Ŝ ≅ Qʳ_max(A)`), and `N̂` has all the axioms of a
rank function except additivity on orthogonal idempotents.  That is proved here without
\*-regularity of `Ŝ`, by the following argument (our own; cf. Berberian 1982, Lemma 4):

* `hatRank_mul_toHat_lp` — `N̂ (y s) = N̂ (y · LP s)` for `y ∈ Ŝ`, `s ∈ A` (continuity, from
  `rank_mul_lp`); hence (`exists_toHat_lp_eq_mul`, using regularity of `Ŝ`) `LP s ∈ s Ŝ`.
* For orthogonal idempotents `e, f` of `Ŝ` and `ε > 0`: pick a projection `P` of `A` with
  `e P = s ∈ A`, `D (1 - P) < ε` (E′4, `exists_proj_mul_eq`); `l = LP s ∈ s Ŝ ⊆ e Ŝ`, so `e l = l`;
  put `f' = (1 - l) f`, so `f = (1 - e) f'`; pick `P'` with `f' P' = t ∈ A`, `D (1 - P') < ε`, and
  `m = LP t ≤ 1 - l`.  Then `l + m` is a projection of `A` with `(e + f)(l + m) = l + m`, so
  `N̂ e + N̂ f ≤ (D l + ε) + (D m + ε) = D (l + m) + 2ε ≤ N̂ (e + f) + 2ε`.

Packaging (`hatRankFunction`, `PseudoRankFunction.ofRegular`) and Goodearl 19.7
(`PseudoRankFunction.injective`/`injective_op`, `Ŝ` is complete) give **E′7**:
`injective_hat` / `injective_op_hat` (`Ŝ` is left and right self-injective) and
`isDedekindFinite_hat`.
-/

namespace DartLean

namespace BaerStar

open UniformSpace PseudoRankFunction

namespace BaerDimData

variable {A : Type*} [Ring A] [StarRing A] (H : BaerDimData A)

theorem hatRank_zero : H.hatRank 0 = 0 := (H.hatRank_eq_zero_iff 0).2 rfl

/-- `N̂ (y s) = N̂ (y · LP s)` for `y ∈ Ŝ`, `s ∈ A`. -/
theorem hatRank_mul_toHat_lp (y : H.Hat) (s : A) :
    H.hatRank (y * H.toHat s) = H.hatRank (y * H.toHat (H.lp s)) := by
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_eq (H.continuous_hatRank.comp (continuous_id.mul continuous_const))
      (H.continuous_hatRank.comp (continuous_id.mul continuous_const))
  | ih a =>
    rw [coe_eq_toHat, ← map_mul, ← map_mul, hatRank_toHat, hatRank_toHat, rank_mul_lp]

/-- `LP s ∈ s Ŝ` for `s ∈ A`. -/
theorem exists_toHat_lp_eq_mul (s : A) : ∃ z : H.Hat, H.toHat (H.lp s) = H.toHat s * z := by
  obtain ⟨g, hg⟩ := H.isVonNeumannRegular_hat (H.toHat s)
  have h0 : (1 - H.toHat s * g) * H.toHat s = 0 := by
    rw [sub_mul, one_mul, ← hg, sub_self]
  have h1 : (1 - H.toHat s * g) * H.toHat (H.lp s) = 0 := by
    rw [← H.hatRank_eq_zero_iff, ← hatRank_mul_toHat_lp, h0, hatRank_zero]
  refine ⟨g * H.toHat (H.lp s), ?_⟩
  rw [sub_mul, one_mul, sub_eq_zero] at h1
  exact h1.trans (mul_assoc _ _ _)

/-- If `y P = s` with `P` a projection of `A`, then `N̂ y ≤ N s + D (1 - P)`. -/
theorem hatRank_le_of_mul_proj {y : H.Hat} {P s : A} (hP : IsStarProjection P)
    (hs : y * H.toHat P = H.toHat s) : H.hatRank y ≤ H.rank s + H.dim.D (1 - P) := by
  have hy : y = H.toHat s + y * H.toHat (1 - P) := by
    rw [← hs, map_sub, _root_.map_one, mul_sub, mul_one, add_sub_cancel]
  calc H.hatRank y ≤ H.hatRank (H.toHat s) + H.hatRank (y * H.toHat (1 - P)) := by
        conv_lhs => rw [hy]
        exact H.hatRank_add_le _ _
    _ ≤ H.rank s + H.hatRank (H.toHat (1 - P)) := by
        rw [hatRank_toHat]; exact add_le_add le_rfl (H.hatRank_mul_le_right _ _)
    _ = H.rank s + H.dim.D (1 - P) := by rw [hatRank_toHat, H.rank_proj hP.one_sub]

/-- The key inequality: `N̂ e + N̂ f ≤ N̂ (e + f) + 2ε` for orthogonal idempotents. -/
theorem hatRank_add_le_add_of_orthogonal {e f : H.Hat} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) {ε : ℝ} (hε : 0 < ε) :
    H.hatRank e + H.hatRank f ≤ H.hatRank (e + f) + 2 * ε := by
  obtain ⟨P, hP, hPD, s, hs⟩ := H.exists_proj_mul_eq e hε
  set l := H.lp s with hl_def
  have hlp : IsStarProjection l := H.isStarProjection_lp s
  obtain ⟨z₁, hz₁⟩ := H.exists_toHat_lp_eq_mul s
  have hel : e * H.toHat l = H.toHat l := by
    rw [hz₁, ← hs, ← mul_assoc, ← mul_assoc, he.eq]
  have hfl : f * H.toHat l = 0 := by rw [← hel, ← mul_assoc, hfe, zero_mul]
  set f' := H.toHat (1 - l) * f with hf'_def
  have hff' : f = (1 - e) * f' := by
    have : (1 - e) * H.toHat (1 - l) = 1 - e := by
      rw [map_sub, _root_.map_one, mul_sub, mul_one, sub_mul, one_mul, hel]; abel
    rw [hf'_def, ← mul_assoc, this, sub_mul, one_mul, hef, sub_zero]
  obtain ⟨P', hP', hP'D, t, ht⟩ := H.exists_proj_mul_eq f' hε
  set m := H.lp t with hm_def
  have hmp : IsStarProjection m := H.isStarProjection_lp t
  have hlt : (1 - l) * t = t := by
    apply H.toHat_injective
    rw [map_mul, ← ht, hf'_def, ← mul_assoc, ← mul_assoc, ← map_mul,
      proj_mul_self hlp.one_sub]
  have hm1l : m ≤ₚ (1 - l) := (H.isLP_lp t).le_of_mul_eq hlp.one_sub hlt
  have hlm : l * m = 0 := PLE.mul_eq_zero' hm1l (hlp.mul_one_sub_self)
  have hlmp : IsStarProjection (l + m) := hlp.add hmp hlm
  -- `(e + f) (l + m) = l + m`
  obtain ⟨z₂, hz₂⟩ := H.exists_toHat_lp_eq_mul t
  have hM : H.toHat m = H.toHat (1 - l) * f * (H.toHat P' * z₂) := by
    rw [hm_def, hz₂, ← ht, hf'_def]; simp only [mul_assoc]
  have h1 : (e + f) * H.toHat l = H.toHat l := by rw [add_mul, hel, hfl, add_zero]
  have h3 : (e + f) * H.toHat (1 - l) * f = H.toHat (1 - l) * f := by
    rw [map_sub, _root_.map_one, mul_sub, mul_one, h1, sub_mul, add_mul, hef, hf.eq, zero_add,
      sub_mul (1 : H.Hat), one_mul]
  have hfix : (e + f) * H.toHat (l + m) = H.toHat (l + m) := by
    rw [map_add, mul_add, h1, hM, ← mul_assoc, ← mul_assoc (e + f), h3]
  have hrank_lm : H.rank (l + m) = H.rank s + H.rank t := by
    rw [H.rank_proj hlmp, H.dim.add l m hlp hmp hlm, rank_apply, rank_apply]
  have hle_e := H.hatRank_le_of_mul_proj hP hs
  have hle_f' := H.hatRank_le_of_mul_proj hP' ht
  have hle_f : H.hatRank f ≤ H.hatRank f' := by
    conv_lhs => rw [hff']
    exact H.hatRank_mul_le_right _ _
  have hfin := H.hatRank_mul_le_left (e + f) (H.toHat (l + m))
  rw [hfix, hatRank_toHat, hrank_lm] at hfin
  linarith

/-- **E′6**: `N̂` is additive on orthogonal idempotents of `Ŝ`. -/
theorem hatRank_add_of_orthogonal {e f : H.Hat} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) :
    H.hatRank (e + f) = H.hatRank e + H.hatRank f := by
  refine le_antisymm (H.hatRank_add_le e f) (le_of_forall_pos_le_add fun ε hε => ?_)
  have := H.hatRank_add_le_add_of_orthogonal he hf hef hfe (half_pos hε)
  linarith

/-- **E′6**: `N̂` as a pseudo-rank function on the regular ring `Ŝ`. -/
noncomputable def hatRankFunction : PseudoRankFunction H.Hat :=
  PseudoRankFunction.ofRegular H.isVonNeumannRegular_hat H.hatRank H.hatRank_nonneg H.hatRank_one
    H.hatRank_mul_le_left H.hatRank_mul_le_right H.hatRank_add_of_orthogonal

@[simp] theorem hatRankFunction_apply (x : H.Hat) : H.hatRankFunction x = H.hatRank x := rfl

/-- **E′6**: `N̂` is a rank function on `Ŝ`. -/
theorem isRankFunction_hatRankFunction : H.hatRankFunction.IsRankFunction :=
  fun x hx => (H.hatRank_eq_zero_iff x).1 hx

/-- `Ŝ` is complete in the `N̂`-metric. -/
theorem isNComplete_hatRankFunction : H.hatRankFunction.IsNComplete :=
  H.hatRankFunction.isNComplete_of_completeSpace H.dist_eq_hatRank

/-- **E′7** (Goodearl 19.7): `Ŝ` is left self-injective. -/
theorem injective_hat : Module.Injective H.Hat H.Hat :=
  H.hatRankFunction.injective H.isRankFunction_hatRankFunction H.isVonNeumannRegular_hat
    H.isNComplete_hatRankFunction

/-- **E′7** (Goodearl 19.7): `Ŝ` is right self-injective. -/
theorem injective_op_hat : Module.Injective H.Hatᵐᵒᵖ H.Hatᵐᵒᵖ :=
  H.hatRankFunction.injective_op H.isRankFunction_hatRankFunction H.isVonNeumannRegular_hat
    H.isNComplete_hatRankFunction

/-- `Ŝ` is directly finite (it has a rank function). -/
theorem isDedekindFinite_hat : IsDedekindFiniteMonoid H.Hat :=
  isDedekindFinite H.isRankFunction_hatRankFunction

end BaerDimData

end BaerStar

end DartLean
