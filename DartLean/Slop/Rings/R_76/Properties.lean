module

public import DartLean.Slop.Rings.R_76.Def
public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Regular.StableRangeRefutations
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! # `R_76`: ring-property facts

Proofs of `P_m` facts about `R_76` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_76 : P_1 R_76 := by
  dsimp [P_1, R_76]
  exact ⟨⟨mul_comm⟩⟩

end

section

/-- `PROP_000027` (stable range 1) fails for `RING_000076` (`ℤ[i]`): `a = 2`, `b = -7`, `x = 4`;
`2 - 7y` would have norm `(2 - 7 y.re)^2 + 49 y.im^2 = 1`, impossible. -/
@[dart_ring_property]
theorem not_P_27_R_76 : ¬ P_27 R_76 := by
  have key : ∀ y : GaussianInt, ¬ IsUnit ((2 : GaussianInt) + y * (-7)) := by
    intro y hy
    have h := Zsqrtd.norm_eq_one_iff.mpr hy
    have hn : Zsqrtd.norm ((2 : GaussianInt) + y * (-7)) = (2 - 7 * y.re) ^ 2 + (7 * y.im) ^ 2 := by
      rw [Zsqrtd.norm_def]
      simp
      ring
    rw [hn] at h
    have h1 : (7 * y.im) ^ 2 = 0 ∨ (7 * y.im) ^ 2 ≥ 49 := by
      rcases eq_or_ne y.im 0 with h0 | h0
      · left; simp [h0]
      · right; nlinarith [sq_pos_of_ne_zero h0, Int.one_le_abs h0, sq_abs y.im, abs_nonneg y.im]
    have h2 : (2 - 7 * y.re) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : (7 * y.im) ^ 2 = 0 := by omega
    have h4 : y.im = 0 := by simpa using h3
    rw [h3] at h
    have h5 : (2 - 7 * y.re) = 1 ∨ (2 - 7 * y.re) = -1 := by
      have : (2 - 7 * y.re) ^ 2 = 1 ^ 2 := by omega
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    omega
  have hx : (4 : GaussianInt) * 2 + (-7) = 1 := by decide
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_76) 2 (-7) 4 hx key

end

section

@[dart_ring_property]
theorem P_113_R_76 : P_113 R_76 := by
  dsimp only [R_76]
  exact P_113.of_euclideanDomain GaussianInt (fun x => (Zsqrtd.norm x).natAbs) fun _ _ h => h

end

section

/-- The Gaussian integers are excellent: DART's reason is "finite extension of an excellent ring
(the integers)". -/
@[dart_ring_property]
theorem P_136_R_76 : P_136 R_76 :=
  P_136_of_finiteType_int GaussianInt inferInstance

end

end DartLean
