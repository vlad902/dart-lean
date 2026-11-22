module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.Rings.R_58.Def
public import DartLean.Slop.Rings.R_15.Dimension
public import DartLean.Slop.Endomorphism.AlmostDisjointProjections

@[expose] public section

namespace DartLean

/-! # `R_58` is neither a left nor a right max ring (`PROP_000148`)

`R_58 = End_ℚ(ℚ^(ℕ)) / (finite rank)` is simple and `|R_58| ≤ |R_15| = 𝔠`.  An almost-disjoint
family `(B_x)_{x : ℕ → Bool}` of infinite subsets of `ℕ` (`B_x` = codes of the finite prefixes of
`x`; two distinct branches share only finitely many prefixes) gives coordinate projections
`p_{B_x}` with `p_{B_x} p_{B_y} = p_{B_x ∩ B_y}` of finite rank for `x ≠ y`.  Their images are `𝔠`
orthogonal nonzero idempotents of `R_58`, so `MaxRingIND.not_P_148_left_of_orthogonalIdempotents`
would force `2^𝔠 ≤ |R_58| ≤ 𝔠`.

This answers Faith's Question 4 (Hamsher's question) negatively for the full linear ring of a
countable-dimensional vector space over `ℚ`, modulo the socle. -/

namespace R_58.Max

open AlmostDisjointProj

/-- The `𝔠` idempotents of `R_58`. -/
noncomputable def e (x : ℕ → Bool) : R_58 := R_58.mk (proj (B x))

theorem orthogonalIdempotents_e : OrthogonalIdempotents e where
  idem x := by
    change R_58.mk _ * R_58.mk _ = R_58.mk _
    rw [← map_mul, show (proj (B x) : R_15) * proj (B x) = proj (B x) from by
      rw [proj_mul, Set.inter_self]]
  ortho x y hxy := by
    change R_58.mk _ * R_58.mk _ = 0
    rw [← map_mul, R_58.mk_eq_zero_iff, mem_R_58S]
    change (LinearMap.range (proj (B x) * proj (B y))).FG
    rw [proj_mul]
    exact fg_range_proj (B_inter_finite hxy)

theorem e_ne_zero (x : ℕ → Bool) : e x ≠ 0 := by
  intro h
  rw [e, R_58.mk_eq_zero_iff, mem_R_58S] at h
  exact not_fg_range_proj (B_infinite x) h

theorem card_lt : Cardinal.mk R_58 < 2 ^ Cardinal.mk (ℕ → Bool) := by
  have h1 : Cardinal.mk R_58 ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective R_58.mk_surjective).trans R_15_card_eq.le
  have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rw [h2]
  exact h1.trans_lt (Cardinal.cantor _)

end R_58.Max

/-- **`R_58` is not a left max ring.** -/
@[dart_ring_property]
theorem not_P_148_left_R_58 : ¬ P_148.left R_58 :=
  MaxRingIND.not_P_148_left_of_orthogonalIdempotents R_58.Max.orthogonalIdempotents_e
    R_58.Max.e_ne_zero R_58.Max.card_lt

/-- **`R_58` is not a right max ring.** -/
@[dart_ring_property]
theorem not_P_148_right_R_58 : ¬ P_148.right R_58 :=
  MaxRingIND.not_P_148_right_of_orthogonalIdempotents R_58.Max.orthogonalIdempotents_e
    R_58.Max.e_ne_zero R_58.Max.card_lt

end DartLean
