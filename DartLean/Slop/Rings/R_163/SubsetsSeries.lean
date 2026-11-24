module

public import DartLean.Ring
public import DartLean.Slop.Rings.R_163.UGPNilpotent

@[expose] public section

/-! # Units and nilpotents of `RING_000163`

Camillo–Nielsen's McCoy ring `R = 𝔽₂⟨Σ_∞⟩/(C_∞)` (V. Camillo, P. P. Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra **212** (2008) 599–615, §3) is connected graded, and
`r = 1 + x` with `ε(x) = 0` has the formal inverse `1 + ∑_{m≥0} x^(m+1)` (characteristic two).
It is a unit exactly when this inverse is a polynomial. The finite automaton of
`UGPSeries.lean` bounds the length of the normal words of the inverse by the explicit state
count `d = seriesStateCount x`. Hence `r` is a unit iff `ε(r) = 1` and the truncation `q` of
`∑_{m<d} x^(m+1)` to normal words of length `< d` is a two-sided inverse of `1 + x`.

For nilpotents (`UGPNilpotent.lean`), the same automaton over `𝔽₂(t)` for the weighted series
`∑ₘ tᵐ x^(m+1)` gives a finite window test: `r` is nilpotent iff `ε(r) = 0` and the powers
`r^(m+1)`, `m < 2d`, have no normal words with length in `[d, 2d)`, where
`d = seriesStateCount r`. The test never asks for a power to vanish: the window lengths
stay below the minimal length of the high powers it inspects.

(This file is separate from `Subsets.lean` because the UGP modules import that file.)
-/

namespace DartLean

open R163ACCP R163UGP

theorem R_163_isUnit_iff (r : R_163) : IsUnit r ↔ eps163 r = 1 ∧
    let x := r - 1
    let d := seriesStateCount x
    let q := truncWords d (∑ m ∈ Finset.range d, x ^ (m + 1))
    (1 + x) * (1 + q) = 1 ∧ (1 + q) * (1 + x) = 1 := by
  have hr : 1 + (r - 1) = r := add_sub_cancel _ _
  constructor
  · rintro ⟨u, rfl⟩
    set s : R_163 := ↑u⁻¹
    have hs : s * u = 1 := u.inv_mul
    have hs' : (u : R_163) * s = 1 := u.mul_inv
    have hε := congrArg eps163 hs'
    rw [map_mul, map_one] at hε
    have hεr : eps163 (u : R_163) = 1 := by
      revert hε; generalize eps163 (u : R_163) = a; generalize eps163 s = b; revert a b; decide
    have hεs : eps163 s = 1 := by
      revert hε; generalize eps163 (u : R_163) = a; generalize eps163 s = b; revert a b; decide
    have hx : eps163 ((u : R_163) - 1) = 0 := by rw [map_sub, map_one, hεr, sub_self]
    refine ⟨hεr, ?_⟩
    dsimp only
    set x := (u : R_163) - 1
    set d := seriesStateCount x
    set q := truncWords d (∑ m ∈ Finset.range d, x ^ (m + 1))
    have hd : 1 ≤ d := Nat.le_add_left _ _
    have hsq : s = 1 + q := by
      rw [← sec163_Phi163 s, ← sec163_Phi163 (1 + q)]
      congr 1
      ext w
      rw [Phi_add, Phi_one, Finsupp.add_apply, Phi_truncWords]
      by_cases hw : w.length < d
      · simp only [Finsupp.filter_apply, hw, ite_true]
        rcases w with _ | ⟨a, w⟩
        · rw [← eps_Phi, ← eps_Phi, hεs, map_sum]
          simp [hx]
        · rw [Phi_inverse_eq hs hx (N := d + 1) (by omega), Finset.sum_range_succ', Phi_add,
            Finsupp.add_apply, pow_zero, Phi_one]
          simp only [Finsupp.single_apply, Ne.symm (List.cons_ne_nil a w),
            ite_false, add_zero, zero_add]
          rfl
      · simp only [Finsupp.filter_apply, hw, ite_false]
        rw [Phi_inverse_long_eq_zero hs hx (not_lt.mp hw)]
        have hne : w ≠ [] := by
          rintro rfl
          simp at hw
          omega
        simp [Ne.symm hne]
    rw [hr, ← hsq]
    exact ⟨hs', hs⟩
  · rintro ⟨-, h1, h2⟩
    rw [← hr]
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩

/-- **`SUB_000002` for `RING_000163`**: `r` is a unit iff `ε(r) = 1` and, with `x = r - 1` and
`d = seriesStateCount x`, the truncation `q` of `∑_{m<d} x^(m+1)` to normal words of length
`< d` satisfies `(1 + x)(1 + q) = (1 + q)(1 + x) = 1`. -/
@[dart_ring_fact]
theorem R_163_units_eq :
    units R_163 = {r : R_163 | eps163 r = 1 ∧
      let x := r - 1
      let d := seriesStateCount x
      let q := truncWords d (∑ m ∈ Finset.range d, x ^ (m + 1))
      (1 + x) * (1 + q) = 1 ∧ (1 + q) * (1 + x) = 1} :=
  Set.ext fun r => R_163_isUnit_iff r

theorem R_163_isNilpotent_iff (r : R_163) : IsNilpotent r ↔ eps163 r = 0 ∧
    let d := seriesStateCount r
    ∀ m < 2 * d, truncWords (2 * d) (r ^ (m + 1)) = truncWords d (r ^ (m + 1)) := by
  rw [isNilpotent_iff_window]
  refine and_congr_right fun _ => forall₂_congr fun m _ => ?_
  rw [truncWords_eq_iff _ _ (by omega)]

/-- **`SUB_000003` for `RING_000163`**: with `d = seriesStateCount r`, `r` is nilpotent iff
`ε(r) = 0` and, for every `m < 2d`, the normal form of `r^(m+1)` has no words with length in
`[d, 2d)` (its truncations to lengths `< 2d` and `< d` agree). -/
@[dart_ring_fact]
theorem R_163_nilpotents_eq :
    nilpotents R_163 = {r : R_163 | eps163 r = 0 ∧
      let d := seriesStateCount r
      ∀ m < 2 * d, truncWords (2 * d) (r ^ (m + 1)) = truncWords d (r ^ (m + 1))} :=
  Set.ext fun r => R_163_isNilpotent_iff r

end DartLean

end
