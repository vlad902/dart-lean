module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

open Quaternion

namespace DartLean

/-! # `RING_000075` (the Lipschitz quaternions) is not primitive

DART records `has_on_left = has_on_right = false` for `PROP_000074` with the reason *"every
nonzero ideal contains an integer (multiply with the conjugate) and that generates a nontrivial
ideal.  No simple module can be faithful."*

Let `M` be a simple faithful left `ℍ[ℤ]`-module and `m ≠ 0`.

* `2` is not left invertible (`normSq 2 = 4` does not divide `1`), so some `s ≠ 0` kills `m`:
  either `s = 2` (if `2 • m = 0`), or `s = r·2 - 1` with `r • (2 • m) = m`, available by
  simplicity.
* `t := s̄ s = normSq s` is a nonzero **integer**, hence central, and it kills `m`, hence all of
  `M = R • m`.  Faithfulness forces `t = 0`, contradicting `normSq s ≠ 0` for `s ≠ 0`.

This is the same argument as `RING_000074` (the Hurwitz quaternions), but over the Lipschitz
order it is shorter: `ℍ[ℤ]` is literally `Quaternion ℤ`, so `star s * s` is the integer
`normSq s` on the nose and no subring-membership bookkeeping is needed.
-/

namespace R_75

theorem normSq_two : normSq (2 : Quaternion ℤ) = 4 := by
  rw [show (2 : Quaternion ℤ) = ((2 : ℤ) : Quaternion ℤ) by norm_cast,
    Quaternion.normSq_intCast]
  norm_num

theorem two_ne_zero' : (2 : Quaternion ℤ) ≠ 0 := by
  intro h
  have h4 := normSq_two
  rw [h, map_zero] at h4
  norm_num at h4

end R_75

end DartLean
