module

public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # An idempotent maximal ideal obstructs completeness

DART's recurring reason for `PROP_000143` ("complete local") failing on the nil-but-idempotent
local rings (`RING_000047`, `RING_000051`, …) is *"the radical is idempotent, therefore the
completion is isomorphic to `R/M`, not `R`"*.

The Lean form of that sentence is much weaker than a computation of the completion: `P_143` is
`IsAdicComplete (maximalIdeal R) R`, which implies `IsHausdorff`, i.e. `⋂ₙ 𝔪ⁿ = 0`.  If
`𝔪² = 𝔪` then `𝔪ⁿ = 𝔪` for every `n ≥ 1`, so `⋂ₙ 𝔪ⁿ = 𝔪`, and any nonzero element of `𝔪`
contradicts separatedness.  So a local ring with `𝔪 = 𝔪² ≠ ⊥` is never complete local. -/

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- If the maximal ideal is idempotent then all its positive powers are equal to it. -/
theorem maximalIdeal_pow_eq_self (hidem : maximalIdeal R ^ 2 = maximalIdeal R) :
    ∀ n : ℕ, maximalIdeal R ^ (n + 1) = maximalIdeal R := by
  intro n
  induction n with
  | zero => rw [pow_one]
  | succ n ih => rw [pow_succ, ih, ← sq, hidem]

/-- **A local ring with an idempotent, nonzero maximal ideal is not `𝔪`-adically separated.** -/
theorem not_isHausdorff_of_maximalIdeal_idempotent
    (hidem : maximalIdeal R ^ 2 = maximalIdeal R) (hne : maximalIdeal R ≠ ⊥) :
    ¬ IsHausdorff (maximalIdeal R) R := by
  intro hH
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine hx0 (hH.haus' x fun n => ?_)
  rw [SModEq.sub_mem, sub_zero]
  have hmem : x ∈ maximalIdeal R ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [maximalIdeal_pow_eq_self hidem n]; exact hxmem
  simpa [smul_eq_mul, ← Ideal.one_eq_top] using hmem

/-- **A local ring with an idempotent, nonzero maximal ideal is not complete local**
(`PROP_000143` fails). -/
theorem not_P_143_of_maximalIdeal_idempotent
    (hidem : maximalIdeal R ^ 2 = maximalIdeal R) (hne : maximalIdeal R ≠ ⊥) :
    ¬ P_143 R := by
  intro hP
  obtain ⟨_, _, hcomplete⟩ := hP
  have : IsAdicComplete (maximalIdeal R) R := hcomplete
  exact not_isHausdorff_of_maximalIdeal_idempotent hidem hne inferInstance

/-- The convenient form: the maximal ideal is idempotent as soon as every element of it is a
square-multiple, i.e. `𝔪 ≤ 𝔪²`. -/
theorem not_P_143_of_maximalIdeal_le_sq
    (hle : maximalIdeal R ≤ maximalIdeal R ^ 2) (hne : maximalIdeal R ≠ ⊥) :
    ¬ P_143 R :=
  not_P_143_of_maximalIdeal_idempotent
    (le_antisymm (by rw [sq]; exact Ideal.mul_le_right) hle) hne

end DartLean
