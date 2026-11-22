module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_182.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.RingProperties.P_151.Def

@[expose] public section

/-! # `R_182`: ring-property facts

Proofs of `P_m` facts about `R_182` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000182`, directly.

`R_182 = ⟶lim ℚ^{2^n}` is a colimit of commutative rings, so Mathlib's `CommRing` instance on
`DirectLimit` applies (`Def.lean`) and commutativity is immediate. -/
@[dart_ring_property]
theorem P_1_R_182 : P_1 R_182 := by
  dsimp [P_1]
  exact ⟨⟨mul_comm⟩⟩

end

section

/-- DART records `PROP_000014` (von Neumann regular) as **true** for `RING_000182`, directly.

Every element of the limit comes from some `ℚ^{2^n}`, a finite product of fields, where the
coordinatewise inverse is a weak inverse; see `R_182_isVonNeumannRegular`. -/
@[dart_ring_property]
theorem P_14_R_182 : P_14 R_182 := by
  dsimp [P_14]
  exact R_182_isVonNeumannRegular

end

section

/-- `PROP_000151` (periodic) fails for `RING_000182`: the element `2` (the diagonal image of
`2 ∈ ℚ`) satisfies `2ⁿ ≠ 2` for all `n > 1`. -/
@[dart_ring_property]
theorem not_P_151_R_182 : ¬ P_151 R_182 := by
  intro h
  obtain ⟨n, hn, hx⟩ := h (2 : R_182)
  have h2 : (2 : R_182) = R_182.ι 0 (2 : R_182.G 0) := (map_ofNat (R_182.ι 0) 2).symm
  have h3 : R_182.ι 0 ((2 : R_182.G 0) ^ n) = R_182.ι 0 (2 : R_182.G 0) := by
    rw [map_pow, ← h2]; exact hx
  have h4 := congrFun (R_182.ι_injective 0 h3) 0
  simp only [Pi.pow_apply, Pi.ofNat_apply] at h4
  have h5 : (2 : ℕ) ^ n = 2 ^ 1 := by exact_mod_cast (by simpa using h4 : (2 : ℚ) ^ n = 2)
  have := Nat.pow_right_injective le_rfl h5
  omega

end

end DartLean
