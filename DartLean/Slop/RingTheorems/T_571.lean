module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

namespace DartLean

/-- The left-handed half of `LOG_000571`: a simple ring is left nonsingular.

The left singular ideal `Z(_R R) = {x | l(x) is essential}` is a two-sided ideal
(`singularIdeal`, in `DartLean/Slop/Annihilators/Singular.lean`); if it were nonzero it would contain `1` by
simplicity, but `l(1) = 0` is not essential in a nonzero ring, and `IsSimpleRing R` forces
`Nontrivial R`. -/
theorem T_571_left {R : Type*} [Ring R] : P_3 R → P_73.left R := by
  dsimp [P_3, P_73]
  intro hsimple x hx
  by_contra hx0
  have h1 : (1 : R) ∈ singularIdeal R :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hx0 (mem_singularIdeal.mpr hx)
  refine mem_singularIdeal.mp h1 ⊤ (by simp) ?_
  simp [Submodule.eq_bot_iff]

variable {R : Type*} [Ring R]

/-- DART `LOG_000571`: "ring is simple ===> ring is nonsingular on the left and right".

The conclusion carries side code 1 ("left and right"), so it is a genuine conjunction of
`P_73.left R` and `P_73.right R` (`= P_73.left Rᵐᵒᵖ`). Only one direction has to be proved:
`T_571_left` is stated for an arbitrary ring, and `P_3` is symmetric, so the right-handed half is
`T_571_left` instantiated at `Rᵐᵒᵖ`.

Real content, and a classical fact (Lam, *Lectures on Modules and Rings* §7): the singular ideal
of a simple ring vanishes. See `T_571_left` for the argument; the two-sidedness of the singular
ideal — the only real work — is `singularIdeal`, which needs that essentiality is stable under
binary intersections and under preimages along linear maps (`essential_inf`, `essential_comap`).

Note that the zero ring, which breaks `T_156`, is not an issue here: `IsSimpleRing` already
implies `Nontrivial`. -/
@[dart_ring_theorem]
theorem T_571 : P_3 R → P_73.left R ∧ P_73.right R :=
  fun h => ⟨T_571_left h, T_571_left (P_3.symmetric h)⟩

end DartLean
