module

public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_102.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100145` — a cogenerator ring is dual

**Citation** (`T_100145/CITE.yaml`): C. Faith, *Algebra: Rings, Modules and Categories I*,
Grundlehren 190, Springer (1973), Exercise 7.22.4, p. 348: in a right cogenerator ring every right
ideal is a right annulet, `r(l(B)) = B`.

**Statement vs entry.**  Same as the entry (*cogenerator (right) ⟹ dual (right)*), proved on both
sides.  Proof (left-handed): for a left ideal `B` and `x ∉ B`, the class of `x` in `R/B` is
nonzero, so some `f : R/B → R` has `f x̄ ≠ 0`.  With `c = f 1̄`, `f r̄ = r c`, so `c ∈ r(B)` and
`x c ≠ 0`, i.e. `x ∉ l(r(B))`. -/

variable {R : Type u} [Ring R]

/-- **T_100145** (DaRT side codes `3 ⟹ 3`, mirror also proved): *cogenerator ring ⟹ dual ring*. -/
@[dart_ring_theorem]
theorem T_100145 : P_102.{u}.left R → P_91.left R := by
  intro h B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  by_contra hxB
  have hm : (Submodule.Quotient.mk x : R ⧸ B) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ := h (R ⧸ B) _ hm
  have key : ∀ r : R, f (Submodule.Quotient.mk r) = r * f (Submodule.Quotient.mk 1) := by
    intro r
    rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  apply hf
  rw [key]
  refine hx _ fun b hb => ?_
  rw [← key, (Submodule.Quotient.mk_eq_zero B).mpr hb, map_zero]

end DartLean
