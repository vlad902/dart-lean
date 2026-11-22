module

public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Rings.R_161.VonNeumannGeometry

@[expose] public section

/-! # DART `RING_000161`: von Neumann's continuous geometry `L^(∞)[𝔇]`

DaRT describes `RING_000161` as the ring that von Neumann's coordinatization theorem attaches to
"an irreducible continuous geometry in case `∞` … as constructed in von Neumann's *Examples of
Continuous Geometries*".  That geometry is `L^(∞)[𝔇]` of J. von Neumann, *Examples of continuous
geometries*, Proc. Nat. Acad. Sci. USA **22** (1936) 101–108, formalized literally (for the
parameters `prm.D = 𝔇`, `prm.k`) in `DartLean/Slop/Rings/R_161/R_161.lean` as
`R_161.vNGeometry prm.k prm.D`:

* `L_{n_v}[𝔇]` (§2, p. 101) = `Submodule D (Idx k v → D)` (left subspaces of the row space);
* `a ↦ a*` (§4 eq. (1)–(2), p. 102) = `R_161.star`, with
  `rowSpace_step : range (step A).vecMulLinear = star (range A.vecMulLinear)`;
* `L^(ω)[𝔇]` (§5, pp. 102–103) = `R_161.Lω`, metric `δ = D(a⊔b) − D(a⊓b)` (§3);
* `L^(∞)[𝔇]` (§6, pp. 103–104) = its metric completion, a bounded modular lattice.

This file states the bridge (proved in `Bridge.lean`, `R_161.bridge`): the principal right
ideals of `R_161 prm`, ordered by inclusion, form a poset order-isomorphic to `L^(∞)[prm.D]`.

## Encoding of "principal right ideals"

A right ideal of a ring `R` is an `Rᵐᵒᵖ`-submodule of `R` (Mathlib's `Semiring.toOppositeModule`:
`op r • x = x * r`); it is principal iff it is `Submodule.span Rᵐᵒᵖ {x} = xR`
(`Submodule.IsPrincipal`; see `mem_span_singleton_op`).  So
`PrincipalRightIdeals R = {I : Submodule Rᵐᵒᵖ R // I.IsPrincipal}` with the inclusion order.

Since `R_161 prm = (RC prm.k prm.D)ᵐᵒᵖ`, its principal right ideals are the principal *left*
ideals `RC · e` of the completion `RC`; at finite level the principal left ideal `M_n(𝔇)·A`
corresponds to the row space of `A` (a left `𝔇`-subspace, von Neumann's `L_n[𝔇]`), which is what
makes the statement literal to von Neumann/Goodearl (see the module docstring of `Def.lean`).
-/

namespace DartLean

universe u

open R_161

/-- The principal right ideals `xR` of a ring `R`, as right ideals (`Rᵐᵒᵖ`-submodules of `R`),
ordered by inclusion. -/
abbrev PrincipalRightIdeals (R : Type*) [Ring R] : Type _ :=
  {I : Submodule Rᵐᵒᵖ R // I.IsPrincipal}

/-- Sanity check of the encoding: `Submodule.span Rᵐᵒᵖ {x}` is the right ideal `xR`. -/
theorem mem_span_singleton_op {R : Type*} [Ring R] (x y : R) :
    y ∈ Submodule.span Rᵐᵒᵖ {x} ↔ ∃ r : R, x * r = y := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a.unop, rfl⟩
  · rintro ⟨r, rfl⟩; exact ⟨MulOpposite.op r, rfl⟩

namespace R_161

/-- Von Neumann's continuous geometry `L^(∞)[prm.D]` for the sequence `prm.k`. -/
abbrev Geometry (prm : R_161.Param.{u}) : Type u := vNGeometry prm.k prm.D

/-- **The bridge statement** (proved in `Bridge.lean` as `R_161.bridge`): the lattice of
principal right ideals of `R_161 prm` is order-isomorphic to von Neumann's `L^(∞)[prm.D]`, i.e. `R_161 prm` coordinatizes
`L^(∞)[prm.D]` — the property by which DaRT identifies `RING_000161`. -/
def BridgeStatement (prm : R_161.Param.{u}) : Prop :=
  Nonempty (PrincipalRightIdeals (R_161 prm) ≃o Geometry prm)

end R_161

end DartLean
