module

public import DartLean.Slop.Rings.R_161.Lattice
public import DartLean.Slop.Rings.R_161.RankCompletionLattice

@[expose] public section

/-! # DART `RING_000161`: the bridge theorem

`R_161.bridge`: the principal right ideals of `R_161 prm` are order-isomorphic to von Neumann's
continuous geometry `L^(∞)[prm.D]` (`R_161.BridgeStatement`, `Lattice.lean`).  So `R_161 prm`
is a coordinatizing ring of `L^(∞)[prm.D]`, i.e. *the* ring of DaRT's description ("the ring
resulting from von Neumann's coordinatization theorem"), coordinatizing rings being unique up to
isomorphism (J. von Neumann, *Continuous Geometry*, Princeton 1960, Part II; cited, not proved).

Since `R_161 prm = (RC prm.k prm.D)ᵐᵒᵖ`, the principal right ideal `x · R_161` is the principal
left ideal `RC · x.unop`, and the isomorphism sends it to `Θ x.unop`, the "row space" of `x.unop`
(`DartLean/Slop/Rings/R_161/R_161.lean`: `Θ_le_iff`, `Θ_surjective`).
-/

namespace DartLean

universe u

open RankCompletion R_161

namespace R_161

variable (prm : R_161.Param.{u})

/-- A chosen generator of a principal right ideal. -/
noncomputable def gen (I : PrincipalRightIdeals (R_161 prm)) : R_161 prm :=
  ((Submodule.isPrincipal_iff I.val).mp I.property).choose

theorem span_gen (I : PrincipalRightIdeals (R_161 prm)) :
    I.val = Submodule.span (R_161 prm)ᵐᵒᵖ {gen prm I} :=
  ((Submodule.isPrincipal_iff I.val).mp I.property).choose_spec

variable {prm}

/-- `y ∈ x · R_161` iff `y.unop ∈ RC · x.unop`. -/
theorem mem_span_iff (x y : R_161 prm) :
    y ∈ Submodule.span (R_161 prm)ᵐᵒᵖ {x} ↔
      ∃ r : RC prm.k prm.D, r * MulOpposite.unop x = MulOpposite.unop y := by
  rw [mem_span_singleton_op]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨MulOpposite.unop r, rfl⟩
  · rintro ⟨r, hr⟩; exact ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩

theorem Θ_le_iff_mem (x y : R_161 prm) :
    Θ prm.k prm.D (MulOpposite.unop y) ≤ Θ prm.k prm.D (MulOpposite.unop x) ↔
      y ∈ Submodule.span (R_161 prm)ᵐᵒᵖ {x} := by
  rw [Θ_le_iff, mem_span_iff]

variable (prm)

/-- The bridge map: `x · R_161 ↦ Θ x.unop`. -/
noncomputable def bridgeFun (I : PrincipalRightIdeals (R_161 prm)) : Geometry prm :=
  Θ prm.k prm.D (MulOpposite.unop (gen prm I))

theorem bridgeFun_le_iff (I J : PrincipalRightIdeals (R_161 prm)) :
    bridgeFun prm I ≤ bridgeFun prm J ↔ I ≤ J := by
  rw [bridgeFun, bridgeFun, Θ_le_iff_mem, ← Subtype.coe_le_coe, span_gen prm I, span_gen prm J,
    Submodule.span_singleton_le_iff_mem]

theorem bridgeFun_surjective : Function.Surjective (bridgeFun prm) := by
  intro p
  obtain ⟨x, rfl⟩ := Θ_surjective (k := prm.k) (D := prm.D) p
  let x' : R_161 prm := MulOpposite.op x
  let I : PrincipalRightIdeals (R_161 prm) :=
    ⟨Submodule.span (R_161 prm)ᵐᵒᵖ {x'}, ⟨⟨x', rfl⟩⟩⟩
  refine ⟨I, le_antisymm ?_ ?_⟩
  · -- `gen I ∈ I = x · R_161`
    have h : gen prm I ∈ I.val := by
      rw [span_gen prm I]; exact Submodule.mem_span_singleton_self _
    exact (Θ_le_iff_mem x' (gen prm I)).mpr h
  · -- `op x ∈ I = gen I · R_161`
    have h : x' ∈ I.val := Submodule.mem_span_singleton_self _
    rw [span_gen prm I] at h
    exact (Θ_le_iff_mem (gen prm I) x').mpr h

/-- **The bridge theorem for `RING_000161`**: the lattice of principal right ideals of
`R_161 prm` is order-isomorphic to von Neumann's continuous geometry `L^(∞)[prm.D]`. -/
theorem bridge : BridgeStatement prm :=
  ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (bridgeFun prm) (bridgeFun_le_iff prm))
    (bridgeFun_surjective prm)⟩

end R_161

end DartLean
