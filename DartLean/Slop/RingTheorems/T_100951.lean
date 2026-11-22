module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingTheorems.T_100118

@[expose] public section

universe u

namespace DartLean

/-! # `T_100951` — an almost maximal ring that is not uniform is maximal

**Proof.**  An almost maximal ring is commutative.  A commutative domain is uniform: for nonzero
ideals `I, J` and nonzero `x ∈ I`, `y ∈ J`, the product `x y` is a nonzero element of `I ⊓ J`.
So a non-uniform almost maximal ring is not a domain, and `T_100118` (almost maximal ∧ not a
domain ⟹ maximal; Zelinsky's extension lemma) applies.  (Directly: nonzero `A, B` with
`A ⊓ B = 0` embed `R` into `R ⧸ A × R ⧸ B`, both linearly compact.)

**Citation.**  None: a two-line consequence of `T_100118`.  The direct argument uses only that
products and submodules of linearly compact modules are linearly compact: D. Zelinsky, *Linearly
compact modules and rings*, Amer. J. Math. 75 (1953) 79–90, Propositions 1 and 3, p. 81 (DaRT
`PUB_000299`). -/

variable {R : Type u} [Ring R]

/-- A commutative domain is uniform (as a module over itself). -/
theorem P_105_left_of_isDomain_of_comm [IsDomain R] (hcomm : IsMulCommutative R) :
    P_105.left R := by
  refine ⟨inferInstance, fun I J hI hJ hIJ => ?_⟩
  obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hyJ, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hxy : x * y ∈ I ⊓ J := by
    refine ⟨?_, J.smul_mem x hyJ⟩
    rw [hcomm.is_comm.comm x y]
    exact I.smul_mem y hxI
  rw [hIJ] at hxy
  exact mul_ne_zero hx hy ((Submodule.mem_bot R).mp hxy)

/-- **T_100951**: *almost maximal ring ∧ not uniform ⟹ maximal ring*. -/
@[dart_ring_theorem]
theorem T_100951 : P_174 R ∧ ¬ P_105.left R → P_171 R := by
  rintro ⟨h174, hu⟩
  refine T_100118 ⟨h174, fun hdom => hu ?_⟩
  have : IsDomain R := hdom
  exact P_105_left_of_isDomain_of_comm h174.1

/-- **T_100951, right-handed** (the DaRT mirror; for a commutative ring the two sides agree). -/
theorem T_100951_right : P_174 R ∧ ¬ P_105.right R → P_171 R := by
  rintro ⟨h174, hu⟩
  refine T_100118 ⟨h174, fun hdom => hu ?_⟩
  have : IsDomain R := hdom
  have hc : IsMulCommutative Rᵐᵒᵖ :=
    ⟨⟨fun a b => MulOpposite.unop_injective (h174.1.is_comm.comm b.unop a.unop)⟩⟩
  exact P_105_left_of_isDomain_of_comm (R := Rᵐᵒᵖ) hc

end DartLean
