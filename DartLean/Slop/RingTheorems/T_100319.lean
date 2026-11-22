module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.CommutativeAlgebra.VamosUniform

@[expose] public section

universe u

namespace DartLean

/-! # `T_100319` — reduced connected arithmetical rings of finite uniform dimension are domains

**Citation** (`T_100319/CITE.yaml`): P. Vámos, *The decomposition of finitely generated modules
and fractionally self-injective rings*, J. London Math. Soc. (2) 16 (1977) 209–220, **Lemma 7**,
p. 213: *"If `R` is a reduced indecomposable and arithmetical ring of finite dimension then
`dim R = 1`"* (dim = Goldie/uniform dimension), via **Lemma 0**, p. 211.

**Strengthening.**  The conclusion is strengthened from *uniform dimension `1` (both sides)* to
*domain ∧ uniform dimension `1` (both sides)* (the binding generalization of the plan); the domain
part goes beyond Vámos's statement (a reduced uniform commutative ring is a domain, but the proof
here — `VamosUniform.isDomain_of_arith` — reaches the domain directly).  The proof uses only the
*left* finite-uniform-dimension hypothesis (`T_100319_left`); for an arithmetical (hence
commutative) ring the two sides coincide anyway.  `Nontrivial R` is added (DaRT's standing
assumption): the zero ring satisfies all hypotheses and has `udim = 0`. -/

variable {R : Type u} [Ring R]

/-- **T_100319, one-sided hypothesis**: reduced, connected, arithmetical and of finite left uniform
dimension ⟹ domain with uniform dimension `1` on both sides. -/
theorem T_100319_left [Nontrivial R] :
    P_10 R ∧ P_38 R ∧ P_159 R ∧ P_85.left R → P_8 R ∧ udim R R = 1 ∧ udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 := by
  rintro ⟨hred, hconn, ⟨hcomm, hdist⟩, hfin⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsReduced R := hred
  have hdom : IsDomain R := VamosUniform.isDomain_of_arith (arithCriterion_of_distrib hdist)
    (fun e he => hconn e he fun x => mul_comm e x) hfin
  refine ⟨hdom, VamosUniform.udim_both_of_P_105 hcomm ⟨inferInstance, fun I J hI hJ => ?_⟩⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
  exact (Submodule.ne_bot_iff _).mpr ⟨x * y, ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩,
    mul_ne_zero hx0 hy0⟩

/-- **T_100319** (DaRT side codes `0, 0, 0, 1 ⟹ 0, 1`): *reduced ∧ directly irreducible ∧
arithmetical ∧ finite uniform dimension (both sides) ⟹ domain ∧ uniform dimension `1` (both
sides)*. -/
@[dart_ring_theorem]
theorem T_100319 [Nontrivial R] :
    P_10 R ∧ P_38 R ∧ P_159 R ∧ P_85.left R ∧ P_85.right R →
      P_8 R ∧ udim R R = 1 ∧ udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  fun ⟨h10, h38, h159, h85, _⟩ => T_100319_left ⟨h10, h38, h159, h85⟩

end DartLean
