module

public import DartLean.Slop.RingTheorems.T_102270.Patch
public import DartLean.Slop.Localization.OreStructureTheorems

@[expose] public section

/-! # Left FPF with finite right uniform dimension implies right Ore

DaRT orientation: `P_79.left ∧ P_85.right → P_94.right`. We prove the mirror
`P_79.right ∧ P_85.left → P_94.left` and pass to `Rᵐᵒᵖ`, as for `T_102219_right`.

Proof sketch (mirror). For regular `s` and any `b` we need a regular `c` with `c b ∈ R s`.

1. *Two detectors.* The right hull `H` of the right FPF ring (`exists_rightHull_ker`)
   detects zero right annihilators; its kernel is the right
   singular ideal `Z`. Finite left uniform dimension makes the left hull quotient semisimple,
   and finitely many finite-dimensional irreducible *tests* `π : R → End_D(V)` detect zero
   left annihilators (`exists_tests`).
2. *The graph* (`FPF/FPFOreGraph.lean`): a right-monic `s` whose image has zero left annihilator
   in `π(R)` acts invertibly; if `0 ≠ π(Z) ≠ π(R)`, every right-monic element passes `π`.
3. *Liftable tests are orders* (`T_102270/TestOrders.lean`): if `π(Z) = 0` or `π(Z) = π(R)`,
   applying 2 to the right FPF ring `Mₙ(R)` (Morita) gives the matrix graph, which bounds the
   left uniform dimension of `π(R)`; with automatic ACC on left annihilators `π(R)` is prime
   left Goldie, a left order in a simple Artinian ring with the same unit test.
4. *Patch* (`T_102270/Patch.lean`): units at finitely many orders, patched across the hull by central
   selectors, corrected inside `Z`; the remaining tests pass by 2.

No published source is known; the proof is this project's own. Faticoni, *Localization in
finite-dimensional FPF rings*, Pacific J. Math. 134 (1988), Cor. 4.2–4.4 and Thm 4.6, need both
dimensions or extra hypotheses, and Faith–Page's Open Questions (1984, PUB_000027) do not state
this crossed form. Uses Morita invariance of FPF (Faith–Page 1984,
Thm 1.10, `MP_2_P_79`).
-/

namespace DartLean

open CrossedFPFOre

universe u

variable {R : Type u} [Ring R]

/-- **Mirror form.** A right FPF ring of finite left uniform dimension is left Ore. -/
theorem T_102270_mirror : P_79.right R ∧ P_85.left R → P_94.left R := by
  rintro ⟨h79, h85⟩
  apply PIROre.P_94_left_of_forall_exists
  intro b s hs
  obtain ⟨c, hc, w, hw⟩ := exists_regular_mem_colon h79 h85 b s hs
  exact ⟨c, hc, w, hw⟩

/-- **DaRT orientation.** A left FPF ring of finite right uniform dimension is right Ore. -/
@[dart_ring_theorem]
theorem T_102270 : P_79.left R ∧ P_85.right R → P_94.right R :=
  fun ⟨hl, h85⟩ => T_102270_mirror (R := Rᵐᵒᵖ) ⟨P_79.well_defined (RingEquiv.opOp R) hl, h85⟩

end DartLean
