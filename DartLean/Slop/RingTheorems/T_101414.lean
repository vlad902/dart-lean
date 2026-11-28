module

public import DartLean.Slop.RingTheorems.T_101414.SemisimpleTop
public import DartLean.Slop.RingTheorems.T_101414.FiniteOperatorSeparation

@[expose] public section

namespace DartLean

open MulOpposite

universe u

/-! # Semilocal FPF rings have finite uniform dimension

Finite operator separation gives disjoint ideal expansions.
The matrix units of the semisimple quotient ensure that the right annihilators
of two expansions lie in the same proper block kernel. FPF would make the trace
of the sum of the two cyclic quotients equal to the whole ring, a contradiction.

No published source for this implication with semilocality alone is known; the proof is
this project's own.
-/

private theorem semilocalFPF_finite {R : Type u} [Ring R]
    (hFPF : P_79.left R) (hSL : P_24 R) : P_85.left R := by
  classical
  by_contra hdim
  obtain ⟨n, T, htest⟩ := SemilocalFPF.exists_expansion_test hFPF hSL
  obtain ⟨I, hI, hind⟩ := SemilocalFPF.exists_indep_expansion
    (show ¬ HasFiniteUniformDimension R R from hdim) (T.image (LinearMap.mulRight R)) n
  refine htest I _ hI (fun i t ht x hx => ?_) hind.pairwiseDisjoint
  have ht' : LinearMap.mulRight R t ∈ insert LinearMap.id (T.image (LinearMap.mulRight R)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (LinearMap.mulRight R) ht)
  exact le_iSup₂ (f := fun f _ => (I i).map f) (LinearMap.mulRight R t) ht' ⟨x, hx, rfl⟩

/-- A semilocal left FPF ring has finite left uniform dimension. -/
theorem T_101414_left {R : Type u} [Ring R] : P_79.left R ∧ P_24 R → P_85.left R :=
  fun ⟨hFPF, hSL⟩ => semilocalFPF_finite hFPF hSL

/-- A semilocal right FPF ring has finite right uniform dimension. -/
@[dart_ring_theorem]
theorem T_101414 {R : Type u} [Ring R] : P_79.right R ∧ P_24 R → P_85.right R :=
  fun ⟨hFPF, hSL⟩ => T_101414_left (R := Rᵐᵒᵖ) ⟨hFPF, P_24.symmetric hSL⟩

end DartLean
