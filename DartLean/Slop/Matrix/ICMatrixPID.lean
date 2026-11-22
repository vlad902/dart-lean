module

public import DartLean.Slop.Divisibility.FreeSubmodulePID
public import DartLean.Slop.RingProperties.P_158.Meta

@[expose] public section

universe u

namespace DartLean

open P158 Module

/-!
# Matrix rings over a noncommutative principal ideal domain are IC

`Mₙ(R)` has internal cancellation (`PROP_000158`) whenever `R` is a left principal ideal domain.
This is Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005), the argument
inside Proposition 5.10: "since `D[x]` is a PRID, all modules in `P(D[x])` are free; by 5.7 this
implies `D[x]` is stably IC, so `R = Mₙ(D[x])` is IC".

The Lean route is the rank count directly, avoiding "stably IC" altogether:

* `ICMod.of_forall_submodule_free_finite` — a module all of whose submodules are free of finite
  rank has internal cancellation, because `M = A ⊕ B = A' ⊕ B'` forces
  `finrank A + finrank B = finrank A' + finrank B'`, and free modules of equal finrank are
  isomorphic.  (Needs `StrongRankCondition R`, which a left PID has for free: left PID ⟹ left
  Noetherian ⟹ Orzech ⟹ strong rank condition.)
* `free_finite_submodule_pi` (`DartLean/Slop/Divisibility/FreeSubmodulePID.lean`) supplies the hypothesis for `Rⁿ`.
* `ic_matrix_iff_icMod : IC (Mₙ(R)) ↔ ICMod R (Rⁿ)` — the Morita passage, an **equivalence**, via
  Mathlib's `matrixRingEquivEndVecMulOpposite : Mₙ(R) ≃+* (End R (Fin n → R))ᵐᵒᵖ`, the fact that
  `RegUReg` is a self-opposite condition, and Khurana–Lam's `ic_iff_regUReg`.  Being an iff it is
  also the reduction the *negative* IC cells need (`R_201 = M₂(ℍ[X, Y])`, `R_203 = M₃(ℝ[S²])`):
  each of those is now exactly "`Sⁿ` is not internally cancellable", i.e. a stably-free-but-not-free
  module over `S`.

IC is **not** Morita invariant, so this really does have to be run at `Mₙ(R)` rather than deduced
from `IC R`.
-/

/-- **A module whose submodules are all free of finite rank has internal cancellation.**
`M = A ⊕ B = A' ⊕ B'` gives `finrank A + finrank B = finrank A' + finrank B'`; an isomorphism
`A ≃ A'` gives `finrank A = finrank A'`; so `B` and `B'` are free of the same finite rank. -/
theorem ICMod.of_forall_submodule_free_finite {R : Type*} [Ring R] [StrongRankCondition R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (h : ∀ N : Submodule R M, Module.Free R N ∧ Module.Finite R N) : ICMod R M := by
  intro A B A' B' hAB hA'B' hiso
  obtain ⟨e⟩ := hiso
  obtain ⟨hA1, hA2⟩ := h A
  obtain ⟨hB1, hB2⟩ := h B
  obtain ⟨hA'1, hA'2⟩ := h A'
  obtain ⟨hB'1, hB'2⟩ := h B'
  have key : finrank R A + finrank R B = finrank R A' + finrank R B' := by
    rw [← Module.finrank_prod, ← Module.finrank_prod]
    exact LinearEquiv.finrank_eq
      ((Submodule.prodEquivOfIsCompl A B hAB).trans
        (Submodule.prodEquivOfIsCompl A' B' hA'B').symm)
  have hAA : finrank R A = finrank R A' := LinearEquiv.finrank_eq e
  have hBB : finrank R B = finrank R B' := by omega
  exact ⟨(Module.finBasis R B).equiv (Module.finBasis R B') (finCongr hBB)⟩

/-- **The matrix meta-property for `PROP_000158`, in module form:** `Mₙ(R)` is an IC ring exactly
when the free module `Rⁿ` has internal cancellation.

This is Khurana–Lam's `IC(Mₙ(R)) ⟺ Rⁿ` internally cancellable, and it is an *equivalence*, so it
serves the negative cells (`R_201`, `R_203`) as well as the positive ones: the chain is
`IC (Mₙ(R)) ↔ RegUReg (Mₙ(R))` (`ic_iff_regUReg`) `↔ RegUReg (End R (Rⁿ))ᵐᵒᵖ`
(Mathlib's `matrixRingEquivEndVecMulOpposite`) `↔ RegUReg (End R (Rⁿ))` (`RegUReg.op`/`.unop`)
`↔ ICMod R (Rⁿ)` (Ehrlich, `ICMod.regUReg_end`/`RegUReg.icMod`). -/
theorem ic_matrix_iff_icMod {R : Type u} [Ring R] (n : ℕ) :
    IC (Matrix (Fin n) (Fin n) R) ↔ ICMod R (Fin n → R) := by
  rw [ic_iff_regUReg]
  constructor
  · intro h
    exact RegUReg.icMod (RegUReg.unop (RegUReg.of_mulEquiv
      (_root_.matrixRingEquivEndVecMulOpposite (ι := Fin n) (A := R)).toMulEquiv h))
  · intro h
    exact RegUReg.of_mulEquiv
      (_root_.matrixRingEquivEndVecMulOpposite (ι := Fin n) (A := R)).symm.toMulEquiv
      (ICMod.regUReg_end h).op

variable {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **`Mₙ(R)` is an IC ring for every left principal ideal domain `R`** (Khurana–Lam,
Proposition 5.10's first half). -/
theorem ic_matrix_of_isPrincipalIdealRing (n : ℕ) : IC (Matrix (Fin n) (Fin n) R) :=
  (ic_matrix_iff_icMod n).2 (ICMod.of_forall_submodule_free_finite (free_finite_submodule_pi n))

/-- Every von Neumann regular matrix over a left principal ideal domain is unit-regular. -/
theorem regUReg_matrix_of_isPrincipalIdealRing (n : ℕ) :
    RegUReg (Matrix (Fin n) (Fin n) R) :=
  ic_iff_regUReg.1 (ic_matrix_of_isPrincipalIdealRing n)

end DartLean
