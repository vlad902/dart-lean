module

public import DartLean.Slop.RingTheorems.T_545

@[expose] public section

namespace DartLean

/-! # Uniform dimension of simple and division-ring regular modules

Two small consequences of `DartLean/Slop/ChainConditions/GoldieDimension.lean` used by the `DIM_000006`
(uniform dimension) cells of DART's ring table:

* `udim_eq_one_of_isSimpleModule` — a simple module has uniform dimension `1`;
* `udim_self_eq_one` — a division ring has left uniform dimension `1`.

`Rᵐᵒᵖ` of a division ring is again a division ring, so the second lemma also supplies the
*right* uniform dimension recorded by DART (`DIM_000006` is not symmetric in general, but for a
division ring both sides are `1`).
-/

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The whole of a simple module is a uniform submodule. -/
theorem isUniformSubmodule_top_of_isSimpleModule [IsSimpleModule R M] :
    IsUniformSubmodule (⊤ : Submodule R M) :=
  isUniformSubmodule_of_isSimpleModule (IsSimpleModule.congr (Submodule.topEquiv (R := R) (M := M)))

/-- **A simple module has uniform dimension `1`.** -/
theorem udim_eq_one_of_isSimpleModule [IsSimpleModule R M] : udim R M = 1 :=
  udim_eq_of_isUniformSum
    ⟨⊤, ⊥, isUniformSubmodule_top_of_isSimpleModule, rfl, disjoint_bot_right,
      (sup_bot_eq _).symm⟩
    isEssential_top

/-- **A division ring has uniform dimension `1` as a module over itself.** -/
theorem udim_self_eq_one (D : Type*) [DivisionRing D] : udim D D = 1 :=
  udim_eq_one_of_isSimpleModule

end DartLean
