module

public import DartLean.Slop.Rings.R_110.Dimension
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000026`: `M₂(R_110)`, a non-principally-injective matrix ring

DaRT description: *`R = M_2(R_110)`*, "Non-principally injective matrix ring".
Source: Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Example 5.37, pp. 109–110
(`CITE_000766`).

`R_110 prm = k[x; σ]/(x²)` is a family ring, so `R_26` is indexed by the same parameters. -/

/-- `R_26` is indexed by `R_110`'s parameters. -/
abbrev R_26.Param := R_110.Param.{u}

/-- DART `RING_000026`: `M₂(R_110)`. -/
@[implicit_reducible]
noncomputable def R_26 (prm : R_26.Param) : Type u := Matrix (Fin 2) (Fin 2) (R_110 prm)

noncomputable instance (prm : R_26.Param) : Ring (R_26 prm) :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) (R_110 prm)))

instance (prm : R_26.Param) : Nontrivial (R_26 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) (R_110 prm)))

theorem R_110.countable (prm : R_110.Param.{u}) : Countable (R_110 prm) := by
  have h := R_110_card_eq prm
  exact Cardinal.mk_le_aleph0_iff.mp h.le

instance (prm : R_26.Param) : Countable (R_26 prm) :=
  have := R_110.countable prm
  inferInstanceAs (Countable (Fin 2 → Fin 2 → R_110 prm))

instance (prm : R_26.Param) : Infinite (R_26 prm) := by
  have : Infinite (R_110 prm) := by
    have h := R_110_card_eq prm
    exact Cardinal.infinite_iff.mpr (by rw [h])
  refine Infinite.of_injective (α := R_26 prm)
    (fun r : R_110 prm => (Matrix.of fun _ _ => r : Matrix (Fin 2) (Fin 2) (R_110 prm)))
    fun a b h => ?_
  exact congrFun (congrFun h 0) 0

attribute [dart_ring] R_26

end DartLean
