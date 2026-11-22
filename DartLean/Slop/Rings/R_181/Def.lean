module

public import DartLean.Slop.Matrix.BlockDoublingLimit
public import DartLean.Attributes
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `RING_000181` — $\varinjlim T_{2^n}(\mathbb Q)$

DART's `RING_000181` is the direct limit of the **upper-triangular** matrix rings `T_{2^n}(ℚ)`
along the block-diagonal doubling embeddings `A ↦ [[A,0],[0,A]]` (which do land in the
upper-triangular subring: see `BlockDoubling.dbl_mem_UT`).

The tower lives in `DartLean/Slop/Matrix/BlockDoublingLimit.lean`: `BlockDoubling.UT n` is the
upper-triangular `Subring` of `M_{2^n}(ℚ)` with respect to the linear order on the index set
`BlockDoubling.I n` induced by the rank function `BlockDoubling.rk` (injective into
`Fin (2^n)` by `rk_injective`/`rk_lt`, so `UT n` really is `T_{2^n}(ℚ)`). -/

/-- **`RING_000181`**: $\varinjlim T_{2^n}(\mathbb Q)$. -/
@[implicit_reducible]
def R_181 : Type := DirectLimit Tri (fun i j h ↦ triHom i j h)

noncomputable instance : Ring R_181 := by unfold R_181; infer_instance

instance : Nontrivial R_181 := by unfold R_181; infer_instance

namespace R_181

/-- The canonical map `T_{2^n}(ℚ) →+* R_181`. -/
def ι (n : ℕ) : Tri n →+* R_181 where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def n x y).symm
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' x y := (DirectLimit.add_def n x y).symm

@[simp] theorem ι_apply (n : ℕ) (x : Tri n) : ι n x = ⟦⟨n, x⟩⟧ := rfl

theorem ι_injective (n : ℕ) : Function.Injective (ι n) :=
  DirectLimit.mk_injective _ triHom_injective n

theorem exists_ι (z : R_181) : ∃ n x, z = ι n x := by
  obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ triHom i j h) z
  exact ⟨n, x, hx⟩

end R_181

/-- `R_181` is countable: a quotient of `Σ n, T_{2^n}(ℚ)`. -/
theorem R_181_countable : Countable R_181 := by
  have hs : Countable (Σ n : ℕ, Tri n) := inferInstance
  unfold R_181
  exact Quotient.countable

attribute [dart_ring] R_181

end DartLean
