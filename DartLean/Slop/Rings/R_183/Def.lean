module

public import DartLean.Slop.Matrix.BlockDoublingLimit
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import DartLean.Attributes
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `RING_000183` — $\varinjlim M_{2^n}(\mathbb Q)$

DART's `RING_000183` is the direct limit of the full matrix rings `M_{2^n}(ℚ)` along the
block-diagonal doubling embeddings `A ↦ [[A,0],[0,A]]`.  The tower and its structure maps live in
`DartLean/Slop/Matrix/BlockDoublingLimit.lean`; here we take Mathlib's `DirectLimit` of it.

Note this is a genuinely *noncommutative* colimit of rings, which Mathlib's `Ring.DirectLimit`
(`Mathlib/Algebra/Colimit/Ring.lean`, a quotient of `FreeCommRing`) does **not** cover — but the
`DirectLimit` of `Mathlib/Algebra/Colimit/DirectLimit.lean` does: it carries a `Ring` instance for
any directed system of `RingHomClass` maps, commutative or not. -/

/-- **`RING_000183`**: $\varinjlim M_{2^n}(\mathbb Q)$. -/
@[implicit_reducible]
def R_183 : Type := DirectLimit Mat (fun i j h ↦ matHom i j h)

noncomputable instance : Ring R_183 := by unfold R_183; infer_instance

instance : Nontrivial R_183 := by unfold R_183; infer_instance

namespace R_183

/-- The canonical map `M_{2^n}(ℚ) →+* R_183`. -/
def ι (n : ℕ) : Mat n →+* R_183 where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def n x y).symm
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' x y := (DirectLimit.add_def n x y).symm

@[simp] theorem ι_apply (n : ℕ) (x : Mat n) : ι n x = ⟦⟨n, x⟩⟧ := rfl

theorem ι_injective (n : ℕ) : Function.Injective (ι n) :=
  DirectLimit.mk_injective _ matHom_injective n

theorem exists_ι (z : R_183) : ∃ n x, z = ι n x := by
  obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ matHom i j h) z
  exact ⟨n, x, hx⟩

theorem exists_ι₂ (z w : R_183) : ∃ n A B, z = ι n A ∧ w = ι n B := by
  obtain ⟨n, A, B, hA, hB⟩ := DirectLimit.exists_eq_mk₂ (f := fun i j h ↦ matHom i j h) z w
  exact ⟨n, A, B, hA, hB⟩

end R_183

/-- `R_183` is countable: a quotient of `Σ n, M_{2^n}(ℚ)`. -/
theorem R_183_countable : Countable R_183 := by
  have hs : Countable (Σ n : ℕ, Mat n) := inferInstance
  unfold R_183
  exact Quotient.countable

/-- Each `M_{2^n}(ℚ)` is von Neumann regular, being semisimple. -/
theorem Mat_isVonNeumannRegular (n : ℕ) : IsVonNeumannRegular (Mat n) :=
  isVonNeumannRegular_of_isSemisimpleRing (Mat n)

/-- `R_183` is von Neumann regular: every element comes from some `M_{2^n}(ℚ)`, which is
semisimple hence von Neumann regular, and the witness transports along the (ring hom) `ι n`. -/
theorem R_183_isVonNeumannRegular : IsVonNeumannRegular R_183 := by
  intro z
  obtain ⟨n, A, rfl⟩ := R_183.exists_ι z
  obtain ⟨B, hB⟩ := Mat_isVonNeumannRegular n A
  refine ⟨R_183.ι n B, ?_⟩
  rw [← map_mul, ← map_mul, ← hB]

attribute [dart_ring] R_183

end DartLean
