module

public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Data.Rat.Encodable
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000182` — $\varinjlim \mathbb Q^{2^n}$

DART's `RING_000182` is the direct limit of the system
`ℚ^{2^n} → ℚ^{2^{n+1}}`, `(v₁,…,v_{2^n}) ↦ (v₁,…,v_{2^n},v₁,…,v_{2^n})` (duplicate the tuple).

We realise this with Mathlib's `DirectLimit` (`Mathlib/Algebra/Colimit/DirectLimit.lean`), the
quotient-of-a-sigma-type colimit of a directed system of `FunLike`s, which already carries the
whole tower of algebraic instances (here: `CommRing`).

Rather than iterating the "duplicate once" map, the composite `ℚ^{2^n} → ℚ^{2^m}` (`n ≤ m`) is
given in closed form as *reindexing along `k ↦ k % 2^n`*: repeating a `2^n`-tuple `2^{m-n}` times
is exactly `v ∘ (· % 2^n)`. That makes both `DirectedSystem` axioms one-liners
(`Nat.mod_eq_of_lt` and `Nat.mod_mod_of_dvd`), and being a *precomposition* on a Pi type it is
visibly a ring hom. -/

namespace R_182

/-- The `n`-th factor of the system, `ℚ^{2^n}`. -/
abbrev G (n : ℕ) : Type := Fin (2 ^ n) → ℚ

/-- Reindexing `Fin (2^m) → Fin (2^n)`, `k ↦ k % 2^n`.  For `n ≤ m` this is the map along which
duplication happens. -/
def idx (n : ℕ) {m : ℕ} (k : Fin (2 ^ m)) : Fin (2 ^ n) :=
  ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The structure map `ℚ^{2^n} → ℚ^{2^m}`: repeat the tuple `2^{m-n}` times. -/
def f (n m : ℕ) (_ : n ≤ m) : G n →+* G m where
  toFun v k := v (idx n k)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem f_apply {n m : ℕ} (h : n ≤ m) (v : G n) (k : Fin (2 ^ m)) :
    f n m h v k = v (idx n k) := rfl

instance : DirectedSystem G (fun i j h ↦ f i j h) where
  map_self := by
    intro i x
    funext k
    simp only [f_apply, idx]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  map_map := by
    intro k j i hij _ x
    funext t
    simp only [f_apply, idx]
    congr 1
    exact Fin.ext (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hij))

end R_182

open R_182 in
/-- **`RING_000182`**: $\varinjlim \mathbb Q^{2^n}$, the direct limit of `ℚ^{2^n}` along the
tuple-duplication maps. -/
@[implicit_reducible]
def R_182 : Type := DirectLimit G (fun i j h ↦ f i j h)

noncomputable instance : CommRing R_182 := by unfold R_182; infer_instance

instance : Nontrivial R_182 := by unfold R_182; infer_instance

namespace R_182

/-- The canonical map from the `n`-th factor into the limit. -/
def ι (n : ℕ) : G n →+* R_182 where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def n x y).symm
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' x y := (DirectLimit.add_def n x y).symm

@[simp] theorem ι_apply (n : ℕ) (x : G n) : ι n x = ⟦⟨n, x⟩⟧ := rfl

theorem f_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (f n m h) := by
  intro v w hvw
  funext k
  have := congrFun hvw ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) h)⟩
  simpa [f, idx, Nat.mod_eq_of_lt k.isLt] using this

theorem ι_injective (n : ℕ) : Function.Injective (ι n) :=
  DirectLimit.mk_injective _ f_injective n

theorem exists_ι (z : R_182) : ∃ n x, z = ι n x := by
  obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ f i j h) z
  exact ⟨n, x, hx⟩

end R_182

/-- `R_182` is countable: it is a quotient of `Σ n, ℚ^{2^n}`, a countable sigma type. -/
theorem R_182_countable : Countable R_182 := by
  have hs : Countable (Σ n : ℕ, R_182.G n) := inferInstance
  unfold R_182
  exact Quotient.countable

/-- `R_182` is von Neumann regular: every element comes from some `ℚ^{2^n}` (a finite product of
fields), where `y := x⁻¹` coordinatewise is a weak inverse (`a * a⁻¹ * a = a` holds in a field
even at `a = 0`). -/
theorem R_182_isVonNeumannRegular : IsVonNeumannRegular R_182 := by
  intro z
  obtain ⟨n, x, rfl⟩ := R_182.exists_ι z
  refine ⟨R_182.ι n (fun k ↦ (x k)⁻¹), ?_⟩
  rw [← map_mul, ← map_mul]
  congr 1
  funext k
  simp only [Pi.mul_apply]
  rcases eq_or_ne (x k) 0 with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ h, one_mul]

/-- `R_182` is reduced: a commutative von Neumann regular ring is reduced. -/
theorem R_182_isReduced : IsReduced R_182 :=
  isReduced_of_mul_comm_of_vonNeumannRegular (fun a b ↦ mul_comm a b) R_182_isVonNeumannRegular

attribute [dart_ring] R_182

end DartLean
