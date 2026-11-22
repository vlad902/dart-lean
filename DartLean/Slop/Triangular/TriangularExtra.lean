module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

universe u

namespace DartLean

/-! # More generic triangular-ring facts

Companion to `DartLean/Slop/Triangular/TriangularCommCorners.lean`, `TriangularKasch.lean` and
`TriangularRefutations.lean`.  Everything here is stated for an arbitrary triangular ring
`[[A, N], [0, B]]` (with commutative corners where the statement needs it), and is used by
`RING_000030 = [[ℤ, ℤ/(2)], [0, ℤ/(2)]]` and `RING_000039` (Chase's ring).

* `Triangular.fstRingHom` — the `(1,1)`-entry as a ring homomorphism to `A` (the companion of
  `Triangular.sndRingHom` from `TriangularKasch.lean`).
* `P_96_op_of_commutator_mem_jacobson` / `Triangular.P_96_op` — the *right* half of
  `PROP_000096` (quasi-duo), which the left-handed `Triangular.P_96` does not give.
* `Triangular.not_P_32` — a triangular ring with `N ≠ 0` is never semicommutative
  (`PROP_000032`); DART's witnesses `a = [[1,0],[0,0]]`, `b = [[0,0],[0,1]]`, `r = [[0,1],[0,0]]`.
* `Triangular.not_P_39_of_orthogonalIdempotents` — an infinite orthogonal family in the lower
  corner lifts to one in the triangular ring (`PROP_000039`).
-/

/-- **A ring that is commutative modulo its Jacobson radical is right quasi-duo too.**  The
opposite-ring counterpart of `P_96_of_commutator_mem_jacobson`; `J(Rᵐᵒᵖ) = op (J(R))` is
TauCeti's `op_mem_jacobson_mulOpposite_iff`. -/
theorem P_96_op_of_commutator_mem_jacobson {R : Type u} [Ring R]
    (h : ∀ x y : R, x * y - y * x ∈ Ring.jacobson R) : P_96.right R := by
  refine P_96_of_commutator_mem_jacobson (fun X Y => ?_)
  have hkey : X * Y - Y * X
      = MulOpposite.op (Y.unop * X.unop - X.unop * Y.unop) := by
    rw [MulOpposite.op_sub]
    rfl
  rw [hkey]
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (h _ _)

namespace Triangular

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The `(1,1)`-entry of a triangular ring, as a ring homomorphism to the upper corner. -/
def fstRingHom : Triangular A B N →+* A where
  toFun x := x.fst.1
  map_one' := rfl
  map_mul' x y := by rw [TrivSqZeroExt.fst_mul]; rfl
  map_zero' := rfl
  map_add' x y := by rw [TrivSqZeroExt.fst_add]; rfl

@[simp] theorem fstRingHom_apply (x : Triangular A B N) : fstRingHom x = x.fst.1 := rfl

theorem fstRingHom_surjective' : Function.Surjective (fstRingHom (A := A) (B := B) (N := N)) :=
  fun a => ⟨mk a 0 0, by rw [fstRingHom_apply, fst_mk]⟩

variable (hA : ∀ a a' : A, a * a' = a' * a) (hB : ∀ b b' : B, b * b' = b' * b)

include hA hB in
/-- **`PROP_000096` (quasi-duo) on the right for a triangular ring with commutative corners.** -/
theorem P_96_op : _root_.DartLean.P_96.left (Triangular A B N)ᵐᵒᵖ :=
  P_96_op_of_commutator_mem_jacobson (commutator_mem_jacobson hA hB)

/-- **A triangular ring with a nonzero off-diagonal bimodule is not semicommutative**
(`PROP_000032`): with `a = [[1,0],[0,0]]` and `b = [[0,0],[0,1]]` we have `a b = 0`, yet
`a · [[0,n],[0,0]] · b = [[0,n],[0,0]] ≠ 0`. -/
theorem not_P_32 [Nontrivial N] : ¬ _root_.DartLean.P_32 (Triangular A B N) := by
  intro h
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hab : (e : Triangular A B N) * mk (0 : A) (1 : B) (0 : N) = 0 := by
    rw [e, mk_mul_mk]
    refine Eq.trans ?_ mk_zero_zero_zero
    exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], by rw [zero_mul], by simp⟩
  have hkey := h e (mk (0 : A) (1 : B) (0 : N)) hab (off n)
  rw [e_mul_off] at hkey
  refine hn ?_
  refine (off_eq_zero_iff (A := A) (B := B)).mp ?_
  rw [← hkey, off, mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨by rw [mul_zero], by rw [zero_mul], ?_⟩
  rw [smul_zero, zero_add, MulOpposite.op_one, one_smul]

/-- **A triangular ring inherits any infinite orthogonal family of idempotents from its lower
corner** (`PROP_000039`): `b ↦ [[0,0],[0,b]]` is a multiplicative, additive, injective map. -/
theorem not_P_39_of_orthogonalIdempotents (f : ℕ → B) (hf : OrthogonalIdempotents f)
    (hf0 : ∀ n, f n ≠ 0) : ¬ P_39 (Triangular A B N) := by
  intro h
  refine h ⟨fun n => mk 0 (f n) 0, ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => ?_⟩
  · change mk (0 : A) (f n) (0 : N) * mk 0 (f n) 0 = mk 0 (f n) 0
    rw [mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], (hf.idem n).eq, by simp⟩
  · change mk (0 : A) (f i) (0 : N) * mk 0 (f j) 0 = 0
    rw [mk_mul_mk]
    refine Eq.trans ?_ mk_zero_zero_zero
    exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], hf.ortho hij, by simp⟩
  · refine hf0 n ?_
    rw [← mk_zero_zero_zero (A := A) (B := B) (N := N)] at hn
    exact (mk_eq_mk_iff.mp hn).2.1

end Triangular

end DartLean
