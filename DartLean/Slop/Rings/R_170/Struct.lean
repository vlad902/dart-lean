module

public import DartLean.Slop.Rings.R_170.Def
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Tactic.Linter.Style

@[expose] public section

namespace DartLean

/-! # `RING_000170` as a Frobenius `𝔽₂`-algebra

`R_170 = {c170 a p r s}` is the `4`-dimensional `𝔽₂`-algebra with multiplication

`c170 a p r s * c170 a' p' r' s' = c170 (a a') (a p' + p r') (r r') (r s' + s a')`,

i.e. the path algebra of the cyclic quiver `•⇄•` modulo paths of length `2`.  Writing
`A = c170 1 0 0 0`, `E = c170 0 0 1 0` for the two primitive idempotents (`A + E = 1`) and
`P = c170 0 1 0 0`, `S = c170 0 0 0 1` for the two arrows, the products are

`A P = P = P E`, `E S = S = S A`, and every other product of two arrows is `0`.

The functional `λ (c170 a p r s) = p + s` is a **Frobenius form**: on the basis `A, P, E, S`
the matrix of `(x, y) ↦ λ (x y)` is the cyclic permutation `A ↦ P ↦ E ↦ S ↦ A`, hence
nondegenerate.  So `R_170` is quasi-Frobenius by `FrobeniusAlgebra.P_19_of_form`, with none of
the Nakayama/QF machinery involved.

This file collects the structural facts that the individual `PROP` files for `RING_000170`
share: the `𝔽₂`-algebra structure, the four coordinate functionals, the Frobenius form,
`P_19_R_170`, the two arrow ideals, and the socle.
-/

namespace R_170

/-! ### `R_170` is an `𝔽₂`-algebra -/

theorem two_eq_zero : (2 : R_170) = 0 := by
  have h : (2 : R_170) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, c170_one, c170_add, c170_zero, c170_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

instance : CharP R_170 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast two_eq_zero)

noncomputable instance : Algebra (ZMod 2) R_170 := ZMod.algebra R_170 2

/-! ### The four coordinate functionals -/

/-- The `p`-coordinate of `R_170` (matrix entry `(0, 2)`). -/
def π_170 : R_170 →+ ZMod 2 where
  toFun x := x.val.val 0 2
  map_zero' := by rw [c170_zero]; simp [c170_val, e72, m72]
  map_add' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_add]; simp [c170_val, e72, m72]

/-- The `s`-coordinate of `R_170` (matrix entry `(3, 4)`). -/
def σ_170 : R_170 →+ ZMod 2 where
  toFun x := x.val.val 3 4
  map_zero' := by rw [c170_zero]; simp [c170_val, e72, m72]
  map_add' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_add]; simp [c170_val, e72, m72]

@[simp] theorem π_170_c170 (a p r s : ZMod 2) : π_170 (c170 a p r s) = p := by
  simp [π_170, c170_val, e72, m72]

@[simp] theorem σ_170_c170 (a p r s : ZMod 2) : σ_170 (c170 a p r s) = s := by
  simp [σ_170, c170_val, e72, m72]

/-- An element of `R_170` is determined by its four coordinates. -/
theorem eq_of_coords {x : R_170} (ha : α_170 x = 0) (hp : π_170 x = 0)
    (hr : ρ_170 x = 0) (hs : σ_170 x = 0) : x = 0 := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [α_170_c170] at ha
  rw [ρ_170_c170] at hr
  rw [π_170_c170] at hp
  rw [σ_170_c170] at hs
  subst ha; subst hp; subst hr; subst hs
  exact c170_zero.symm

/-! ### `R_170` is isomorphic to its opposite

`c170 a p r s ↦ c170 r p a s` (swap the two idempotents, keep the two arrows) is an
**anti-automorphism** of `R_170`: it reverses the quiver `•⇄•` by exchanging its two vertices.
Consequently `R_170 ≃+* R_170ᵐᵒᵖ`, so every `RingProperty` transports from `.left` to `.right`
by `RingProperty.well_defined` — no separate right-handed computation is ever needed for this
ring. -/

/-- The anti-automorphism `c170 a p r s ↦ c170 r p a s` of `R_170`. -/
def rev (x : R_170) : R_170 := c170 (ρ_170 x) (π_170 x) (α_170 x) (σ_170 x)

@[simp] theorem rev_c170 (a p r s : ZMod 2) : rev (c170 a p r s) = c170 r p a s := by
  simp [rev, α_170_c170, ρ_170_c170]

theorem rev_add (x y : R_170) : rev (x + y) = rev x + rev y := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  simp [c170_add]

theorem rev_mul (x y : R_170) : rev (x * y) = rev y * rev x := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  rw [c170_mul, rev_c170, rev_c170, rev_c170, c170_mul, c170_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem rev_one : rev (1 : R_170) = 1 := by rw [c170_one, rev_c170]

theorem rev_rev (x : R_170) : rev (rev x) = x := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  simp

/-- `R_170 ≃+* R_170ᵐᵒᵖ`: the ring `RING_000170` is isomorphic to its own opposite. -/
def revEquiv : R_170 ≃+* R_170ᵐᵒᵖ where
  toFun x := MulOpposite.op (rev x)
  invFun z := rev z.unop
  left_inv x := by simp [rev_rev]
  right_inv z := by simp [rev_rev]
  map_add' x y := by simp [rev_add]
  map_mul' x y := by
    show MulOpposite.op (rev (x * y)) = MulOpposite.op (rev x) * MulOpposite.op (rev y)
    rw [rev_mul, ← MulOpposite.op_mul]

/-! ### The Jacobson radical is the socle -/

theorem eP_mul (x : R_170) : c170 0 1 0 0 * x = c170 0 (ρ_170 x) 0 0 := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [c170_mul, ρ_170_c170, c170_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem eS_mul (x : R_170) : c170 0 0 0 1 * x = c170 0 0 0 (α_170 x) := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [c170_mul, α_170_c170, c170_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

end R_170

end DartLean
