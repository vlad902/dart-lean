module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Basic.Countable.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000206` — the Kronecker algebra `Γ₂(ℤ)`

DART: *the Kronecker algebra `Γ₂(ℤ)` is the triangular ring* `[[ℤ, ℤ × ℤ], [0, ℤ]]`.

Encoded with the same triangular-ring recipe as `RING_000126`: a triangular ring
`[[A, N], [0, B]]` is the split square-zero extension of the diagonal `A × B` by the
`(A, B)`-bimodule `N`, where `A × B` acts on `N` through its two projections,
`(a, b) • n = a • n` and `n • (a, b) = n • b`.  So `[[ℤ, ℤ × ℤ], [0, ℤ]]` is
`TrivSqZeroExt (ℤ × ℤ) (ℤ × ℤ)`, with the *second* `ℤ × ℤ` carrying that bimodule structure and
the first being the diagonal ring; matching
`((a, b), n) * ((a', b'), n') = ((a a', b b'), a • n' + n • b')`, the triangular-matrix product.

The off-diagonal copy is wrapped in the type synonym `R_206N` so that its bimodule instances
(left `ℤ × ℤ`-action through `fst`, right action through `snd`) do not collide with the diagonal
ring's own `Module (ℤ × ℤ) (ℤ × ℤ)` instance.

DART records no `krull_dim` (and `R_206` is noncommutative, so `ringKrullDim` — which needs
`CommSemiring` — is not statable anyway).  Its four recorded subsets are the left/right singular
ideals and the left/right socles, all `{0}`; none of those map onto this repo's `Ring.lean` helper
`abbrev`s (`units`/`zeroDivisors`/`idempotents`/`nilpotents`), and DART itself records all four as
*derived* from the corresponding properties ("`Logic (rings) ?: has Left socle {0} <=== ring is
not nonzero socle on the left`"), so, as for `RING_000179`, no subset lemmas are stated here. -/

/-- The off-diagonal entry of `Γ₂(ℤ)`: `ℤ × ℤ`, as an `(ℤ, ℤ)`-bimodule. -/
def R_206N : Type := ℤ × ℤ

instance : AddCommGroup R_206N := inferInstanceAs (AddCommGroup (ℤ × ℤ))

namespace R_206N

/-- Read a pair as an off-diagonal entry. -/
def of (v : ℤ × ℤ) : R_206N := v

/-- Read an off-diagonal entry as a pair. -/
def val (v : R_206N) : ℤ × ℤ := v

@[simp] theorem val_of (v : ℤ × ℤ) : val (of v) = v := rfl

@[simp] theorem val_zero : val 0 = 0 := rfl

end R_206N

namespace R_206.Bimodule

/-- The diagonal `ℤ × ℤ` acts on the off-diagonal entry on the left through its first
projection. -/
instance : Module (ℤ × ℤ) R_206N := Module.compHom R_206N (RingHom.fst ℤ ℤ)

theorem smul_def (p : ℤ × ℤ) (v : R_206N) : p • v = p.1 • v := rfl

/-- Second projection off the opposite ring; a `RingHom` because `ℤ` is commutative. -/
def sndOp : (ℤ × ℤ)ᵐᵒᵖ →+* ℤ where
  toFun p := p.unop.2
  map_one' := rfl
  map_mul' _ _ := mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The diagonal `ℤ × ℤ` acts on the off-diagonal entry on the right through its second
projection. -/
instance : Module (ℤ × ℤ)ᵐᵒᵖ R_206N := Module.compHom R_206N sndOp

theorem op_smul_def (p : (ℤ × ℤ)ᵐᵒᵖ) (v : R_206N) : p • v = p.unop.2 • v := rfl

instance : SMulCommClass (ℤ × ℤ) (ℤ × ℤ)ᵐᵒᵖ R_206N where
  smul_comm p q v := by
    rw [smul_def, op_smul_def, op_smul_def, smul_def]
    exact smul_comm _ _ _

end R_206.Bimodule

/-- `RING_000206`: the Kronecker algebra `Γ₂(ℤ) = [[ℤ, ℤ × ℤ], [0, ℤ]]`. -/
@[implicit_reducible]
def R_206 := TrivSqZeroExt (ℤ × ℤ) R_206N

instance : Ring R_206 := inferInstanceAs (Ring (TrivSqZeroExt (ℤ × ℤ) R_206N))

instance : Nontrivial R_206 := inferInstanceAs (Nontrivial (TrivSqZeroExt (ℤ × ℤ) R_206N))

instance : Countable R_206N := inferInstanceAs (Countable (ℤ × ℤ))

instance : Countable R_206 := inferInstanceAs (Countable ((ℤ × ℤ) × R_206N))

namespace R_206

/-- The matrix `[[a, m], [0, b]]`. -/
def mk (a b : ℤ) (m : R_206N) : R_206 := TrivSqZeroExt.inl (a, b) + TrivSqZeroExt.inr m

@[simp] theorem fst_mk (a b : ℤ) (m : R_206N) : (mk a b m).fst = (a, b) := by
  rw [mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

@[simp] theorem snd_mk (a b : ℤ) (m : R_206N) : (mk a b m).snd = m := by
  rw [mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem ext {p q : R_206} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  TrivSqZeroExt.ext h₁ h₂

/-- The triangular product, in coordinates: the diagonal multiplies entrywise … -/
theorem fst_mul (p q : R_206) : (p * q).fst = p.fst * q.fst := TrivSqZeroExt.fst_mul p q

/-- … and the off-diagonal entry is `a · n' + n · b'`. -/
theorem snd_mul (p q : R_206) :
    (p * q).snd = p.fst • q.snd + MulOpposite.op q.fst • p.snd :=
  TrivSqZeroExt.snd_mul p q

/-- `[[a, m], [0, b]] * [[a', m'], [0, b']] = [[a a', a m' + m b'], [0, b b']]`. -/
theorem mk_mul_mk (a b a' b' : ℤ) (m m' : R_206N) :
    mk a b m * mk a' b' m' = mk (a * a') (b * b') (a • m' + b' • m) := by
  refine ext ?_ ?_
  · rw [fst_mul, fst_mk, fst_mk, fst_mk, Prod.mk_mul_mk]
  · rw [snd_mul, snd_mk, snd_mk, fst_mk, fst_mk, R_206.Bimodule.smul_def,
      R_206.Bimodule.op_smul_def, snd_mk]
    rfl

/-- The diagonal idempotent `e = [[1, 0], [0, 0]]`. -/
def e : R_206 := mk 1 0 0

/-- The off-diagonal element `x = [[0, (1,0)], [0, 0]]`. -/
def x : R_206 := mk 0 0 (R_206N.of (1, 0))

theorem e_mul_e : e * e = e := by rw [e, mk_mul_mk]; norm_num

/-- `e x = x`. -/
theorem e_mul_x : e * x = x := by
  rw [e, x, mk_mul_mk]
  norm_num

/-- `x e = 0`. -/
theorem x_mul_e : x * e = 0 := by
  rw [x, e, mk_mul_mk]
  refine ext ?_ ?_ <;> simp [mk]

theorem e_ne_zero : e ≠ 0 := by
  intro h
  have h₁ : (e : R_206).fst = (0 : R_206).fst := by rw [h]
  rw [e, fst_mk, TrivSqZeroExt.fst_zero] at h₁
  simp at h₁

theorem e_ne_one : e ≠ 1 := by
  intro h
  have h₁ : (e : R_206).fst = (1 : R_206).fst := by rw [h]
  rw [e, fst_mk, show (1 : R_206).fst = (1 : ℤ × ℤ) from TrivSqZeroExt.fst_one] at h₁
  simp at h₁

theorem x_ne_zero : x ≠ 0 := by
  intro hx
  have h := congrArg (fun p : R_206 => R_206N.val p.snd) hx
  rw [x, snd_mk] at h
  simp at h

/-- The Kronecker algebra is not commutative: `e x = x ≠ 0 = x e`, so the idempotent `e` is not
central (this is the standard reason `Γ₂(ℤ)` is not an Abelian ring). -/
theorem not_commutative : ¬ ∀ p q : R_206, p * q = q * p := by
  intro h
  exact x_ne_zero (by rw [← e_mul_x, h, x_mul_e])

end R_206

attribute [dart_ring] R_206

end DartLean
