module

public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000030` — the right-not-left nonsingular ring

DART: *the triangular ring* `[[ℤ, ℤ/(2)], [0, ℤ/(2)]]`.

Encoded with the general triangular-ring recipe of `DartLean/Slop/Triangular/TriangularRing.lean`:
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N`, with `A × B` acting on the `(A, B)`-bimodule `N`
through its two projections.  Here `A = ℤ`, `B = ℤ/(2)` and `N = ℤ/(2)` — a left `ℤ`-module by
reduction mod `2` and a right `ℤ/(2)`-module by multiplication.  The off-diagonal copy of `ℤ/(2)`
is wrapped in the type synonym `R_30N` so that those actions are not put on `ZMod 2` itself.

DART records `is_commutative = false` (`R_30_not_forall_mul_comm`), cardinality `ℵ₀`
(derived by the closure), no `krull_dim` (and `R_30` is noncommutative, so `ringKrullDim`, which needs a
`CommSemiring`, is not statable anyway), and four subsets.  One of the four — the right singular
ideal — DART itself records as *derived* ("`Logic (rings) 488: has Right singular ideal {0} <===
ring is nonsingular on the right`"), so it is not restated here.  The Jacobson radical
`[[0, ℤ/(2)], [0, 0]]` is `R_30_jacobson_eq` / `R_30_mem_jacobson_iff_mk`.
-/

/-- The off-diagonal entry of `RING_000030`: `ℤ/(2)`, as a `(ℤ, ℤ/(2))`-bimodule. -/
def R_30N : Type := ZMod 2

instance : AddCommGroup R_30N := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Module ℤ R_30N := inferInstanceAs (Module ℤ (ZMod 2))
instance : Module (ZMod 2)ᵐᵒᵖ R_30N := inferInstanceAs (Module (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : SMulCommClass ℤ (ZMod 2)ᵐᵒᵖ R_30N :=
  inferInstanceAs (SMulCommClass ℤ (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : Nontrivial R_30N := inferInstanceAs (Nontrivial (ZMod 2))
instance : Fintype R_30N := inferInstanceAs (Fintype (ZMod 2))
instance : Countable R_30N := inferInstanceAs (Countable (ZMod 2))

namespace R_30N

/-- Read an element of `ℤ/(2)` as an off-diagonal entry. -/
def of (q : ZMod 2) : R_30N := q

/-- Read an off-diagonal entry as an element of `ℤ/(2)`. -/
def val (n : R_30N) : ZMod 2 := n

@[simp] theorem val_of (q : ZMod 2) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_30N) : of (val n) = n := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
theorem of_eq_zero_iff {q : ZMod 2} : of q = 0 ↔ q = 0 := Iff.rfl

end R_30N

/-- `RING_000030`: the triangular ring `[[ℤ, ℤ/(2)], [0, ℤ/(2)]]`. -/
@[implicit_reducible]
def R_30 := Triangular ℤ (ZMod 2) R_30N

instance : Ring R_30 := inferInstanceAs (Ring (Triangular ℤ (ZMod 2) R_30N))
instance : Nontrivial R_30 := inferInstanceAs (Nontrivial (Triangular ℤ (ZMod 2) R_30N))
instance : Countable R_30 := inferInstanceAs (Countable ((ℤ × ZMod 2) × R_30N))
instance : Infinite R_30 := inferInstanceAs (Infinite ((ℤ × ZMod 2) × R_30N))

namespace R_30

/-- The matrix `[[a, n], [0, b]]`, with `a : ℤ` and `b, n : ℤ/(2)`. -/
def mk (a : ℤ) (b n : ZMod 2) : R_30 := Triangular.mk a b (R_30N.of n)

/-- The off-diagonal entry of an element of `R_30`. -/
def entry (p : R_30) : ZMod 2 := R_30N.val (TriBimod.val (TrivSqZeroExt.snd p))

@[simp] theorem fst_mk (a : ℤ) (b n : ZMod 2) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_30N) a b (R_30N.of n)

@[simp] theorem entry_mk (a : ℤ) (b n : ZMod 2) : (mk a b n).entry = n := by
  change R_30N.val (TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b (R_30N.of n)))) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' : ℤ} {b b' n n' : ZMod 2} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ℤ × ZMod 2) = (a', b') := by rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_30` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_30) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_30N) p

theorem exists_mk (p : R_30) : ∃ (a : ℤ) (b n : ZMod 2), p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`, the left `ℤ`-action
being reduction mod `2`. -/
theorem mk_mul_mk (a a' : ℤ) (b b' n n' : ZMod 2) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') ((a : ZMod 2) * n' + n * b') := by
  change (Triangular.mk a b (R_30N.of n) * Triangular.mk a' b' (R_30N.of n') :
      Triangular ℤ (ZMod 2) R_30N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change (a : ℤ) • R_30N.of n' + (MulOpposite.op b' : (ZMod 2)ᵐᵒᵖ) • R_30N.of n
      = R_30N.of ((a : ZMod 2) * n' + n * b')
  change ((a : ℤ) • n' + n * b' : ZMod 2) = _
  rw [zsmul_eq_mul]
  rfl

theorem mk_add_mk (a a' : ℤ) (b b' n n' : ZMod 2) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_30N) a a' b b' (R_30N.of n) (R_30N.of n')

end R_30

/-- `R_30` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_30_not_forall_mul_comm : ¬ ∀ p q : R_30, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ℤ) (B := ZMod 2) (N := R_30N)

/-- The diagonal of `R_30` is semiprimitive: `J(ℤ) = J(ℤ/(2)) = 0`. -/
theorem R_30_jacobson_diag_eq_bot : Ring.jacobson (ℤ × ZMod 2) = ⊥ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  jacobson_prod_eq_bot jacobson_int_eq_bot (jacobson_eq_bot_of_divisionRing (ZMod 2))

theorem R_30_mem_jacobson_iff {x : R_30} : x ∈ Ring.jacobson R_30 ↔ x.fst = 0 := by
  have h : x ∈ Ring.jacobson R_30 ↔ TrivSqZeroExt.fst x ∈ Ring.jacobson (ℤ × ZMod 2) :=
    TrivSqZeroExt.mem_jacobson_iff
  rw [h, R_30_jacobson_diag_eq_bot, Ideal.mem_bot]

/-- **DART's `SUBSET_000001` for `RING_000030`**: the Jacobson radical is `[[0, ℤ/(2)], [0, 0]]`. -/
theorem R_30_mem_jacobson_iff_mk {x : R_30} :
    x ∈ Ring.jacobson R_30 ↔ ∃ q : ZMod 2, x = R_30.mk 0 0 q := by
  rw [R_30_mem_jacobson_iff]
  constructor
  · intro h
    refine ⟨x.entry, ?_⟩
    conv_lhs => rw [← R_30.mk_fst_entry x]
    rw [h]
    rfl
  · rintro ⟨q, rfl⟩
    rw [R_30.fst_mk]
    rfl

theorem R_30_jacobson_ne_bot : Ring.jacobson R_30 ≠ ⊥ := by
  intro h
  have hmem : R_30.mk 0 0 1 ∈ Ring.jacobson R_30 := R_30_mem_jacobson_iff_mk.mpr ⟨1, rfl⟩
  rw [h, Ideal.mem_bot, ← R_30.mk_zero] at hmem
  simpa using R_30.mk_eq_mk_iff.mp hmem

/-- `J(R_30)` is nilpotent — it squares to zero. -/
theorem R_30_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_30) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := TriBimod ℤ (ZMod 2) R_30N)
    R_30_jacobson_diag_eq_bot

attribute [dart_ring] R_30

end DartLean
