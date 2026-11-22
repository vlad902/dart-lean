module

public import DartLean.Slop.Triangular.TriangularNonsingular
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000217` — `T_2(𝔽_2)`

DART: *`R = T_2(F_2)`, the upper triangular matrices over the field of two elements `F_2`.*

The `2 × 2` upper triangular matrices over a ring `K` are exactly the triangular ring
`[[K, K], [0, K]]` — that is the whole content of `DartLean/Slop/Triangular/TriangularRing.lean`'s recipe
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N`, at `A = B = N = K`.  So `R_217` is
`Triangular (ZMod 2) (ZMod 2) R_217N`, with the off-diagonal copy of `ZMod 2` wrapped in the type
synonym `R_217N` so that the two `ZMod 2`-actions carried by `TriBimod` are not installed on
`ZMod 2` itself.  `R_217.mk a b n` is the matrix `[[a, n], [0, b]]` and `R_217.mk_mul_mk` is
literally the `2 × 2` upper triangular product.

DART records `is_commutative = false` (`R_217_not_forall_mul_comm`), cardinality `8`
(`R_217_fintypeCard_eq`: `2 · 2 · 2`), Krull dimension `0` and global dimension `1` (neither statable
here — `ringKrullDim` needs a `CommSemiring`, and no ring global dimension is used here), and two
subsets: the left and right singular ideals are `{0}` (`R_217_singularIdeal_eq`,
`R_217_singularIdeal_op_eq`), both instances of `Triangular.isLeftNonsingular` /
`Triangular.isLeftNonsingular_op` for a triangular ring over two division rings.

Also here, for the property files: the Jacobson radical is the square-zero ideal of off-diagonal
entries (`R_217_jacobson_eq`, `R_217_isNilpotent_jacobson`), so `R_217` is not semiprimitive but
has nilpotent radical.
-/

/-- The off-diagonal entry of `RING_000217`: `𝔽_2`, as an `(𝔽_2, 𝔽_2)`-bimodule. -/
def R_217N : Type := ZMod 2

instance : AddCommGroup R_217N := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Module (ZMod 2) R_217N := inferInstanceAs (Module (ZMod 2) (ZMod 2))
instance : Module (ZMod 2)ᵐᵒᵖ R_217N := inferInstanceAs (Module (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : SMulCommClass (ZMod 2) (ZMod 2)ᵐᵒᵖ R_217N :=
  inferInstanceAs (SMulCommClass (ZMod 2) (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : IsCentralScalar (ZMod 2) R_217N :=
  inferInstanceAs (IsCentralScalar (ZMod 2) (ZMod 2))
instance : Nontrivial R_217N := inferInstanceAs (Nontrivial (ZMod 2))
instance : Fintype R_217N := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq R_217N := inferInstanceAs (DecidableEq (ZMod 2))

namespace R_217N

/-- Read an element of `𝔽_2` as an off-diagonal entry. -/
def of (q : ZMod 2) : R_217N := q

/-- Read an off-diagonal entry as an element of `𝔽_2`. -/
def val (n : R_217N) : ZMod 2 := n

@[simp] theorem val_of (q : ZMod 2) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_217N) : of (val n) = n := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
theorem of_eq_zero_iff {q : ZMod 2} : of q = 0 ↔ q = 0 := Iff.rfl

end R_217N

/-- `RING_000217`: `T_2(𝔽_2)`, the triangular ring `[[𝔽_2, 𝔽_2], [0, 𝔽_2]]`. -/
@[implicit_reducible]
def R_217 := Triangular (ZMod 2) (ZMod 2) R_217N

instance : Ring R_217 := inferInstanceAs (Ring (Triangular (ZMod 2) (ZMod 2) R_217N))
instance : Nontrivial R_217 := inferInstanceAs (Nontrivial (Triangular (ZMod 2) (ZMod 2) R_217N))
instance : Fintype R_217 := inferInstanceAs (Fintype ((ZMod 2 × ZMod 2) × R_217N))
instance : DecidableEq R_217 := inferInstanceAs (DecidableEq ((ZMod 2 × ZMod 2) × R_217N))
instance : Finite R_217 := inferInstanceAs (Finite ((ZMod 2 × ZMod 2) × R_217N))
instance : Countable R_217 := inferInstanceAs (Countable ((ZMod 2 × ZMod 2) × R_217N))

namespace R_217

/-- The matrix `[[a, n], [0, b]]`, with `a, b, n : 𝔽_2`. -/
def mk (a b n : ZMod 2) : R_217 := Triangular.mk a b (R_217N.of n)

/-- The off-diagonal entry of an element of `R_217`. -/
def entry (p : R_217) : ZMod 2 := R_217N.val (TriBimod.val (TrivSqZeroExt.snd p))

@[simp] theorem fst_mk (a b n : ZMod 2) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_217N) a b (R_217N.of n)

@[simp] theorem entry_mk (a b n : ZMod 2) : (mk a b n).entry = n := by
  change R_217N.val (TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b (R_217N.of n)))) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' b b' n n' : ZMod 2} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ZMod 2 × ZMod 2) = (a', b') := by
      rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_217` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_217) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_217N) p

theorem exists_mk (p : R_217) : ∃ a b n : ZMod 2, p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]` — the `2 × 2`
upper triangular matrix product over `𝔽_2`. -/
theorem mk_mul_mk (a a' b b' n n' : ZMod 2) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') (a * n' + n * b') := by
  change (Triangular.mk a b (R_217N.of n) * Triangular.mk a' b' (R_217N.of n') :
      Triangular (ZMod 2) (ZMod 2) R_217N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change a • R_217N.of n' + (MulOpposite.op b' : (ZMod 2)ᵐᵒᵖ) • R_217N.of n
      = R_217N.of (a * n' + n * b')
  rfl

theorem mk_add_mk (a a' b b' n n' : ZMod 2) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_217N) a a' b b' (R_217N.of n) (R_217N.of n')

end R_217

/-- `R_217` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_217_not_forall_mul_comm : ¬ ∀ p q : R_217, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ZMod 2) (B := ZMod 2) (N := R_217N)

/-! ### The Jacobson radical -/

/-- The diagonal of `R_217` is semiprimitive: `J(𝔽_2) = 0`. -/
theorem R_217_jacobson_diag_eq_bot : Ring.jacobson (ZMod 2 × ZMod 2) = ⊥ :=
  jacobson_prod_eq_bot (jacobson_eq_bot_of_divisionRing (ZMod 2))
    (jacobson_eq_bot_of_divisionRing (ZMod 2))

theorem R_217_mem_jacobson_iff {x : R_217} : x ∈ Ring.jacobson R_217 ↔ x.fst = 0 := by
  have h : x ∈ Ring.jacobson R_217 ↔ TrivSqZeroExt.fst x ∈ Ring.jacobson (ZMod 2 × ZMod 2) :=
    TrivSqZeroExt.mem_jacobson_iff
  rw [h, R_217_jacobson_diag_eq_bot, Ideal.mem_bot]

/-- The Jacobson radical of `R_217` is `[[0, 𝔽_2], [0, 0]]`. -/
theorem R_217_mem_jacobson_iff_mk {x : R_217} :
    x ∈ Ring.jacobson R_217 ↔ ∃ q : ZMod 2, x = R_217.mk 0 0 q := by
  rw [R_217_mem_jacobson_iff]
  constructor
  · intro h
    refine ⟨x.entry, ?_⟩
    conv_lhs => rw [← R_217.mk_fst_entry x]
    rw [h]
    rfl
  · rintro ⟨q, rfl⟩
    rw [R_217.fst_mk]
    rfl

theorem R_217_jacobson_ne_bot : Ring.jacobson R_217 ≠ ⊥ :=
  Triangular.jacobson_ne_bot (A := ZMod 2) (B := ZMod 2) (N := R_217N)

/-- `J(R_217)` is nilpotent — it squares to zero. -/
theorem R_217_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_217) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := TriBimod (ZMod 2) (ZMod 2) R_217N)
    R_217_jacobson_diag_eq_bot

/-! ### The two singular ideals -/

/-- `R_217` is left nonsingular. -/
theorem R_217_isLeftNonsingular : IsLeftNonsingular R_217 :=
  Triangular.isLeftNonsingular (A := ZMod 2) (B := ZMod 2) (N := R_217N)

/-- `R_217` is right nonsingular. -/
theorem R_217_isLeftNonsingular_mop : IsLeftNonsingular R_217ᵐᵒᵖ :=
  Triangular.isLeftNonsingular_op (A := ZMod 2) (B := ZMod 2) (N := R_217N)

/-- The only idempotents of `𝔽_2` are `0` and `1`. -/
theorem zmod_two_isIdempotentElem_eq (a : ZMod 2) (_ : IsIdempotentElem a) : a = 0 ∨ a = 1 :=
  have hdec : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  hdec a

attribute [dart_ring] R_217

end DartLean
