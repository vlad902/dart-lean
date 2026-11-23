module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Attributes
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-! # `RING_000019` — the right-not-left Noetherian triangular ring

DART: *the triangular ring* `[[ℤ, ℚ], [0, ℚ]]`.

Encoded with the general triangular-ring recipe of `DartLean/Slop/Triangular/TriangularRing.lean`:
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N` for an `(A, B)`-bimodule `N`, with `A × B` acting on
`N` through its two projections.  Here `A = ℤ`, `B = ℚ` and `N = ℚ` — a left `ℤ`-module by
restriction of scalars along `ℤ → ℚ` and a right `ℚ`-module by multiplication.  The off-diagonal
copy of `ℚ` is wrapped in the type synonym `R_19N` so that those actions are not put on `ℚ`
itself.

DART records `is_commutative = false` (`R_19_not_forall_mul_comm`), cardinality `ℵ₀`
(derived by the closure), no `krull_dim` (and `R_19` is noncommutative, so `ringKrullDim`, which needs a
`CommSemiring`, is not statable anyway), and five subsets.  Two of the five — the left and right
singular ideals — DART itself records as *derived* ("`Logic (rings) 487/488: has Left/Right
singular ideal {0} <=== ring is nonsingular on the left/right`"), so, as for `RING_000206`, they
are not restated here.  The Jacobson radical `[[0, ℚ], [0, 0]]` is `R_19_mem_jacobson_iff_mk`
(equivalently the nilpotents, `R_19_nilpotents_eq`).
-/

/-- The off-diagonal entry of `RING_000019`: `ℚ`, as a `(ℤ, ℚ)`-bimodule. -/
def R_19N : Type := ℚ

instance : AddCommGroup R_19N := inferInstanceAs (AddCommGroup ℚ)
instance : Module ℤ R_19N := inferInstanceAs (Module ℤ ℚ)
instance : Module ℚᵐᵒᵖ R_19N := inferInstanceAs (Module ℚᵐᵒᵖ ℚ)
instance : SMulCommClass ℤ ℚᵐᵒᵖ R_19N := inferInstanceAs (SMulCommClass ℤ ℚᵐᵒᵖ ℚ)
instance : Nontrivial R_19N := inferInstanceAs (Nontrivial ℚ)
instance : Countable R_19N := inferInstanceAs (Countable ℚ)

namespace R_19N

/-- Read a rational as an off-diagonal entry. -/
def of (q : ℚ) : R_19N := q

/-- Read an off-diagonal entry as a rational. -/
def val (n : R_19N) : ℚ := n

@[simp] theorem val_of (q : ℚ) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_19N) : of (val n) = n := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
theorem of_eq_zero_iff {q : ℚ} : of q = 0 ↔ q = 0 := Iff.rfl

end R_19N

/-- `RING_000019`: the triangular ring `[[ℤ, ℚ], [0, ℚ]]`. -/
@[implicit_reducible]
def R_19 := Triangular ℤ ℚ R_19N

instance : Ring R_19 := inferInstanceAs (Ring (Triangular ℤ ℚ R_19N))
instance : Nontrivial R_19 := inferInstanceAs (Nontrivial (Triangular ℤ ℚ R_19N))
instance : Countable R_19 := inferInstanceAs (Countable ((ℤ × ℚ) × R_19N))
instance : Infinite R_19 := inferInstanceAs (Infinite ((ℤ × ℚ) × R_19N))

namespace R_19

/-- The matrix `[[a, n], [0, b]]`, with `a : ℤ` and `b, n : ℚ`. -/
def mk (a : ℤ) (b n : ℚ) : R_19 := Triangular.mk a b (R_19N.of n)

/-- The off-diagonal entry of an element of `R_19`. -/
def entry (p : R_19) : ℚ := R_19N.val (TriBimod.val (TrivSqZeroExt.snd p))

@[simp] theorem fst_mk (a : ℤ) (b n : ℚ) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_19N) a b (R_19N.of n)

@[simp] theorem entry_mk (a : ℤ) (b n : ℚ) : (mk a b n).entry = n := by
  change R_19N.val (TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b (R_19N.of n)))) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' : ℤ} {b b' n n' : ℚ} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ℤ × ℚ) = (a', b') := by rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_19` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_19) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_19N) p

theorem exists_mk (p : R_19) : ∃ (a : ℤ) (b n : ℚ), p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`. -/
theorem mk_mul_mk (a a' : ℤ) (b b' n n' : ℚ) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') ((a : ℚ) * n' + n * b') := by
  change (Triangular.mk a b (R_19N.of n) * Triangular.mk a' b' (R_19N.of n') :
      Triangular ℤ ℚ R_19N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change (a : ℤ) • R_19N.of n' + (MulOpposite.op b' : ℚᵐᵒᵖ) • R_19N.of n
      = R_19N.of ((a : ℚ) * n' + n * b')
  change ((a : ℤ) • n' + n * b' : ℚ) = _
  rw [zsmul_eq_mul]
  rfl

theorem mk_add_mk (a a' : ℤ) (b b' n n' : ℚ) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_19N) a a' b b' (R_19N.of n) (R_19N.of n')

end R_19

/-- `R_19` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_19_not_forall_mul_comm : ¬ ∀ p q : R_19, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ℤ) (B := ℚ) (N := R_19N)

/-- The diagonal of `R_19` is semiprimitive: `J(ℤ) = J(ℚ) = 0`. -/
theorem R_19_jacobson_diag_eq_bot : Ring.jacobson (ℤ × ℚ) = ⊥ :=
  jacobson_prod_eq_bot jacobson_int_eq_bot (jacobson_eq_bot_of_divisionRing ℚ)

theorem R_19_mem_jacobson_iff {x : R_19} : x ∈ Ring.jacobson R_19 ↔ x.fst = 0 := by
  have h : x ∈ Ring.jacobson R_19 ↔ TrivSqZeroExt.fst x ∈ Ring.jacobson (ℤ × ℚ) :=
    TrivSqZeroExt.mem_jacobson_iff
  rw [h, R_19_jacobson_diag_eq_bot, Ideal.mem_bot]

/-- **DART's `SUBSET_000001` for `RING_000019`**: the Jacobson radical is `[[0, ℚ], [0, 0]]`. -/
theorem R_19_mem_jacobson_iff_mk {x : R_19} :
    x ∈ Ring.jacobson R_19 ↔ ∃ q : ℚ, x = R_19.mk 0 0 q := by
  rw [R_19_mem_jacobson_iff]
  constructor
  · intro h
    refine ⟨x.entry, ?_⟩
    conv_lhs => rw [← R_19.mk_fst_entry x]
    rw [h]
    rfl
  · rintro ⟨q, rfl⟩
    rw [R_19.fst_mk]
    rfl

theorem R_19_jacobson_ne_bot : Ring.jacobson R_19 ≠ ⊥ := by
  intro h
  have hmem : R_19.mk 0 0 1 ∈ Ring.jacobson R_19 := R_19_mem_jacobson_iff_mk.mpr ⟨1, rfl⟩
  rw [h, Ideal.mem_bot, ← R_19.mk_zero] at hmem
  simpa using R_19.mk_eq_mk_iff.mp hmem

/-- `J(R_19)` is nilpotent — it squares to zero. -/
theorem R_19_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_19) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := TriBimod ℤ ℚ R_19N)
    R_19_jacobson_diag_eq_bot

attribute [dart_ring] R_19

end DartLean
