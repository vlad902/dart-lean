module

public import DartLean.Slop.Rings.R_17.Def
public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.Algebra.Module.Rat

@[expose] public section

namespace DartLean

/-! # `RING_000020` — the right-not-left Artinian triangular ring

DART: *the triangular ring* `[[ℚ, k], [0, k]]` *where `k` is the field of constructible numbers*
(`RING_000017`, formalized as `R_17`).

Encoded with the general triangular-ring recipe of `DartLean/Slop/Triangular/TriangularRing.lean`:
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N`, with `A × B` acting on the `(A, B)`-bimodule `N`
through its two projections.  Here `A = ℚ`, `B = k = R_17` and `N = k` — a left `ℚ`-module through
`ℚ ↪ k` (`k` is a field of characteristic zero, being a subfield of `ℝ`) and a right `k`-module by
multiplication.  No type synonym is needed for the off-diagonal entry: `TriBimod ℚ k k` already
insulates the diagonal actions from `k`'s own module structures.

DART records `is_commutative = false` (`R_20_not_forall_mul_comm`), `krull_dim = 0` — not statable
here, since `ringKrullDim` needs a `CommSemiring` — composition length `∞` on the left and `3` on
the right, cardinality `ℵ₀` (`R_20_card_eq`, which uses `Cardinal.mk R_17 = ℵ₀`), and only two subsets, both of which DART itself records as *derived*
("`Logic (rings) 487/488: has Left/Right singular ideal {0} <=== ring is nonsingular on the
left/right`"), so — as for `RING_000206` — neither is restated here.
-/

noncomputable instance : CharZero R_17 := inferInstanceAs (CharZero R_17_subfield)

/-- `RING_000020`: the triangular ring `[[ℚ, k], [0, k]]`, `k` the constructible numbers. -/
@[implicit_reducible]
noncomputable def R_20 := Triangular ℚ R_17 R_17

noncomputable instance : Ring R_20 := inferInstanceAs (Ring (Triangular ℚ R_17 R_17))
instance : Nontrivial R_20 := inferInstanceAs (Nontrivial (Triangular ℚ R_17 R_17))
instance : Infinite R_20 := inferInstanceAs (Infinite ((ℚ × R_17) × R_17))

namespace R_20

/-- The matrix `[[a, n], [0, b]]`, with `a : ℚ` and `b, n : k`. -/
noncomputable def mk (a : ℚ) (b n : R_17) : R_20 := Triangular.mk a b n

/-- The off-diagonal entry of an element of `R_20`. -/
def entry (p : R_20) : R_17 := TriBimod.val (TrivSqZeroExt.snd p)

@[simp] theorem fst_mk (a : ℚ) (b n : R_17) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_17) a b n

@[simp] theorem entry_mk (a : ℚ) (b n : R_17) : (mk a b n).entry = n := by
  change TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b n)) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' : ℚ} {b b' n n' : R_17} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ℚ × R_17) = (a', b') := by rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_20` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_20) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_17) p

theorem exists_mk (p : R_20) : ∃ (a : ℚ) (b n : R_17), p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`, the left
`ℚ`-action being through `ℚ ↪ k`. -/
theorem mk_mul_mk (a a' : ℚ) (b b' n n' : R_17) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') ((a : R_17) * n' + n * b') := by
  change (Triangular.mk a b n * Triangular.mk a' b' n' : Triangular ℚ R_17 R_17) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change (a : ℚ) • n' + (MulOpposite.op b' : R_17ᵐᵒᵖ) • n = (a : R_17) * n' + n * b'
  rw [Rat.smul_def]
  rfl

theorem mk_add_mk (a a' : ℚ) (b b' n n' : R_17) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_17) a a' b b' n n'

end R_20

/-- `R_20` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_20_not_forall_mul_comm : ¬ ∀ p q : R_20, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ℚ) (B := R_17) (N := R_17)

/-- The diagonal of `R_20` is semiprimitive: `J(ℚ) = J(k) = 0`. -/
theorem R_20_jacobson_diag_eq_bot : Ring.jacobson (ℚ × R_17) = ⊥ :=
  jacobson_prod_eq_bot (jacobson_eq_bot_of_divisionRing ℚ) (jacobson_eq_bot_of_divisionRing R_17)

theorem R_20_mem_jacobson_iff {x : R_20} : x ∈ Ring.jacobson R_20 ↔ x.fst = 0 := by
  have h : x ∈ Ring.jacobson R_20 ↔ TrivSqZeroExt.fst x ∈ Ring.jacobson (ℚ × R_17) :=
    TrivSqZeroExt.mem_jacobson_iff
  rw [h, R_20_jacobson_diag_eq_bot, Ideal.mem_bot]

/-- `J(R_20) = [[0, k], [0, 0]]`. -/
theorem R_20_mem_jacobson_iff_mk {x : R_20} :
    x ∈ Ring.jacobson R_20 ↔ ∃ q : R_17, x = R_20.mk 0 0 q := by
  rw [R_20_mem_jacobson_iff]
  constructor
  · intro h
    refine ⟨x.entry, ?_⟩
    conv_lhs => rw [← R_20.mk_fst_entry x]
    rw [h]
    rfl
  · rintro ⟨q, rfl⟩
    rw [R_20.fst_mk]
    rfl

theorem R_20_jacobson_ne_bot : Ring.jacobson R_20 ≠ ⊥ := by
  intro h
  have hmem : R_20.mk 0 0 1 ∈ Ring.jacobson R_20 := R_20_mem_jacobson_iff_mk.mpr ⟨1, rfl⟩
  rw [h, Ideal.mem_bot, ← R_20.mk_zero] at hmem
  simpa using R_20.mk_eq_mk_iff.mp hmem

/-- `J(R_20)` is nilpotent — it squares to zero. -/
theorem R_20_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_20) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := TriBimod ℚ R_17 R_17)
    R_20_jacobson_diag_eq_bot

attribute [dart_ring] R_20

/-- `Ring.jacobson R_20` as a set (`R_20_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_20_jacobson_eq : (Ring.jacobson R_20 : Set R_20) = {x : R_20 | x.fst = 0} :=
  Set.ext fun _ => R_20_mem_jacobson_iff

end DartLean
