module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000029` — Osofsky's `32`-element ring

DART: *let `A = ℤ/(4)` and `B = (2)/(4)` be that ideal in `A`.  `R` is the triangular ring*
`[[A, B], [0, A]]`.

So both corners are `A = ℤ/(4)` and the off-diagonal entry is the **ideal** `(2) ⊆ ℤ/(4)`, viewed
as an `(A, A)`-bimodule by multiplication.  That bimodule is `ℤ/(2)` with `ℤ/(4)` acting on both
sides through reduction mod `2`: the ideal `(2) = {0, 2} ⊆ ℤ/(4)` is `ℤ/(2)` as an abelian group
via `2k ↦ k`, and `a · (2k) = 2(ak)` corresponds to multiplication by `a mod 2`.  So this file
takes `N = ℤ/(2)` with the two `ZMod.castHom` actions, wrapped in the type synonym `R_29N` per the
recipe of `DartLean/Slop/Triangular/TriangularRing.lean`.

Cardinality is then `|A| · |A| · |B| = 4 · 4 · 2 = 32` (`R_29_fintypeCard_eq`), DART's recorded value.
DART also records `is_commutative = false` (`R_29_not_forall_mul_comm`), `krull_dim = 0` — not
statable here, since `ringKrullDim` needs a `CommSemiring` — composition length `5`, and *no*
subsets at all.
-/

/-- Reduction `ℤ/(4) → ℤ/(2)`; the action of `A = ℤ/(4)` on the ideal `B = (2)/(4) ≅ ℤ/(2)`
factors through it. -/
def R_29cast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- The off-diagonal entry of `RING_000029`: the ideal `(2)/(4) ≅ ℤ/(2)` of `ℤ/(4)`, as a
`(ℤ/(4), ℤ/(4))`-bimodule. -/
def R_29N : Type := ZMod 2

instance : AddCommGroup R_29N := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Nontrivial R_29N := inferInstanceAs (Nontrivial (ZMod 2))
instance : Fintype R_29N := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq R_29N := inferInstanceAs (DecidableEq (ZMod 2))

instance : Module (ZMod 2) R_29N := inferInstanceAs (Module (ZMod 2) (ZMod 2))
instance : Module (ZMod 2)ᵐᵒᵖ R_29N := inferInstanceAs (Module (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : SMulCommClass (ZMod 2) (ZMod 2)ᵐᵒᵖ R_29N :=
  inferInstanceAs (SMulCommClass (ZMod 2) (ZMod 2)ᵐᵒᵖ (ZMod 2))
instance : IsCentralScalar (ZMod 2) R_29N :=
  inferInstanceAs (IsCentralScalar (ZMod 2) (ZMod 2))

/-- `ℤ/(4)` acts on the left through reduction mod `2`. -/
instance : Module (ZMod 4) R_29N := Module.compHom R_29N R_29cast

/-- `ℤ/(4)` acts on the right through reduction mod `2`. -/
instance : Module (ZMod 4)ᵐᵒᵖ R_29N := Module.compHom R_29N (RingHom.op R_29cast)

theorem R_29N.smul_def (a : ZMod 4) (n : R_29N) : a • n = R_29cast a • n := rfl

theorem R_29N.op_smul_def (a : (ZMod 4)ᵐᵒᵖ) (n : R_29N) :
    a • n = (MulOpposite.op (R_29cast a.unop) : (ZMod 2)ᵐᵒᵖ) • n := rfl

instance : SMulCommClass (ZMod 4) (ZMod 4)ᵐᵒᵖ R_29N where
  smul_comm a b n := by
    rw [R_29N.smul_def, R_29N.op_smul_def, R_29N.op_smul_def, R_29N.smul_def]
    exact smul_comm _ _ _

namespace R_29N

/-- Read an element of `ℤ/(2)` as an off-diagonal entry. -/
def of (q : ZMod 2) : R_29N := q

/-- Read an off-diagonal entry as an element of `ℤ/(2)`. -/
def val (n : R_29N) : ZMod 2 := n

@[simp] theorem val_of (q : ZMod 2) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_29N) : of (val n) = n := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
theorem of_eq_zero_iff {q : ZMod 2} : of q = 0 ↔ q = 0 := Iff.rfl

end R_29N

/-- `RING_000029`: Osofsky's `32`-element ring, the triangular ring `[[ℤ/(4), (2)], [0, ℤ/(4)]]`. -/
@[implicit_reducible]
def R_29 := Triangular (ZMod 4) (ZMod 4) R_29N

instance : Ring R_29 := inferInstanceAs (Ring (Triangular (ZMod 4) (ZMod 4) R_29N))
instance : Nontrivial R_29 :=
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  inferInstanceAs (Nontrivial (Triangular (ZMod 4) (ZMod 4) R_29N))
instance : Fintype R_29 := inferInstanceAs (Fintype ((ZMod 4 × ZMod 4) × R_29N))
instance : DecidableEq R_29 := inferInstanceAs (DecidableEq ((ZMod 4 × ZMod 4) × R_29N))

namespace R_29

/-- The matrix `[[a, n], [0, b]]`, with `a, b : ℤ/(4)` and `n : (2)/(4) ≅ ℤ/(2)`. -/
def mk (a b : ZMod 4) (n : ZMod 2) : R_29 := Triangular.mk a b (R_29N.of n)

/-- The off-diagonal entry of an element of `R_29`. -/
def entry (p : R_29) : ZMod 2 := R_29N.val (TriBimod.val (TrivSqZeroExt.snd p))

@[simp] theorem fst_mk (a b : ZMod 4) (n : ZMod 2) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_29N) a b (R_29N.of n)

@[simp] theorem entry_mk (a b : ZMod 4) (n : ZMod 2) : (mk a b n).entry = n := by
  change R_29N.val (TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b (R_29N.of n)))) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' b b' : ZMod 4} {n n' : ZMod 2} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ZMod 4 × ZMod 4) = (a', b') := by rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_29` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_29) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_29N) p

theorem exists_mk (p : R_29) : ∃ (a b : ZMod 4) (n : ZMod 2), p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`, both actions being
reduction mod `2`. -/
theorem mk_mul_mk (a a' b b' : ZMod 4) (n n' : ZMod 2) :
    mk a b n * mk a' b' n' =
      mk (a * a') (b * b') (R_29cast a * n' + n * R_29cast b') := by
  change (Triangular.mk a b (R_29N.of n) * Triangular.mk a' b' (R_29N.of n') :
      Triangular (ZMod 4) (ZMod 4) R_29N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change a • R_29N.of n' + (MulOpposite.op b' : (ZMod 4)ᵐᵒᵖ) • R_29N.of n
      = R_29N.of (R_29cast a * n' + n * R_29cast b')
  rw [R_29N.smul_def, R_29N.op_smul_def]
  rfl

theorem mk_add_mk (a a' b b' : ZMod 4) (n n' : ZMod 2) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_29N) a a' b b' (R_29N.of n) (R_29N.of n')

end R_29

/-- `R_29` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_29_not_forall_mul_comm : ¬ ∀ p q : R_29, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ZMod 4) (B := ZMod 4) (N := R_29N)

/-- The only idempotents of `ℤ/(4)` are `0` and `1`. -/
theorem zmod_four_isIdempotentElem_eq (a : ZMod 4) (h : IsIdempotentElem a) : a = 0 ∨ a = 1 :=
  have hdec : ∀ x : ZMod 4, x * x = x → x = 0 ∨ x = 1 := by decide
  hdec a h

attribute [dart_ring] R_29

end DartLean
