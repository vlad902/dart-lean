module

public import DartLean.Slop.Triangular.TriangularNonsingular
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Complex.Module
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

open Quaternion

/-! # `RING_000087` — Berberian's incompressible Baer ring

DART: `R = [[ℂ, ℍ], [0, ℍ]]` (`CITE_000134`).

The corner rings are `A = ℂ` and `B = ℍ` (Hamilton's quaternions over `ℝ`), and the off-diagonal
entry is `ℍ` itself, an `(ℂ, ℍ)`-bimodule: `ℍ` acts on the right by multiplication, and `ℂ` acts
on the left through the ring embedding `ℂ ↪ ℍ`, `a + b i ↦ a + b I` (`R_87emb`).

That embedding is `Complex.lift ⟨I, I² = -1⟩`, which does **not** need `ℍ` to be commutative:
`Complex.lift` only requires `[Ring A] [Algebra ℝ A]` together with a square root of `-1`, since
the real scalars it multiplies by are central.  Nothing in
`DartLean/Slop/Triangular/TriangularRing.lean`'s recipe assumes commutativity either — `Triangular A B N`
is `TrivSqZeroExt (A × B) (TriBimod A B N)` for arbitrary rings `A`, `B` — so the machinery
applies verbatim.  As always the bimodule is wrapped in a type synonym `R_87N` so that the two
actions are not installed on `ℍ` itself.

DART records `is_commutative = false` (`R_87_not_forall_mul_comm`), `krull_dim = 0` (not statable
here: `ringKrullDim` needs a `CommSemiring`), cardinality `𝔠` (`R_87_card_eq`), composition length
`4` on the left and `3` on the right (no Mathlib API), and two subsets: both singular ideals are
`{0}` (`R_87_singularIdeal_eq`, `R_87_singularIdeal_op_eq`), which is
`Triangular.isLeftNonsingular` / `..._op` for a triangular ring over two division rings.
-/

/-- The quaternion `I = ⟨0, 1, 0, 0⟩`. -/
noncomputable def R_87I : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem R_87I_sq : R_87I * R_87I = -1 := by
  change (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,-1]) = -1
  rw [QuaternionAlgebra.mk_mul_mk]
  ext <;> norm_num

/-- The embedding `ℂ ↪ ℍ`, `a + b i ↦ a + b I`. -/
noncomputable def R_87emb : ℂ →+* ℍ[ℝ] :=
  (Complex.lift ⟨R_87I, R_87I_sq⟩ : ℂ →ₐ[ℝ] ℍ[ℝ]).toRingHom

/-- The off-diagonal entry of `RING_000087`: `ℍ`, as a `(ℂ, ℍ)`-bimodule. -/
def R_87N : Type := ℍ[ℝ]

noncomputable instance : AddCommGroup R_87N := inferInstanceAs (AddCommGroup ℍ[ℝ])
noncomputable instance : Module ℍ[ℝ] R_87N := inferInstanceAs (Module ℍ[ℝ] ℍ[ℝ])
noncomputable instance : Module ℍ[ℝ]ᵐᵒᵖ R_87N := inferInstanceAs (Module ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ])
noncomputable instance : SMulCommClass ℍ[ℝ] ℍ[ℝ]ᵐᵒᵖ R_87N :=
  inferInstanceAs (SMulCommClass ℍ[ℝ] ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ])
instance : Nontrivial R_87N := inferInstanceAs (Nontrivial ℍ[ℝ])

/-- `ℂ` acts on the left through the embedding `ℂ ↪ ℍ`. -/
noncomputable instance : Module ℂ R_87N := Module.compHom R_87N R_87emb

theorem R_87N.smul_def (c : ℂ) (n : R_87N) : c • n = R_87emb c • n := rfl

noncomputable instance : SMulCommClass ℂ ℍ[ℝ]ᵐᵒᵖ R_87N where
  smul_comm c b n := by
    rw [R_87N.smul_def, R_87N.smul_def]
    exact smul_comm (R_87emb c) b n

namespace R_87N

/-- Read a quaternion as an off-diagonal entry. -/
def of (q : ℍ[ℝ]) : R_87N := q

/-- Read an off-diagonal entry as a quaternion. -/
def val (n : R_87N) : ℍ[ℝ] := n

@[simp] theorem val_of (q : ℍ[ℝ]) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_87N) : of (val n) = n := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
theorem of_eq_zero_iff {q : ℍ[ℝ]} : of q = 0 ↔ q = 0 := Iff.rfl

end R_87N

/-- `RING_000087`: Berberian's incompressible Baer ring, the triangular ring `[[ℂ, ℍ], [0, ℍ]]`. -/
@[implicit_reducible]
def R_87 := Triangular ℂ ℍ[ℝ] R_87N

noncomputable instance : Ring R_87 := inferInstanceAs (Ring (Triangular ℂ ℍ[ℝ] R_87N))
instance : Nontrivial R_87 := inferInstanceAs (Nontrivial (Triangular ℂ ℍ[ℝ] R_87N))

namespace R_87

/-- The matrix `[[a, n], [0, b]]`, with `a : ℂ` and `b, n : ℍ`. -/
noncomputable def mk (a : ℂ) (b n : ℍ[ℝ]) : R_87 := Triangular.mk a b (R_87N.of n)

/-- The off-diagonal entry of an element of `R_87`. -/
def entry (p : R_87) : ℍ[ℝ] := R_87N.val (TriBimod.val (TrivSqZeroExt.snd p))

@[simp] theorem fst_mk (a : ℂ) (b n : ℍ[ℝ]) : (mk a b n).fst = (a, b) :=
  Triangular.fst_mk (N := R_87N) a b (R_87N.of n)

@[simp] theorem entry_mk (a : ℂ) (b n : ℍ[ℝ]) : (mk a b n).entry = n := by
  change R_87N.val (TriBimod.val (TrivSqZeroExt.snd (Triangular.mk a b (R_87N.of n)))) = n
  rw [Triangular.snd_mk]
  rfl

theorem mk_eq_mk_iff {a a' : ℂ} {b b' n n' : ℍ[ℝ]} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  constructor
  · intro h
    have h1 : ((a, b) : ℂ × ℍ[ℝ]) = (a', b') := by rw [← fst_mk a b n, ← fst_mk a' b' n', h]
    have h2 : n = n' := by rw [← entry_mk a b n, ← entry_mk a' b' n', h]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every element of `R_87` is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_entry (p : R_87) : mk p.fst.1 p.fst.2 p.entry = p :=
  Triangular.mk_fst_snd (N := R_87N) p

theorem exists_mk (p : R_87) : ∃ (a : ℂ) (b n : ℍ[ℝ]), p = mk a b n :=
  ⟨_, _, _, (mk_fst_entry p).symm⟩

@[simp] theorem mk_zero : mk 0 0 0 = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk_one : mk 1 1 0 = 1 := Triangular.mk_one_one_zero

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`, the left
`ℂ`-action being multiplication in `ℍ` after the embedding `ℂ ↪ ℍ`. -/
theorem mk_mul_mk (a a' : ℂ) (b b' n n' : ℍ[ℝ]) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') (R_87emb a * n' + n * b') := by
  change (Triangular.mk a b (R_87N.of n) * Triangular.mk a' b' (R_87N.of n') :
      Triangular ℂ ℍ[ℝ] R_87N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change a • R_87N.of n' + (MulOpposite.op b' : ℍ[ℝ]ᵐᵒᵖ) • R_87N.of n
      = R_87N.of (R_87emb a * n' + n * b')
  rw [R_87N.smul_def]
  rfl

theorem mk_add_mk (a a' : ℂ) (b b' n n' : ℍ[ℝ]) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk (N := R_87N) a a' b b' (R_87N.of n) (R_87N.of n')

end R_87

/-- `R_87` is not commutative: the idempotent `[[1, 0], [0, 0]]` is not central. -/
theorem R_87_not_forall_mul_comm : ¬ ∀ p q : R_87, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

/-! ### The two singular ideals -/

/-- `R_87` is left nonsingular. -/
theorem R_87_isLeftNonsingular : IsLeftNonsingular R_87 :=
  Triangular.isLeftNonsingular (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

/-- `R_87` is right nonsingular. -/
theorem R_87_isLeftNonsingular_mop : IsLeftNonsingular R_87ᵐᵒᵖ :=
  Triangular.isLeftNonsingular_op (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

/-- The only idempotents of a division ring are `0` and `1`. -/
theorem divisionRing_isIdempotentElem_eq {K : Type*} [DivisionRing K] (a : K)
    (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  rcases eq_or_ne a 0 with h | h
  · exact Or.inl h
  · refine Or.inr (mul_left_cancel₀ h ?_)
    rw [ha.eq, mul_one]

attribute [dart_ring] R_87

end DartLean
