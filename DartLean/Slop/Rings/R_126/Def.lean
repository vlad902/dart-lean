module

public import DartLean.Slop.Rings.R_66.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Maximal

@[expose] public section

namespace DartLean

/-! # `RING_000126` — the "right-not-left ACC on annihilators" triangular ring

DART: *let `S` be the first Weyl algebra over `ℚ` (`RING_000066`) and `M` a maximal right ideal of
`S`; the required ring is the triangular ring* `[[ℤ, S/M], [0, S]]`.

Two encoding choices, both standard:

* **Right ideals via the opposite ring.** Mathlib's `Ideal S` is the lattice of *left* ideals, so a
  maximal *right* ideal of `S` is taken as a maximal (left) ideal `M : Ideal Sᵐᵒᵖ`; then the
  quotient module `Sᵐᵒᵖ ⧸ M` carries a `Module Sᵐᵒᵖ` structure, which is exactly a **right**
  `S`-module structure on `S/M`, as DART's `[[ℤ, S/M], [0, S]]` requires (the `(1,2)` entry of a
  triangular ring is a left-`ℤ`, right-`S` bimodule).

* **Triangular ring via the trivial extension.** `[[A, N], [0, B]]` is the split square-zero
  extension of the diagonal `A × B` by `N`, where `A × B` acts on `N` through its two projections:
  `(a, b) • n = a • n` and `n • (a, b) = n • b`.  So
  `[[ℤ, S/M], [0, S]] = TrivSqZeroExt (ℤ × S) (S/M)` for that bimodule structure — matching
  `((a, b), n) * ((a', b'), n') = ((a a', b b'), a • n' + n • b')`, the triangular-matrix product.

`M` is a **material** parameter — DaRT introduces it via "a maximal right ideal of `S`", with `S`
itself already fully specified — collected in `R_126.Param`, and every declaration below is an
explicit function of an arbitrary `prm : R_126.Param`.  Choosing `M` is Zorn's lemma inside an
already fully-specified ring, so `R_126.Param.nonempty` produces one via `Ideal.exists_maximal`,
but nothing below unfolds that particular choice. -/

/-- The Weyl algebra read on the right: left ideals of `R_66ᵐᵒᵖ` = right ideals of `R_66`. -/
abbrev R_66op : Type := R_66ᵐᵒᵖ

/-- DaRT's free parameter for `RING_000126`: a maximal **right** ideal `M` of the first Weyl
algebra `S = R_66`, i.e. a maximal left ideal of `Sᵐᵒᵖ`. -/
structure R_126.Param where
  /-- The maximal right ideal. -/
  M : Ideal R_66op
  /-- `M` is maximal. -/
  isMaximal : M.IsMaximal

/-- Vacuity guard: an empty `Param` would make every cell about `R_126` vacuously true.  `S` is
nonzero, so a maximal ideal exists (`Ideal.exists_maximal`). -/
instance R_126.Param.nonempty : Nonempty R_126.Param :=
  ⟨{ M := (Ideal.exists_maximal R_66op).choose
     isMaximal := (Ideal.exists_maximal R_66op).choose_spec }⟩

instance R_126M_isMaximal (prm : R_126.Param) : prm.M.IsMaximal := prm.isMaximal

/-- `S/M`, the simple right `S`-module used as the off-diagonal entry. -/
abbrev R_126N (prm : R_126.Param) : Type := R_66op ⧸ prm.M

namespace R_126

/-- `ℤ × S` acts on `S/M` on the left through its first projection (i.e. just the `ℤ`-action). -/
noncomputable instance (prm : R_126.Param) : Module (ℤ × R_66) (R_126N prm) :=
  Module.compHom (R_126N prm) (RingHom.fst ℤ R_66)

theorem smul_def (prm : R_126.Param) (p : ℤ × R_66) (v : R_126N prm) : p • v = p.1 • v := rfl

/-- `ℤ × S` acts on `S/M` on the right through its second projection (the right `S`-action). -/
noncomputable instance (prm : R_126.Param) : Module (ℤ × R_66)ᵐᵒᵖ (R_126N prm) :=
  Module.compHom (R_126N prm) (RingHom.op (RingHom.snd ℤ R_66))

theorem op_smul_def (prm : R_126.Param) (p : (ℤ × R_66)ᵐᵒᵖ) (v : R_126N prm) :
    p • v = (MulOpposite.op p.unop.2 : R_66op) • v := rfl

instance (prm : R_126.Param) : SMulCommClass (ℤ × R_66) (ℤ × R_66)ᵐᵒᵖ (R_126N prm) where
  smul_comm p q v := by
    rw [smul_def, op_smul_def, op_smul_def, smul_def]
    exact (smul_comm _ _ _)

end R_126

/-- `RING_000126`: the triangular ring `[[ℤ, S/M], [0, S]]` with `S` the first Weyl algebra over
`ℚ` and `M` a maximal right ideal of `S`. -/
@[implicit_reducible]
noncomputable def R_126 (prm : R_126.Param) := TrivSqZeroExt (ℤ × R_66) (R_126N prm)

noncomputable instance (prm : R_126.Param) : Ring (R_126 prm) :=
  inferInstanceAs (Ring (TrivSqZeroExt (ℤ × R_66) (R_126N prm)))

instance (prm : R_126.Param) : Nontrivial (R_126 prm) :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt (ℤ × R_66) (R_126N prm)))

/-- The diagonal `ℤ × S` sits in `R_126` as a subring. -/
noncomputable def R_126.diag (prm : R_126.Param) : (ℤ × R_66) →+* R_126 prm :=
  TrivSqZeroExt.inlHom (ℤ × R_66) (R_126N prm)

/-- The `(1,2)`-entry embedding `S/M → R_126`. -/
noncomputable def R_126.offDiag (prm : R_126.Param) : R_126N prm →+ R_126 prm :=
  { toFun := TrivSqZeroExt.inr
    map_zero' := TrivSqZeroExt.inr_zero _
    map_add' := fun _ _ => TrivSqZeroExt.inr_add _ _ _ }

/-- The triangular product, spelled out: `[[a, n], [0, b]] * [[a', n'], [0, b']]` has diagonal
`(a a', b b')` … -/
theorem R_126.fst_mul (prm : R_126.Param) (p q : R_126 prm) : (p * q).fst = p.fst * q.fst :=
  TrivSqZeroExt.fst_mul p q

/-- … and off-diagonal entry `a · n' + n · b'` (the left action being through `ℤ`, the right action
through `S`). -/
theorem R_126.snd_mul (prm : R_126.Param) (p q : R_126 prm) :
    (p * q).snd = p.fst • q.snd + MulOpposite.op q.fst • p.snd :=
  TrivSqZeroExt.snd_mul p q

-- `R_126 prm` is noncommutative, so `ringKrullDim` (which needs `CommSemiring`) is not statable;
-- DART records `krull_dim = "(unknown)"` for this ring, and no subsets at all.

attribute [dart_ring] R_126

end DartLean
