module

public import DartLean.Slop.Rings.R_142.ProjectiveDimension

@[expose] public section

namespace DartLean

open CategoryTheory

/-! # `RING_000143` — Small's right hereditary, not-left semihereditary ring

DART: *let `A` be `R_142`.  `A` has a left ideal `L` with projective dimension `1`.  The desired
ring is the triangular ring* `R = [[A, A/L], [0, ℚ]]`.

Two encoding choices, both following `DartLean/Slop/Rings/R_126/Def.lean`:

* **The left ideal `L`.** DART asserts, without exhibiting one, that `A = R_142` has a left ideal
  of projective dimension `1`, and leaves `L` otherwise unspecified.  `L` is therefore a
  **material** parameter, collected (with its defining property) in `R_143.Param`, and every
  declaration below is an explicit function of an arbitrary `prm : R_143.Param`.  The existence
  statement is `R_142_exists_projectiveDimension_one`
  (`DartLean/Slop/Rings/R_142/ProjectiveDimension.lean`, where it belongs — it is a fact about
  `RING_000142`), proved there in `ZFC` for Kaplansky's `ℵ₁`-generated non-projective left ideal,
  using Auslander's filtration proposition in its projective-stages form
  (`hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective`,
  `DartLean/Slop/Dimension/AuslanderFiltration.lean`); it gives `R_143.Param.nonempty`, but nothing below
  depends on that particular ideal.  This mirrors `R_126`'s maximal right ideal — except that there
  the existence was Zorn's lemma, and here it is a genuine theorem of Small's paper.

* **Triangular ring via the trivial extension.**  `[[A, N], [0, B]]` is the split square-zero
  extension of the diagonal `A × B` by `N`, where `A × B` acts on `N` through its two projections:
  `(a, b) • n = a • n` and `n • (a, b) = n • b`.  So `[[A, A/L], [0, ℚ]] =
  TrivSqZeroExt (A × ℚ) (A/L)`, matching `((a, b), n) * ((a', b'), n') =
  ((a a', b b'), a • n' + n • b')`, the triangular-matrix product.  Here the right `ℚ`-action on
  `A/L` is the one coming from `A` being a `ℚ`-algebra with `ℚ` central, so it commutes with the
  left `A`-action, which is what the `SMulCommClass` instance below records. -/

/-- DaRT's free parameter for `RING_000143`: a left ideal `L` of `A = R_142` of projective
dimension `1`. -/
structure R_143.Param where
  /-- The left ideal. -/
  L : Ideal R_142
  /-- `L` has projective dimension `1`. -/
  projectiveDimension_eq : projectiveDimension (ModuleCat.of R_142 (L : Type)) = 1

/-- Vacuity guard: an empty `Param` would make every cell about `R_143` vacuously true.  Small's
input datum `R_142_exists_projectiveDimension_one` provides one. -/
instance R_143.Param.nonempty : Nonempty R_143.Param :=
  let ⟨L, hL⟩ := R_142_exists_projectiveDimension_one
  ⟨⟨L, hL⟩⟩

variable (prm : R_143.Param)

/-- `A/L`, the `(A, ℚ)`-bimodule used as the off-diagonal entry. -/
abbrev R_143N : Type := R_142 ⧸ prm.L

namespace R_143

/-- `A × ℚ` acts on `A/L` on the left through its first projection (the left `A`-action). -/
noncomputable instance : Module (R_142 × ℚ) (R_143N prm) :=
  Module.compHom (R_143N prm) (RingHom.fst R_142 ℚ)

theorem smul_def (p : R_142 × ℚ) (v : R_143N prm) : p • v = p.1 • v := rfl

/-- `ℚ` is commutative, so its right action on `A/L` is its left action read backwards. -/
noncomputable def sndOp : (R_142 × ℚ)ᵐᵒᵖ →+* ℚ where
  toFun p := p.unop.2
  map_one' := rfl
  map_mul' p q := mul_comm q.unop.2 p.unop.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `A × ℚ` acts on `A/L` on the right through its second projection (the `ℚ`-action). -/
noncomputable instance : Module (R_142 × ℚ)ᵐᵒᵖ (R_143N prm) :=
  Module.compHom (R_143N prm) sndOp

theorem op_smul_def (p : (R_142 × ℚ)ᵐᵒᵖ) (v : R_143N prm) : p • v = p.unop.2 • v := rfl

instance : SMulCommClass (R_142 × ℚ) (R_142 × ℚ)ᵐᵒᵖ (R_143N prm) where
  smul_comm p q v := by
    rw [smul_def prm, op_smul_def prm, op_smul_def prm, smul_def prm]
    exact smul_comm _ _ _

end R_143

/-- `RING_000143`: the triangular ring `[[A, A/L], [0, ℚ]]` with `A = R_142` and `L` a left ideal
of `A` of projective dimension `1`. -/
@[implicit_reducible]
noncomputable def R_143 := TrivSqZeroExt (R_142 × ℚ) (R_143N prm)

noncomputable instance : Ring (R_143 prm) :=
  inferInstanceAs (Ring (TrivSqZeroExt (R_142 × ℚ) (R_143N prm)))

instance : Nontrivial (R_143 prm) :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt (R_142 × ℚ) (R_143N prm)))

/-- The diagonal `A × ℚ` sits in `R_143` as a subring. -/
noncomputable def R_143.diag : (R_142 × ℚ) →+* R_143 prm :=
  TrivSqZeroExt.inlHom (R_142 × ℚ) (R_143N prm)

/-- The `(1,2)`-entry embedding `A/L → R_143`. -/
noncomputable def R_143.offDiag : R_143N prm →+ R_143 prm where
  toFun := TrivSqZeroExt.inr
  map_zero' := TrivSqZeroExt.inr_zero _
  map_add' _ _ := TrivSqZeroExt.inr_add _ _ _

/-- The triangular product, spelled out: `[[a, n], [0, b]] * [[a', n'], [0, b']]` has diagonal
`(a a', b b')` … -/
theorem R_143.fst_mul (p q : R_143 prm) : (p * q).fst = p.fst * q.fst :=
  TrivSqZeroExt.fst_mul p q

/-- … and off-diagonal entry `a · n' + n · b'`. -/
theorem R_143.snd_mul (p q : R_143 prm) :
    (p * q).snd = p.fst • q.snd + MulOpposite.op q.fst • p.snd :=
  TrivSqZeroExt.snd_mul p q

attribute [dart_ring] R_143

end DartLean
