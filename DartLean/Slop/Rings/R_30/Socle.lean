module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Triangular.TriangularSocle

@[expose] public section

namespace DartLean

/-! # The socles of `RING_000030`

DART records two socles for `RING_000030 = [[ℤ, ℤ/(2)], [0, ℤ/(2)]]`:

* `SUBSET_000008`, the **left** socle, `[[0, ℤ/(2)], [0, 0]]` — `R_30_socle_eq` below, which
  identifies it with the Jacobson radical (they coincide for this ring);
* `SUBSET_000007`, the **right** socle, `[[0, ℤ/(2)], [0, ℤ/(2)]]` —
  `R_30_socle_op_eq`.

Per this repo's left-handed convention `socle R` is the *left* socle (the supremum of the minimal
left ideals); the right socle is `socle R_30ᵐᵒᵖ`.

**Why the left socle is `[[0, ℤ/(2)], [0, 0]]`.**  The off-diagonal ideal `[[0, ℤ/(2)], [0, 0]]`
has exactly two elements, so it is a minimal left ideal and lies in the socle.  Conversely, the
Jacobson radical annihilates the socle, which forces the `ℤ/(2)`-entry of a socle element to be
`0`; and for the remaining shape `[[a, n], [0, 0]]` with `a ≠ 0` multiplication by the central
element `2` shrinks the generated left ideal strictly (`R·(2s) ⊊ R·s`), so no such ideal is
minimal. -/

namespace R_30

/-- `[[c, m], [0, d]] * [[a, n], [0, 0]] = [[c a, c n], [0, 0]]`. -/
theorem mul_mk_zero (p : R_30) (a : ℤ) (n : ZMod 2) :
    p * mk a 0 n = mk (p.fst.1 * a) 0 ((p.fst.1 : ZMod 2) * n) := by
  conv_lhs => rw [← mk_fst_entry p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨rfl, by rw [mul_zero], by rw [mul_zero, add_zero]⟩

/-- The right `ℤ/(2)`-action on the off-diagonal entry is faithful, so an element of the socle has
zero `ℤ/(2)`-entry on the diagonal. -/
theorem fst_snd_eq_zero_of_mem_socle {s : R_30} (hs : s ∈ Ring.socle R_30) : s.fst.2 = 0 := by
  have h := Triangular.smul_eq_zero_of_mem_socle (A := ℤ) (B := ZMod 2) (N := R_30N) hs
    (R_30N.of 1)
  have h2 : (1 : ZMod 2) * s.fst.2 = 0 := h
  simpa using h2

end R_30

/-- Every minimal left ideal of `R_30` lies inside the off-diagonal ideal `[[0, ℤ/(2)], [0, 0]]`
(which is the Jacobson radical). -/
theorem R_30_atom_le_jacobson {I : Ideal R_30} (hI : IsAtom I) : I ≤ Ring.jacobson R_30 := by
  intro x hxI
  rw [R_30_mem_jacobson_iff]
  by_cases hx0 : x = 0
  · rw [hx0]; exact TrivSqZeroExt.fst_zero
  have hIsoc : I ≤ Ring.socle R_30 := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hI)
  have hb : x.fst.2 = 0 := R_30.fst_snd_eq_zero_of_mem_socle (hIsoc hxI)
  have hxeq : R_30.mk x.fst.1 0 x.entry = x := by
    conv_rhs => rw [← R_30.mk_fst_entry x]
    rw [hb]
  set a := x.fst.1 with ha
  set n := x.entry with hn
  have hA : a = 0 := by
    by_contra hA
    -- `2 x = [[2a, 0], [0, 0]]` is a nonzero member of `I`, since `2 = 0` in `ℤ/(2)`
    have ht : R_30.mk 2 0 0 * x = R_30.mk (2 * a) 0 0 := by
      conv_lhs => rw [← hxeq]
      rw [R_30.mk_mul_mk]
      refine R_30.mk_eq_mk_iff.mpr ⟨rfl, by norm_num, ?_⟩
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, mul_zero, add_zero]
    have ht0 : R_30.mk (2 * a) 0 0 ≠ 0 := by
      intro h
      rw [← R_30.mk_zero] at h
      obtain ⟨h1, -, -⟩ := R_30.mk_eq_mk_iff.mp h
      exact hA (by omega)
    have htI : R_30.mk (2 * a) 0 0 ∈ I := by
      rw [← ht]; exact Ideal.mul_mem_left I _ hxI
    have hxmem : x ∈ Ideal.span {R_30.mk (2 * a) 0 0} := by
      rw [eq_span_of_isAtom hI htI ht0]; exact hxI
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxmem
    rw [smul_eq_mul, R_30.mul_mk_zero, ← hxeq] at hr
    obtain ⟨h1, -, -⟩ := R_30.mk_eq_mk_iff.mp hr
    have hcast : (r.fst.1 * 2) * a = 1 * a := by rw [one_mul, mul_assoc]; exact h1
    have : r.fst.1 * 2 = 1 := mul_right_cancel₀ hA hcast
    omega
  exact Prod.ext hA hb

/-- The off-diagonal ideal `[[0, ℤ/(2)], [0, 0]]` — i.e. the Jacobson radical — is a minimal left
ideal: it has just two elements. -/
theorem R_30_isAtom_jacobson : IsAtom (Ring.jacobson R_30) := by
  refine ⟨R_30_jacobson_ne_bot, fun I hI => ?_⟩
  have hone : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
  refine le_antisymm (fun x hxI => ?_) bot_le
  obtain ⟨q, rfl⟩ := R_30_mem_jacobson_iff_mk.mp (hI.le hxI)
  rw [Ideal.mem_bot, ← R_30.mk_zero]
  refine R_30.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  by_contra hq
  -- if a nonzero off-diagonal entry lies in `I` then `I` is all of the radical
  refine absurd (le_antisymm hI.le fun y hy => ?_) (ne_of_lt hI)
  obtain ⟨q', rfl⟩ := R_30_mem_jacobson_iff_mk.mp hy
  by_cases hq' : q' = 0
  · rw [hq', R_30.mk_zero]
    exact Ideal.zero_mem I
  · rw [hone q' hq', ← hone q hq]
    exact hxI

/-! ### The right socle

`[[0, ℤ/(2)], [0, ℤ/(2)]]` is the sum of the two minimal right ideals `[[0, ℤ/(2)], [0, 0]]` and
`[[0, 0], [0, ℤ/(2)]]`, each with two elements.  Conversely, a minimal *right* ideal cannot
contain a matrix with nonzero `ℤ`-entry `a`: multiplying by `[[1, 0], [0, 0]]` on the right
produces `[[a, 0], [0, 0]]`, whose right ideal is `{[[a a', 0], [0, 0]] : a' ∈ ℤ} ≅ ℤ` (the
off-diagonal entry is killed because `a` and `2 a` reduce to the same class mod `2` only when the
class is `0`; concretely `2 a ≡ 0`), and multiplying once more by `2` shrinks it strictly. -/

namespace R_30

theorem fst_mul' (p q : R_30) : (p * q).fst = p.fst * q.fst :=
  Triangular.fst_mul (N := R_30N) p q

theorem fst_add' (p q : R_30) : (p + q).fst = p.fst + q.fst :=
  TrivSqZeroExt.fst_add p q

theorem op_mul_op (y z : R_30) :
    (MulOpposite.op y : R_30ᵐᵒᵖ) * MulOpposite.op z = MulOpposite.op (z * y) := rfl

theorem op_mul (z : R_30) (X : R_30ᵐᵒᵖ) :
    (MulOpposite.op z : R_30ᵐᵒᵖ) * X = MulOpposite.op (X.unop * z) := rfl

/-- `[[c, 0], [0, 0]] * [[a, n], [0, b]] = [[c a, c n], [0, 0]]`. -/
theorem mk_zero_zero_mul (c : ℤ) (p : R_30) :
    mk c 0 0 * p = mk (c * p.fst.1) 0 ((c : ZMod 2) * p.entry) := by
  conv_lhs => rw [← mk_fst_entry p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨rfl, by ring, by ring⟩

/-- `[[0, 1], [0, 0]] * [[a, n], [0, b]] = [[0, b], [0, 0]]`. -/
theorem off_one_mul (p : R_30) : mk 0 0 1 * p = mk 0 0 p.fst.2 := by
  conv_lhs => rw [← mk_fst_entry p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by push_cast; ring⟩

/-- `[[0, 0], [0, 1]] * [[a, n], [0, b]] = [[0, 0], [0, b]]`. -/
theorem diag_one_mul (p : R_30) : mk 0 1 0 * p = mk 0 p.fst.2 0 := by
  conv_lhs => rw [← mk_fst_entry p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by push_cast; ring⟩

/-- The generator `[[0, 1], [0, 0]]` of one minimal right ideal, read in `R_30ᵐᵒᵖ`. -/
def xOff : R_30ᵐᵒᵖ := MulOpposite.op (mk 0 0 1)

/-- The generator `[[0, 0], [0, 1]]` of the other, read in `R_30ᵐᵒᵖ`. -/
def xDiag : R_30ᵐᵒᵖ := MulOpposite.op (mk 0 1 0)

theorem op_mk_ne_zero_iff {a : ℤ} {b n : ZMod 2} :
    (MulOpposite.op (mk a b n) : R_30ᵐᵒᵖ) ≠ 0 ↔ ¬(a = 0 ∧ b = 0 ∧ n = 0) := by
  rw [not_iff_not, ← MulOpposite.op_zero, MulOpposite.op_inj, ← mk_zero, mk_eq_mk_iff]

theorem xOff_ne_zero : xOff ≠ 0 := op_mk_ne_zero_iff.mpr (by decide)

theorem xDiag_ne_zero : xDiag ≠ 0 := op_mk_ne_zero_iff.mpr (by decide)

theorem mem_span_xOff {Y : R_30ᵐᵒᵖ} :
    Y ∈ Ideal.span ({xOff} : Set R_30ᵐᵒᵖ) ↔ ∃ q : ZMod 2, Y = MulOpposite.op (mk 0 0 q) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : R_30, r = MulOpposite.op y := ⟨r.unop, rfl⟩
    subst hy
    exact ⟨y.fst.2, by rw [smul_eq_mul, xOff, op_mul_op, off_one_mul]⟩
  · rintro ⟨q, rfl⟩
    refine ⟨MulOpposite.op (mk 0 q 0), ?_⟩
    rw [smul_eq_mul, xOff, op_mul_op, off_one_mul, fst_mk]

theorem mem_span_xDiag {Y : R_30ᵐᵒᵖ} :
    Y ∈ Ideal.span ({xDiag} : Set R_30ᵐᵒᵖ) ↔ ∃ b : ZMod 2, Y = MulOpposite.op (mk 0 b 0) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : R_30, r = MulOpposite.op y := ⟨r.unop, rfl⟩
    subst hy
    exact ⟨y.fst.2, by rw [smul_eq_mul, xDiag, op_mul_op, diag_one_mul]⟩
  · rintro ⟨b, rfl⟩
    refine ⟨MulOpposite.op (mk 0 b 0), ?_⟩
    rw [smul_eq_mul, xDiag, op_mul_op, diag_one_mul, fst_mk]

theorem isAtom_span_xOff : IsAtom (Ideal.span ({xOff} : Set R_30ᵐᵒᵖ)) := by
  refine isAtom_span_singleton xOff_ne_zero ?_
  rintro Y hY hY0
  obtain ⟨q, rfl⟩ := mem_span_xOff.mp hY
  have hq : q = 1 := by
    revert hY0
    have : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
    intro hY0
    exact this q fun h => hY0 (by rw [h, mk_zero, MulOpposite.op_zero])
  rw [hq]
  exact Ideal.subset_span rfl

theorem isAtom_span_xDiag : IsAtom (Ideal.span ({xDiag} : Set R_30ᵐᵒᵖ)) := by
  refine isAtom_span_singleton xDiag_ne_zero ?_
  rintro Y hY hY0
  obtain ⟨b, rfl⟩ := mem_span_xDiag.mp hY
  have hb : b = 1 := by
    revert hY0
    have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    intro hY0
    exact this b fun h => hY0 (by rw [h, mk_zero, MulOpposite.op_zero])
  rw [hb]
  exact Ideal.subset_span rfl

/-- `[[0, ℤ/(2)], [0, ℤ/(2)]]` as a left ideal of `R_30ᵐᵒᵖ`, i.e. a right ideal of `R_30`. -/
def rightK : Ideal R_30ᵐᵒᵖ where
  carrier := {X | X.unop.fst.1 = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).unop.fst.1 = 0
    rw [MulOpposite.unop_add, fst_add', Prod.fst_add, hX, hY, add_zero]
  zero_mem' := by
    change (0 : R_30ᵐᵒᵖ).unop.fst.1 = 0
    rw [MulOpposite.unop_zero, TrivSqZeroExt.fst_zero]
    rfl
  smul_mem' c X hX := by
    change (c • X).unop.fst.1 = 0
    rw [smul_eq_mul, MulOpposite.unop_mul, fst_mul', Prod.fst_mul, hX, zero_mul]

@[simp] theorem mem_rightK {X : R_30ᵐᵒᵖ} : X ∈ rightK ↔ X.unop.fst.1 = 0 := Iff.rfl

end R_30

/-- A minimal **right** ideal of `R_30` has vanishing `ℤ`-entries. -/
theorem R_30_atom_op_le_rightK {I : Ideal R_30ᵐᵒᵖ} (hI : IsAtom I) : I ≤ R_30.rightK := by
  intro X hXI
  rw [R_30.mem_rightK]
  by_contra hA
  set a := X.unop.fst.1 with ha
  -- `[[a, 0], [0, 0]] = x · [[1, 0], [0, 0]]` lies in `I`
  have hy : MulOpposite.op (R_30.mk 1 0 0) * X = MulOpposite.op (R_30.mk a 0 0) := by
    rw [R_30.op_mul, R_30.mul_mk_zero]
    exact congrArg MulOpposite.op (R_30.mk_eq_mk_iff.mpr ⟨mul_one a, rfl, mul_zero _⟩)
  have hyI : MulOpposite.op (R_30.mk a 0 0) ∈ I := by
    rw [← hy]; exact Ideal.mul_mem_left I _ hXI
  have hy0 : MulOpposite.op (R_30.mk a 0 0) ≠ 0 := R_30.op_mk_ne_zero_iff.mpr (by tauto)
  -- and so does `[[2a, 0], [0, 0]]`
  have hz : MulOpposite.op (R_30.mk 2 0 0) * MulOpposite.op (R_30.mk a 0 0)
      = MulOpposite.op (R_30.mk (a * 2) 0 0) := by
    rw [R_30.op_mul_op, R_30.mk_zero_zero_mul]
    exact congrArg MulOpposite.op
      (R_30.mk_eq_mk_iff.mpr ⟨by rw [R_30.fst_mk], rfl, by rw [R_30.entry_mk, mul_zero]⟩)
  have hzI : MulOpposite.op (R_30.mk (a * 2) 0 0) ∈ I := by
    rw [← hz]; exact Ideal.mul_mem_left I _ hyI
  have hz0 : MulOpposite.op (R_30.mk (a * 2) 0 0) ≠ 0 :=
    R_30.op_mk_ne_zero_iff.mpr (by intro h; exact hA (by omega))
  -- minimality forces `[[a,0],[0,0]] ∈ [[2a,0],[0,0]] · R`
  have hmem : MulOpposite.op (R_30.mk a 0 0) ∈ Ideal.span {MulOpposite.op (R_30.mk (a * 2) 0 0)} := by
    rw [eq_span_of_isAtom hI hzI hz0]; exact hyI
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨y, hy'⟩ : ∃ y : R_30, r = MulOpposite.op y := ⟨r.unop, rfl⟩
  subst hy'
  rw [smul_eq_mul, R_30.op_mul_op, R_30.mk_zero_zero_mul, MulOpposite.op_inj] at hr
  obtain ⟨h1, -, -⟩ := R_30.mk_eq_mk_iff.mp hr
  have hmul : a * (2 * y.fst.1) = a * 1 := by rw [← mul_assoc, mul_one]; exact h1
  have h2 : 2 * y.fst.1 = 1 := mul_left_cancel₀ hA hmul
  omega

end DartLean
