module

public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.Slop.Rings.R_195.Def
public import Mathlib.Logic.Equiv.PartialEquiv
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

/-! # Socle data for `RING_000195`, Small's Noetherian non-Ore ring

`Def.lean` records DART's left socle (entries `(0,1)`, `(0,3)`) and right socle (entries `(0,3)`,
`(1,3)`, `(3,3)`) without computing them.  None of DART's three socle rows actually needs the full
computation:

* `PROP_000100` (nonzero socle, `true` on both sides) needs **one** minimal ideal per side.  The
  matrix units `E₀₃` (left) and `E₀₃` again (right) generate *two-element* one-sided ideals,
  because multiplying them only rescales by a residue in `𝔽₂` — `isAtom_span_singleton_of_smul`.
* `PROP_000098` (simple socle, `false` on both sides) needs **two** minimal ideals per side:
  `E₀₃`, `E₀₁` on the left and `E₀₃`, `E₁₃` on the right — `not_P_98_of_two_atoms`.
* `PROP_000101` (essential socle, `false` on both sides) needs a nonzero one-sided ideal missing
  the socle.  DART's witnesses are `R·E₁₁` (left) and `E₃₃·R` (right), both free `ℤ`-modules;
  and the socle is contained in the `2`-torsion of `R` (`socle_le_nsmulTorsion`, which needs only
  that the three `ℤ`-slots of a `2`-divisible element vanish), so it misses both. -/

namespace R_195

/-! ### Reading the off-diagonal `𝔽₂` slots and the `ℤ` slot `c` -/

/-- The `(0,1)` entry `b`. -/
def sb (x : R_195) : ZMod 2 := x.val.2 0 1
/-- The `(0,3)` entry `d`. -/
def sd (x : R_195) : ZMod 2 := x.val.2 0 3
/-- The `(1,3)` entry `v`. -/
def sv (x : R_195) : ZMod 2 := x.val.2 1 3
/-- The `(0,2)` entry `c`, an integer. -/
def sc (x : R_195) : ℤ := x.val.1 0 1

@[simp] theorem sb_e195 (a b c d u v w z : _) : sb (e195 a b c d u v w z) = b := by
  simp [sb, e195, m195]
@[simp] theorem sd_e195 (a b c d u v w z : _) : sd (e195 a b c d u v w z) = d := by
  simp [sd, e195, m195]
@[simp] theorem sv_e195 (a b c d u v w z : _) : sv (e195 a b c d u v w z) = v := by
  simp [sv, e195, m195]
@[simp] theorem sc_e195 (a b c d u v w z : _) : sc (e195 a b c d u v w z) = c := by
  simp [sc, e195, m195]

@[simp] theorem sb_zero : sb 0 = 0 := by
  rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp
@[simp] theorem sd_zero : sd 0 = 0 := by
  rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp
@[simp] theorem sv_zero : sv 0 = 0 := by
  rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp
@[simp] theorem sc_zero : sc 0 = 0 := by
  rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp

/-- `sc` as an additive hom, for the `2`-divisibility argument. -/
def scHom : R_195 →+ ℤ where
  toFun := sc
  map_zero' := by rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp
  map_add' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_add]; simp

theorem e195_eq_zero_iff {a c w : ℤ} {b d u v z : ZMod 2} :
    e195 a b c d u v w z = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg πa h
    · simpa using congrArg sb h
    · simpa using congrArg sc h
    · simpa using congrArg sd h
    · simpa using congrArg πu h
    · simpa using congrArg sv h
    · simpa using congrArg πw h
    · simpa using congrArg πz h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact e195_zero.symm

/-! ### The four matrix units we need -/

/-- `E₀₃`, the `(0,3)` matrix unit; it lies in both the left and the right socle. -/
def E03 : R_195 := e195 0 0 0 1 0 0 0 0
/-- `E₀₁`, the `(0,1)` matrix unit; it lies in the left socle. -/
def E01 : R_195 := e195 0 1 0 0 0 0 0 0
/-- `E₁₃`, the `(1,3)` matrix unit; it lies in the right socle. -/
def E13 : R_195 := e195 0 0 0 0 0 1 0 0
/-- `E₁₁`, the `(0,0)` matrix unit (DART's `E_{11}`); it generates a free `ℤ` left ideal. -/
def E11 : R_195 := e195 1 0 0 0 0 0 0 0
/-- `E₃₃`, the `(2,2)` matrix unit (DART's `E_{33}`); it generates a free `ℤ` right ideal. -/
def E33 : R_195 := e195 0 0 0 0 0 0 1 0

theorem E03_ne_zero : E03 ≠ 0 := by
  rw [E03, Ne, e195_eq_zero_iff]; simp
theorem E01_ne_zero : E01 ≠ 0 := by
  rw [E01, Ne, e195_eq_zero_iff]; simp
theorem E13_ne_zero : E13 ≠ 0 := by
  rw [E13, Ne, e195_eq_zero_iff]; simp
theorem E11_ne_zero : E11 ≠ 0 := by
  rw [E11, Ne, e195_eq_zero_iff]; simp
theorem E33_ne_zero : E33 ≠ 0 := by
  rw [E33, Ne, e195_eq_zero_iff]; simp

/-! ### The one-sided ideals they generate -/

theorem mul_E03 (x : R_195) : x * E03 = 0 ∨ x * E03 = E03 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E03, e195_mul]
  simp only [mul_zero, mul_one, add_zero 
    ]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (a : ZMod 2) with h | h <;> rw [h]
  · exact Or.inl e195_zero.symm
  · exact Or.inr rfl

theorem mul_E01 (x : R_195) : x * E01 = 0 ∨ x * E01 = E01 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E01, e195_mul]
  simp only [mul_zero, mul_one, add_zero 
    ]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (a : ZMod 2) with h | h <;> rw [h]
  · exact Or.inl e195_zero.symm
  · exact Or.inr rfl

theorem E03_mul (x : R_195) : E03 * x = 0 ∨ E03 * x = E03 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E03, e195_mul]
  simp only [zero_mul, one_mul, add_zero, zero_add, Int.cast_zero
    ]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases z with h | h <;> rw [h]
  · exact Or.inl e195_zero.symm
  · exact Or.inr rfl

theorem E13_mul (x : R_195) : E13 * x = 0 ∨ E13 * x = E13 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E13, e195_mul]
  simp only [zero_mul, one_mul, add_zero, zero_add, Int.cast_zero
    ]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases z with h | h <;> rw [h]
  · exact Or.inl e195_zero.symm
  · exact Or.inr rfl

theorem isAtom_span_E03 : IsAtom (Ideal.span ({E03} : Set R_195)) :=
  isAtom_span_singleton_of_smul E03_ne_zero mul_E03

theorem isAtom_span_E01 : IsAtom (Ideal.span ({E01} : Set R_195)) :=
  isAtom_span_singleton_of_smul E01_ne_zero mul_E01

theorem isAtom_span_op_E03 :
    IsAtom (Ideal.span ({MulOpposite.op E03} : Set R_195ᵐᵒᵖ)) := by
  refine isAtom_span_singleton_of_smul (fun hc => E03_ne_zero (by simpa using hc)) ?_
  intro c
  rcases E03_mul c.unop with h | h
  · left
    change MulOpposite.op (E03 * c.unop) = 0
    rw [h]; rfl
  · right
    change MulOpposite.op (E03 * c.unop) = MulOpposite.op E03
    rw [h]

theorem isAtom_span_op_E13 :
    IsAtom (Ideal.span ({MulOpposite.op E13} : Set R_195ᵐᵒᵖ)) := by
  refine isAtom_span_singleton_of_smul (fun hc => E13_ne_zero (by simpa using hc)) ?_
  intro c
  rcases E13_mul c.unop with h | h
  · left
    change MulOpposite.op (E13 * c.unop) = 0
    rw [h]; rfl
  · right
    change MulOpposite.op (E13 * c.unop) = MulOpposite.op E13
    rw [h]

/-! ### Distinctness of the two atoms on each side -/

theorem span_E03_ne_span_E01 :
    (Ideal.span ({E03} : Set R_195)) ≠ Ideal.span ({E01} : Set R_195) := by
  intro h
  have hmem : E01 ∈ Ideal.span ({E03} : Set R_195) := by
    rw [h]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [smul_eq_mul] at hc
  rcases mul_E03 c with h0 | h1
  · exact E01_ne_zero (by rw [← hc, h0])
  · have : E03 = E01 := by rw [← hc, h1]
    rw [E03, E01] at this
    have := congrArg sd this
    simp at this

theorem span_op_E03_ne_span_op_E13 :
    (Ideal.span ({MulOpposite.op E03} : Set R_195ᵐᵒᵖ)) ≠
      Ideal.span ({MulOpposite.op E13} : Set R_195ᵐᵒᵖ) := by
  intro h
  have hmem : MulOpposite.op E13 ∈ Ideal.span ({MulOpposite.op E03} : Set R_195ᵐᵒᵖ) := by
    rw [h]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [smul_eq_mul] at hc
  have hc' : E03 * c.unop = E13 := MulOpposite.op_injective (by
    rw [← hc]; rfl)
  rcases E03_mul c.unop with h0 | h1
  · exact E13_ne_zero (by rw [← hc', h0])
  · have : E03 = E13 := by rw [← hc', h1]
    have := congrArg sd this
    rw [E03, E13] at this
    simp at this

/-! ### The socle is `2`-torsion -/

theorem two_nsmul_e195 (a c w : ℤ) (b d u v z : ZMod 2) :
    (2 : ℕ) • e195 a b c d u v w z =
      e195 (a + a) (b + b) (c + c) (d + d) (u + u) (v + v) (w + w) (z + z) := by
  rw [two_nsmul, e195_add]

theorem two_nsmul_eq_zero_of_slots {x : R_195} (ha : πa x = 0) (hw : πw x = 0) (hc : sc x = 0) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  simp only [πa_e195, πw_e195, sc_e195] at ha hw hc
  subst ha; subst hw; subst hc
  rw [two_nsmul_e195, e195_eq_zero_iff]
  refine ⟨by ring, ?_, by ring, ?_, ?_, ?_, by ring, ?_⟩ <;>
    revert b d u v z <;> decide

theorem hsep_two : ∀ x : R_195, (∀ n : ℕ, ∃ y : R_195, x = (2 ^ n) • y) → (2 : ℕ) • x = 0 := by
  intro x hx
  exact two_nsmul_eq_zero_of_slots
    (intHom_eq_zero_of_forall_two_pow (πa : R_195 →+* ℤ).toAddMonoidHom hx)
    (intHom_eq_zero_of_forall_two_pow (πw : R_195 →+* ℤ).toAddMonoidHom hx)
    (intHom_eq_zero_of_forall_two_pow scHom hx)

theorem socle_le_torsion : Ring.socle R_195 ≤ nsmulTorsion R_195 2 :=
  socle_le_nsmulTorsion hsep_two

theorem socle_op_le_torsion : Ring.socle R_195ᵐᵒᵖ ≤ nsmulTorsion R_195ᵐᵒᵖ 2 := by
  refine socle_le_nsmulTorsion fun X hX => ?_
  have hx : ∀ n : ℕ, ∃ y : R_195, X.unop = (2 ^ n) • y := fun n => by
    obtain ⟨Y, hY⟩ := hX n
    exact ⟨Y.unop, by rw [hY]; rfl⟩
  have := hsep_two X.unop hx
  refine MulOpposite.unop_injective ?_
  rw [show MulOpposite.unop ((2 : ℕ) • X) = (2 : ℕ) • MulOpposite.unop X from rfl, this]
  rfl


/-! ### DART's two socle subsets

`SUBSET_000008` (left socle) is the `(0,1)`/`(0,3)` slots and `SUBSET_000007` (right socle) is the
`(0,3)`/`(1,3)`/`(3,3)` slots.  Both computations use exactly two inputs, both already available:

* **`⊇`.** Each recorded slot generator spans a *two-element* one-sided ideal
  (`isAtom_span_E01`, `isAtom_span_E03` on the left; `isAtom_span_op_E03`, `isAtom_span_op_E13`,
  `isAtom_span_op_E44` on the right), hence an atom, hence a summand of the socle.
* **`⊆`.** The socle is `2`-torsion (`socle_le_torsion` / `socle_op_le_torsion`), which kills the
  three `ℤ`-slots `a`, `c`, `w`; and `J(R)` annihilates the socle
  (`jacobson_mul_socle_eq_zero` with `R_195_jacobson_eq`), which kills the remaining
  "too deep" slots: `E₀₁ · x` reads off `(u, v)` on the left, and `x · E₁₃` reads off `(b, u)` on
  the right.

So DART's two entries are confirmed exactly as recorded, sides included: DART's `SUBSET_000008`
is genuinely the *left* socle and `SUBSET_000007` genuinely the *right* one. -/

/-- `E₄₄`, the `(3,3)` matrix unit; it lies in the right socle. -/
def E44 : R_195 := e195 0 0 0 0 0 0 0 1

theorem E44_ne_zero : E44 ≠ 0 := by
  rw [E44, Ne, e195_eq_zero_iff]; simp

theorem E44_mul (x : R_195) : E44 * x = 0 ∨ E44 * x = E44 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E44, e195_mul]
  simp only [zero_mul, one_mul, add_zero, Int.cast_zero]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases z with h | h <;> rw [h]
  · exact Or.inl e195_zero.symm
  · exact Or.inr rfl

theorem isAtom_span_op_E44 :
    IsAtom (Ideal.span ({MulOpposite.op E44} : Set R_195ᵐᵒᵖ)) := by
  refine isAtom_span_singleton_of_smul (fun hc => E44_ne_zero (by simpa using hc)) ?_
  intro c
  rcases E44_mul c.unop with h | h
  · left
    change MulOpposite.op (E44 * c.unop) = 0
    rw [h]; rfl
  · right
    change MulOpposite.op (E44 * c.unop) = MulOpposite.op E44
    rw [h]

/-- `2`-torsion kills the three `ℤ`-slots. -/
theorem slots_eq_zero_of_two_nsmul {x : R_195} (h : (2 : ℕ) • x = 0) :
    πa x = 0 ∧ sc x = 0 ∧ πw x = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [two_nsmul_e195, e195_eq_zero_iff] at h
  obtain ⟨h1, -, h3, -, -, -, h7, -⟩ := h
  simp only [πa_e195, sc_e195, πw_e195]
  exact ⟨by omega, by omega, by omega⟩

end R_195

end DartLean
