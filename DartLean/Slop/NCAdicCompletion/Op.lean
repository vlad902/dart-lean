module

public import DartLean.Slop.NCAdicCompletion.Algebra

/-! # The noncommutative `I`-adic completion commutes with opposite rings

For a two-sided ideal `I` of a ring `R`, let `NCAdicCompletion.opIdeal' I` be the same set seen
as a (two-sided) ideal of `Rᵐᵒᵖ`. Then `(Iⁿ)ᵒᵖ = (Iᵒᵖ)ⁿ` (`opIdeal'_pow`), so `op` induces
isomorphisms `(R ⧸ Iⁿ)ᵐᵒᵖ ≅ Rᵐᵒᵖ ⧸ (Iᵒᵖ)ⁿ` compatible with the transition maps, and passing to
the inverse limit gives `NCAdicCompletion.opRingEquiv I :
(NCAdicCompletion I R)ᵐᵒᵖ ≃+* NCAdicCompletion (opIdeal' I) Rᵐᵒᵖ`.
-/

@[expose] public section

open MulOpposite

namespace NCAdicCompletion

variable {R : Type*} [Ring R]

/-- The two-sided version of `opIdeal`: a two-sided ideal `I` of `R`, seen as a (two-sided)
ideal of `Rᵐᵒᵖ`. The prime marks the variant, which needs `I.IsTwoSided` so that the image is
again two-sided and `opIdeal'_mul`/`opIdeal'_pow` reverse products. -/
def opIdeal' (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {z | z.unop ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' r z hz := by
    change z.unop * r.unop ∈ I
    exact Ideal.mul_mem_right _ _ hz

theorem mem_opIdeal' {I : Ideal R} [I.IsTwoSided] {z : Rᵐᵒᵖ} : z ∈ opIdeal' I ↔ z.unop ∈ I :=
  Iff.rfl

instance (I : Ideal R) [I.IsTwoSided] : (opIdeal' I).IsTwoSided :=
  ⟨fun b ha ↦ by
    change b.unop * _ ∈ I
    exact I.mul_mem_left _ ha⟩

theorem opIdeal'_mul (I K : Ideal R) [I.IsTwoSided] [K.IsTwoSided] :
    opIdeal' (I * K) = opIdeal' K * opIdeal' I := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
  · rw [← op_unop z]
    refine Submodule.mul_induction_on (C := fun x ↦ op x ∈ opIdeal' K * opIdeal' I)
      (mem_opIdeal'.mp hz) (fun i hi k hk ↦ ?_) fun x y hx hy ↦ ?_
    · rw [op_mul]
      exact Ideal.mul_mem_mul (mem_opIdeal'.mpr hk) (mem_opIdeal'.mpr hi)
    · rw [op_add]
      exact add_mem hx hy
  · rw [mem_opIdeal', unop_mul]
    exact Ideal.mul_mem_mul hb ha

theorem opIdeal'_pow (I : Ideal R) [I.IsTwoSided] (n : ℕ) : opIdeal' (I ^ n) = opIdeal' I ^ n := by
  induction n with
  | zero =>
    ext z
    change z.unop ∈ I ^ 0 ↔ _
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
    exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n ih =>
    ext z
    change z.unop ∈ I ^ (n + 1) ↔ _
    rw [Submodule.pow_succ, ← mem_opIdeal', opIdeal'_mul, ih, ← Ideal.IsTwoSided.pow_succ]

theorem opIdeal'_ne_top {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊤) : opIdeal' I ≠ ⊤ := by
  intro h
  apply hI
  rw [Ideal.eq_top_iff_one]
  have : (1 : Rᵐᵒᵖ) ∈ opIdeal' I := h ▸ Submodule.mem_top
  exact this

variable (I : Ideal R) [I.IsTwoSided]

theorem mem_pow_smul_top_iff (n : ℕ) (x : R) :
    x ∈ (I ^ n • ⊤ : Ideal R) ↔ op x ∈ (opIdeal' I ^ n • ⊤ : Ideal Rᵐᵒᵖ) := by
  rw [Ideal.smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mul_top, ← opIdeal'_pow]
  rfl

/-- The level-`n` bijection `R ⧸ Iⁿ ≃ Rᵐᵒᵖ ⧸ (Iᵒᵖ)ⁿ` induced by `op`. -/
def levelEquiv (n : ℕ) :
    R ⧸ (I ^ n • ⊤ : Ideal R) ≃ Rᵐᵒᵖ ⧸ (opIdeal' I ^ n • ⊤ : Ideal Rᵐᵒᵖ) :=
  Quotient.congr opEquiv fun a b ↦ by
    change Submodule.quotientRel _ a b ↔ Submodule.quotientRel _ (op a) (op b)
    rw [Submodule.quotientRel_def, Submodule.quotientRel_def, ← op_sub]
    exact mem_pow_smul_top_iff I n (a - b)

@[simp]
theorem levelEquiv_mk (n : ℕ) (x : R) :
    levelEquiv I n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (op x) :=
  rfl

theorem levelEquiv_mul (n : ℕ) (x y : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    levelEquiv I n (x * y) = levelEquiv I n y * levelEquiv I n x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

theorem levelEquiv_add (n : ℕ) (x y : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    levelEquiv I n (x + y) = levelEquiv I n x + levelEquiv I n y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

theorem levelEquiv_transitionMap {m n : ℕ} (hmn : m ≤ n) (x : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    levelEquiv I m (transitionMap I R hmn x) =
      transitionMap (opIdeal' I) Rᵐᵒᵖ hmn (levelEquiv I n x) := by
  induction x using Quotient.inductionOn
  rfl

theorem levelEquiv_symm_transitionMap {m n : ℕ} (hmn : m ≤ n)
    (y : Rᵐᵒᵖ ⧸ (opIdeal' I ^ n • ⊤ : Ideal Rᵐᵒᵖ)) :
    (levelEquiv I m).symm (transitionMap (opIdeal' I) Rᵐᵒᵖ hmn y) =
      transitionMap I R hmn ((levelEquiv I n).symm y) := by
  rw [Equiv.symm_apply_eq, levelEquiv_transitionMap, Equiv.apply_symm_apply]

/-- **The `I`-adic completion commutes with opposite rings**:
`(NCAdicCompletion I R)ᵐᵒᵖ ≃+* NCAdicCompletion (opIdeal' I) Rᵐᵒᵖ`, levelwise induced by `op`. -/
def opRingEquiv : (NCAdicCompletion I R)ᵐᵒᵖ ≃+* NCAdicCompletion (opIdeal' I) Rᵐᵒᵖ where
  toFun x := ⟨fun n ↦ levelEquiv I n (x.unop.val n), fun hmn ↦ by
    rw [← levelEquiv_transitionMap, x.unop.property hmn]⟩
  invFun y := op ⟨fun n ↦ (levelEquiv I n).symm (y.val n), fun hmn ↦ by
    rw [← levelEquiv_symm_transitionMap, y.property hmn]⟩
  left_inv x := by
    apply unop_injective
    ext n
    exact (levelEquiv I n).symm_apply_apply _
  right_inv y := by
    ext n
    exact (levelEquiv I n).apply_symm_apply _
  map_mul' x y := by
    ext n
    exact levelEquiv_mul I n _ _
  map_add' x y := by
    ext n
    exact levelEquiv_add I n _ _

end NCAdicCompletion
