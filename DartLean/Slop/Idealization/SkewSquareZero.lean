module

public import Mathlib.Algebra.Group.Units.Opposite

public import DartLean.Slop.OreExtension.SkewPolynomialConstantCoeff
public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.OreExtension.SkewPolynomialMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

open Finset Multiplicative

namespace DartLean

namespace SkewSquareZero

/-! # `k[x; φ]/(x²)` and its opposite

DaRT's `RING_000110` is `k[x; σ]/(x²)` and its `RING_000040` is `k × k` with
`(x, y)(x', y') = (xx', s(x)y' + yx')`.  Writing the first one out,
`(a + bx)(c + dx) = ac + (ad + bσ(c))x`, and reversing the product gives
`(ac, σ(a)d + bc)` — which is the second one.  **The two entries are the same construction, up to
`ᵐᵒᵖ`.**

This file proves that, for an arbitrary coefficient ring: `Dual R = R ⊕ R` with
`(a, b)(c, d) = (ac, φ(a)d + bc)` (`pair_mul`), and

  `SkewSquareZero.equivOpDual : (R[x; φ] ⧸ (x²)) ≃+* (Dual R)ᵐᵒᵖ`.

The content is `exists_mul_X_sq`: a skew polynomial whose constant and linear coefficients vanish
is `g·x²`, with `g` read off by shifting the coefficients down by two.  Everything else is the
first isomorphism theorem applied to `f ↦ (f₀, f₁)`.

**Both DaRT rings should be attacked through this.**  A property of one transfers to the other
*only* when it is proved for an arbitrary admissible `(k, σ)`: `R_110` and `R_40` each take an
independent parameter, of a different `Param` type, so a fact proved for an arbitrary
`prm : R_110.Param` does not transfer to `R_40` at some `prm' : R_40.Param` — they are unrelated
arguments.  So state Phase-2 lemmas about `SkewPolynomial R ⧸ sqIdeal R` or about `Dual R`, not
about the two `R_<n>`s, and specialize at the end. -/

variable {R : Type*} [CommRing R] [MulSemiringAction (Multiplicative ℕ) R]

/-- `R` as an `R`-bimodule: the **left** action is twisted by `φ`, the right action is ordinary.
A type synonym for `R`, so that the twisted left action cannot be confused with `R`'s action on
itself. -/
def Twist (R : Type*) [CommRing R] [MulSemiringAction (Multiplicative ℕ) R] : Type _ := R

namespace Twist

/-- The element of `Twist R` with underlying coefficient `a`. -/
def mk (a : R) : Twist R := a

/-- The underlying coefficient. -/
def val (m : Twist R) : R := m

@[simp] theorem val_mk (a : R) : (mk a).val = a := rfl
@[simp] theorem mk_val (m : Twist R) : mk m.val = m := rfl

end Twist

instance : AddCommGroup (Twist R) := inferInstanceAs (AddCommGroup R)

instance : Module R (Twist R) :=
  letI : Module R (Twist R) := inferInstanceAs (Module R R)
  Module.compHom (Twist R) (SkewPolynomial.φ (R := R))

instance : Module Rᵐᵒᵖ (Twist R) := inferInstanceAs (Module Rᵐᵒᵖ R)

theorem Twist.smul_def (a : R) (m : Twist R) :
    a • m = Twist.mk (SkewPolynomial.φ a * m.val) := rfl

theorem Twist.op_smul_def (c : Rᵐᵒᵖ) (m : Twist R) : c • m = Twist.mk (m.val * c.unop) := rfl

instance : SMulCommClass R Rᵐᵒᵖ (Twist R) where
  smul_comm a c m := by
    rw [Twist.op_smul_def, Twist.smul_def, Twist.smul_def, Twist.op_smul_def]
    simp only [Twist.val_mk]
    exact congrArg Twist.mk (mul_assoc _ _ _).symm

/-- `R ⊕ R` with `(a, b)(c, d) = (ac, φ(a)d + bc)`. -/
abbrev Dual (R : Type*) [CommRing R] [MulSemiringAction (Multiplicative ℕ) R] : Type _ :=
  TrivSqZeroExt R (Twist R)

/-- The element `(a, b)` of `Dual R`. -/
def pair (a b : R) : Dual R := (a, Twist.mk b)

@[simp] theorem fst_pair (a b : R) : TrivSqZeroExt.fst (pair a b) = a := rfl
@[simp] theorem snd_val_pair (a b : R) : (TrivSqZeroExt.snd (pair a b)).val = b := rfl

theorem pair_mul (a b c d : R) :
    pair a b * pair c d = pair (a * c) (SkewPolynomial.φ a * d + b * c) := rfl

@[simp] theorem pair_one : pair (1 : R) 0 = 1 := rfl

theorem pair_eq_zero_iff {a b : R} : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [TrivSqZeroExt.ext_iff]
  exact Iff.rfl

/-- **`#(Dual R) = ℵ₀` for `R` countably infinite.**  `Dual R = R × Twist R` on the nose and
`Twist R` is a type synonym for `R`, so this is just `ℵ₀ * ℵ₀ = ℵ₀`.  Shared by `RING_000038`,
`RING_000040` and `RING_000110`, which all reduce to `Dual` via `equivOpDual`. -/
theorem card_dual_eq_aleph0 [Countable R] [Infinite R] :
    Cardinal.mk (Dual R) = Cardinal.aleph0 := by
  have h : Cardinal.mk (Dual R) = Cardinal.mk R * Cardinal.mk R := by
    rw [show (Dual R : Type _) = (R × Twist R) from rfl, Cardinal.mk_prod]
    simp [Twist]
  rw [h, Cardinal.mk_eq_aleph0 R, Cardinal.aleph0_mul_aleph0]

theorem op_pair_one : MulOpposite.op (pair (1 : R) 0) = 1 := rfl

theorem op_pair_zero : MulOpposite.op (pair (0 : R) 0) = 0 := rfl

theorem op_pair_add (a b c d : R) :
    MulOpposite.op (pair (a + c) (b + d))
      = MulOpposite.op (pair a b) + MulOpposite.op (pair c d) := rfl

theorem op_pair_mul (a b c d : R) :
    MulOpposite.op (pair (a * c) (SkewPolynomial.φ a * d + b * c))
      = MulOpposite.op (pair c d) * MulOpposite.op (pair a b) := by
  rw [← pair_mul, ← MulOpposite.op_mul]

/-! ### The left ideal lattice of `Dual R`

`Dual R` is a left `R`-module through `TrivSqZeroExt.inl` (`smul_eq_inl_mul`), and its left ideals
are `R`-submodules for that action, so the chain conditions can be read off the `R`-module
structure. -/

theorem smul_eq_inl_mul (a : R) (z : Dual R) : a • z = TrivSqZeroExt.inl a * z :=
  (TrivSqZeroExt.inl_mul_eq_smul a z).symm

instance : IsScalarTower R (Dual R) (Dual R) where
  smul_assoc a z w := by
    simp only [smul_eq_mul, smul_eq_inl_mul, mul_assoc]

/-- Every element of `Dual R` is a `pair`. -/
theorem pair_fst_snd (z : Dual R) : pair (TrivSqZeroExt.fst z) (TrivSqZeroExt.snd z).val = z := rfl

/-- The left ideal `0 ⊕ V` of `Dual R` attached to an `R`-submodule `V` of `Twist R`.  Over a
field these, together with `⊤`, are *all* the left ideals, which is what
`isArtinianRing_dual_iff` and `not_dual_ideal_total` exploit. -/
def subIdeal (V : Submodule R (Twist R)) : Ideal (Dual R) where
  carrier := {z | TrivSqZeroExt.fst z = 0 ∧ TrivSqZeroExt.snd z ∈ V}
  zero_mem' := ⟨rfl, V.zero_mem⟩
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨by rw [TrivSqZeroExt.fst_add, hz, hw, add_zero], V.add_mem hz' hw'⟩
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, TrivSqZeroExt.fst_mul, hz, mul_zero]
    · rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hz]
      exact V.add_mem (V.smul_mem _ hz') (by simp)

@[simp] theorem mem_subIdeal {V : Submodule R (Twist R)} {z : Dual R} :
    z ∈ subIdeal V ↔ TrivSqZeroExt.fst z = 0 ∧ TrivSqZeroExt.snd z ∈ V := Iff.rfl

theorem subIdeal_le_subIdeal {V W : Submodule R (Twist R)} :
    subIdeal V ≤ subIdeal W ↔ V ≤ W := by
  constructor
  · intro h m hm
    exact (h (show TrivSqZeroExt.inr m ∈ subIdeal V from ⟨rfl, hm⟩)).2
  · rintro h z ⟨hz, hz'⟩
    exact ⟨hz, h hz'⟩

/-- The `R`-submodules of `Twist R` sit inside the left ideals of `Dual R` as an order
embedding; the only left ideal left over is `⊤`. -/
def subIdealEmb : Submodule R (Twist R) ↪o Ideal (Dual R) :=
  OrderEmbedding.ofMapLEIff subIdeal fun _ _ => subIdeal_le_subIdeal

/-! ### `Dual R`'s units, and the left ideals of `(Dual R)ᵐᵒᵖ` -/

/-- `op (a, b)`, an element of the opposite ring `(Dual R)ᵐᵒᵖ ≅ R[x; φ]/(x²)`. -/
def opair (a b : R) : (Dual R)ᵐᵒᵖ := MulOpposite.op (pair a b)

@[simp] theorem unop_opair (a b : R) : (opair a b).unop = pair a b := rfl

theorem opair_mul (a b c d : R) :
    opair a b * opair c d = opair (c * a) (SkewPolynomial.φ c * b + d * a) := by
  rw [opair, opair, opair, ← MulOpposite.op_mul, pair_mul]

@[simp] theorem opair_zero : opair (0 : R) 0 = 0 := rfl

@[simp] theorem opair_one : opair (1 : R) 0 = 1 := rfl

theorem opair_eq_zero_iff {a b : R} : opair a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [opair, ← op_pair_zero, MulOpposite.op_inj]
  exact pair_eq_zero_iff

theorem op_unop (z : (Dual R)ᵐᵒᵖ) :
    opair (TrivSqZeroExt.fst z.unop) (TrivSqZeroExt.snd z.unop).val = z := rfl

/-- The left ideal `op (0 ⊕ R)` of `(Dual R)ᵐᵒᵖ`.  It is the *only* proper nonzero left ideal
when the coefficients form a field (`op_ideal_cases`): DaRT's "the ring has exactly three left
ideals". -/
def opRad : Ideal ((Dual R)ᵐᵒᵖ) where
  carrier := {z | TrivSqZeroExt.fst z.unop = 0}
  zero_mem' := rfl
  add_mem' := by
    intro z w hz hw
    change TrivSqZeroExt.fst (z.unop + w.unop) = 0
    rw [TrivSqZeroExt.fst_add, hz, hw, add_zero]
  smul_mem' := by
    intro c z hz
    change TrivSqZeroExt.fst (z.unop * c.unop) = 0
    rw [TrivSqZeroExt.fst_mul, hz, zero_mul]

@[simp] theorem mem_opRad {z : (Dual R)ᵐᵒᵖ} : z ∈ opRad ↔ TrivSqZeroExt.fst z.unop = 0 := Iff.rfl

@[simp] theorem opair_mem_opRad {a b : R} : opair a b ∈ opRad ↔ a = 0 := Iff.rfl

/-- `opRad = op (0 ⊕ R)` is a two-sided ideal of `(Dual R)ᵐᵒᵖ`: both multiplications read the
first coordinate multiplicatively, and it vanishes on `opRad`. -/
instance opRad_isTwoSided : (opRad : Ideal ((Dual R)ᵐᵒᵖ)).IsTwoSided where
  mul_mem_of_left := by
    intro z w hz
    change TrivSqZeroExt.fst (w.unop * z.unop) = 0
    rw [TrivSqZeroExt.fst_mul, mem_opRad.mp hz, mul_zero]

section Field

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- `(a, b)` is a unit of `Dual k` as soon as `a ≠ 0`; the ring is local with maximal ideal
`0 ⊕ k`. -/
theorem isUnit_pair {a b : k} (ha : a ≠ 0) : IsUnit (pair a b) := by
  have hφ : SkewPolynomial.φ a ≠ 0 :=
    (map_ne_zero_iff (SkewPolynomial.φ : k →+* k) (RingHom.injective _)).mpr ha
  refine ⟨⟨pair a b, pair a⁻¹ (-((SkewPolynomial.φ a)⁻¹ * b * a⁻¹)), ?_, ?_⟩, rfl⟩
  · rw [pair_mul, mul_inv_cancel₀ ha, mul_neg, mul_assoc, mul_inv_cancel_left₀ hφ,
      neg_add_cancel, pair_one]
  · rw [pair_mul, inv_mul_cancel₀ ha, map_inv₀, neg_mul, inv_mul_cancel_right₀ ha,
      add_neg_cancel, pair_one]

theorem isUnit_opair {a b : k} (ha : a ≠ 0) : IsUnit (opair a b) :=
  (isUnit_pair ha).op

/-- **`(Dual k)ᵐᵒᵖ ≅ k[x; φ]/(x²)` has exactly three left ideals.** -/
theorem op_ideal_cases (I : Ideal ((Dual k)ᵐᵒᵖ)) : I = ⊥ ∨ I = opRad ∨ I = ⊤ := by
  classical
  by_cases htop : ∃ z ∈ I, TrivSqZeroExt.fst z.unop ≠ 0
  · obtain ⟨z, hzI, hz⟩ := htop
    exact Or.inr (Or.inr (I.eq_top_of_isUnit_mem hzI
      (by rw [← op_unop z]; exact isUnit_opair hz)))
  · push Not at htop
    by_cases hbot : ∀ z ∈ I, z = 0
    · exact Or.inl (le_antisymm (fun z hz => by simp [hbot z hz]) bot_le)
    · push Not at hbot
      obtain ⟨z, hzI, hz⟩ := hbot
      refine Or.inr (Or.inl (le_antisymm (fun w hw => htop w hw) fun w hw => ?_))
      have hz0 : TrivSqZeroExt.fst z.unop = 0 := htop z hzI
      set d := (TrivSqZeroExt.snd z.unop).val with hd
      have hzd : z = opair 0 d := by rw [← op_unop z, hz0]
      have hdne : d ≠ 0 := by
        intro h
        exact hz (by rw [hzd, h, opair_zero])
      set e := (TrivSqZeroExt.snd w.unop).val with he
      have hwe : w = opair 0 e := by rw [← op_unop w, mem_opRad.mp hw]
      rw [hwe, ← show opair (d⁻¹ * e) 0 * z = opair 0 e by
        rw [hzd, opair_mul, mul_zero, zero_mul, zero_add, mul_inv_cancel_left₀ hdne]]
      exact I.mul_mem_left _ hzI

/-- **`(Dual k)ᵐᵒᵖ ≅ k[x; φ]/(x²)` is left duo**: its only left ideals are `⊥`, `opRad` and `⊤`
(`op_ideal_cases`), and each of the three is two-sided. -/
theorem op_dual_duo (I : Ideal ((Dual k)ᵐᵒᵖ)) : I.IsTwoSided := by
  rcases op_ideal_cases I with h | h | h <;> subst h <;> infer_instance

/-- **`k[x; φ]/(x²)` is a left chain ring**: DaRT's `PROP_000076` on the left. -/
theorem op_ideal_total (I J : Ideal ((Dual k)ᵐᵒᵖ)) : I ≤ J ∨ J ≤ I := by
  rcases op_ideal_cases I with hI | hI | hI <;> rcases op_ideal_cases J with hJ | hJ | hJ <;>
    subst hI <;> subst hJ <;> simp

/-- **`k[x; φ]/(x²)` is left Artinian**, for any field `k` and any twist: it has three left
ideals. -/
theorem isArtinianRing_op_dual : IsArtinianRing ((Dual k)ᵐᵒᵖ) := by
  have hsub : (Set.univ : Set (Ideal ((Dual k)ᵐᵒᵖ))) ⊆ {⊥, opRad, ⊤} := by
    intro I _
    rcases op_ideal_cases I with h | h | h <;> subst h <;> simp
  have : Finite (Ideal ((Dual k)ᵐᵒᵖ)) :=
    Set.finite_univ_iff.mp ((Set.toFinite _).subset hsub)
  infer_instance

end Field

/-- Every element of `(Dual R)ᵐᵒᵖ` is an `opair`. -/
@[elab_as_elim]
theorem opair_cases {P : (Dual R)ᵐᵒᵖ → Prop} (z) (h : ∀ a b : R, P (opair a b)) : P z := by
  rw [← op_unop z]; exact h _ _

/-- Every element of `Dual R` is a `pair`. -/
@[elab_as_elim]
theorem pair_cases {P : Dual R → Prop} (z) (h : ∀ a b : R, P (pair a b)) : P z := by
  rw [← pair_fst_snd z]; exact h _ _

/-- The product of two elements of `Dual R` with vanishing constant terms vanishes: the ideal
`0 ⊕ R` squares to zero. -/
theorem mul_eq_zero_of_fst {z w : Dual R} (hz : TrivSqZeroExt.fst z = 0)
    (hw : TrivSqZeroExt.fst w = 0) : z * w = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hz, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, hz, hw]
    simp

/-- The opposite form of `mul_eq_zero_of_fst`. -/
theorem op_mul_eq_zero_of_fst {x y : (Dual R)ᵐᵒᵖ} (hx : TrivSqZeroExt.fst x.unop = 0)
    (hy : TrivSqZeroExt.fst y.unop = 0) : x * y = 0 :=
  MulOpposite.unop_injective (mul_eq_zero_of_fst hy hx)

/-- Right multiplication by `x` reads off the constant term: `(a, b)ᵒᵖ · xᵒᵖ = (0, a)ᵒᵖ`. -/
theorem mul_opair_zero_one (x : (Dual R)ᵐᵒᵖ) :
    x * opair 0 1 = opair 0 (TrivSqZeroExt.fst x.unop) := by
  induction x using opair_cases with
  | _ a b => rw [opair_mul]; simp

/-- Left multiplication by `x` reads off the twisted constant term:
`xᵒᵖ · (c, d)ᵒᵖ = (0, φ c)ᵒᵖ`. -/
theorem opair_zero_one_mul (y : (Dual R)ᵐᵒᵖ) :
    opair 0 1 * y = opair 0 (SkewPolynomial.φ (TrivSqZeroExt.fst y.unop)) := by
  induction y using opair_cases with
  | _ c d => rw [opair_mul]; simp

section Field

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- **`k[x; φ]/(x²)` is a left dual ring**: DaRT's `PROP_000091` on the left, in the form used by
`P_91` (`l(r(B)) = B` for every left ideal `B`).  There are three left ideals, and the middle one
`(x)` is its own left and right annihilator. -/
theorem op_dual_annihilator (B : Ideal ((Dual k)ᵐᵒᵖ)) :
    {x : (Dual k)ᵐᵒᵖ | ∀ y : (Dual k)ᵐᵒᵖ, (∀ b ∈ B, b * y = 0) → x * y = 0}
      = (B : Set ((Dual k)ᵐᵒᵖ)) := by
  rcases op_ideal_cases B with h | h | h <;> subst h
  · ext x
    constructor
    · intro hx
      have hx0 : x = 0 := by
        simpa using hx 1 fun b hb => by rw [Ideal.mem_bot.mp hb, zero_mul]
      simp [hx0]
    · intro hx y _
      rw [SetLike.mem_coe, Ideal.mem_bot] at hx
      rw [hx, zero_mul]
  · ext x
    rw [SetLike.mem_coe, mem_opRad]
    constructor
    · intro hx
      have hy : ∀ b ∈ (opRad : Ideal ((Dual k)ᵐᵒᵖ)), b * opair 0 1 = 0 := fun b hb => by
        rw [mul_opair_zero_one, mem_opRad.mp hb, opair_zero]
      have hxx := hx _ hy
      rw [mul_opair_zero_one, opair_eq_zero_iff] at hxx
      exact hxx.2
    · intro hx y hy
      have h1 := hy (opair 0 1) rfl
      rw [opair_zero_one_mul, opair_eq_zero_iff] at h1
      exact op_mul_eq_zero_of_fst hx
        ((map_eq_zero_iff _ (RingHom.injective (SkewPolynomial.φ : k →+* k))).mp h1.2)
  · ext x
    simp only [SetLike.mem_coe, Submodule.mem_top, iff_true]
    intro y hy
    have h1 : (1 : (Dual k)ᵐᵒᵖ) * y = 0 := hy 1 (by simp)
    rw [one_mul] at h1
    rw [h1, mul_zero]

/-! ### Chain conditions: `Dual k` sees the index `[k : φ(k)]` -/

/-- A vector space with the descending chain condition on subspaces is finite-dimensional
(a converse to `isArtinian_of_fg_of_artinian'`; Mathlib has only the Noetherian version). -/
theorem finiteDimensional_of_isArtinian (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] [IsArtinian K V] : FiniteDimensional K V := by
  have hli := (Module.Basis.ofVectorSpace K V).linearIndependent
  rw [Module.Basis.coe_ofVectorSpace] at hli
  have hfin : (Module.Basis.ofVectorSpaceIndex K V).Finite :=
    IsArtinian.finite_of_linearIndependent hli
  have := hfin.to_subtype
  exact Module.Finite.of_basis (Module.Basis.ofVectorSpace K V)

/-- **The `k`-submodules of `Twist k` are exactly the `φ(k)`-subspaces of `k`**: the two lattices
have the same carriers, because `a • m = φ(a)·m`. -/
def twistSubmoduleOrderIso :
    Submodule ↥(SkewPolynomial.φ (R := k)).fieldRange k ≃o Submodule k (Twist k) where
  toFun V :=
    { carrier := {m : Twist k | m.val ∈ V}
      zero_mem' := V.zero_mem
      add_mem' := fun hm hn => V.add_mem hm hn
      smul_mem' := fun a _ hm =>
        V.smul_mem ⟨SkewPolynomial.φ a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ hm }
  invFun W :=
    { carrier := {a : k | Twist.mk a ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := fun hm hn => W.add_mem hm hn
      smul_mem' := by
        rintro ⟨l, hl⟩ a ha
        obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp hl
        exact W.smul_mem c ha }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem isArtinian_twist_iff :
    IsArtinian k (Twist k) ↔ IsArtinian ↥(SkewPolynomial.φ (R := k)).fieldRange k := by
  constructor
  · intro h
    exact twistSubmoduleOrderIso.toOrderEmbedding.wellFoundedLT
  · intro h
    exact twistSubmoduleOrderIso.symm.toOrderEmbedding.wellFoundedLT

/-- **`(k × k, (a,b)(c,d) = (ac, φ(a)d + bc))` is left Artinian exactly when `[k : φ(k)] < ∞`.**
Its left ideals are `⊤` together with the `φ(k)`-subspaces of `k` (`subIdealEmb`,
`twistSubmoduleOrderIso`), so the chain condition *is* the finiteness of the index. -/
theorem isArtinianRing_dual_iff :
    IsArtinianRing (Dual k) ↔ FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k := by
  constructor
  · intro h
    have h1 : IsArtinian k (Twist k) := subIdealEmb.wellFoundedLT
    have h2 := isArtinian_twist_iff.mp h1
    exact finiteDimensional_of_isArtinian _ _
  · intro h
    have h2 : IsArtinian k (Twist k) := isArtinian_twist_iff.mpr inferInstance
    have h3 : IsArtinian k (Dual k) := inferInstanceAs (IsArtinian k (k × Twist k))
    exact isArtinian_of_tower k h3

end Field

/-- `(0, 1) · (c, d) = (0, c)`: left multiplication by `x` reads off the constant term. -/
theorem pair_zero_one_mul (y : Dual R) :
    pair 0 1 * y = pair 0 (TrivSqZeroExt.fst y) := by
  induction y using pair_cases with
  | _ c d => rw [pair_mul]; simp

/-- `(a, b) · (0, 1) = (0, φ a)`. -/
theorem mul_pair_zero_one (x : Dual R) :
    x * pair 0 1 = pair 0 (SkewPolynomial.φ (TrivSqZeroExt.fst x)) := by
  induction x using pair_cases with
  | _ a b => rw [pair_mul]; simp

section FieldNeg

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- DaRT's `[k : φ(k)] > 1`, in the form used below: `φ` misses some `v`. -/
theorem exists_not_mem_range (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ∃ v : k, ∀ a : k, SkewPolynomial.φ a ≠ v := by
  simpa [Function.Surjective] using hφ

/-- `φ` onto forces `[k : φ(k)] = 1`. -/
theorem finrank_fieldRange_eq_one_of_surjective
    (hφ : Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    Module.finrank ↥(SkewPolynomial.φ (R := k)).fieldRange k = 1 := by
  rw [finrank_eq_one_iff_of_ne_zero' (1 : k) one_ne_zero]
  intro w
  exact ⟨⟨w, RingHom.mem_fieldRange.mpr (hφ w)⟩, mul_one w⟩

/-- `φ` onto forces `[k : φ(k)] < ∞`. -/
theorem finiteDimensional_fieldRange_of_surjective
    (hφ : Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k :=
  Module.finite_of_finrank_pos
    (by rw [finrank_fieldRange_eq_one_of_surjective hφ]; norm_num)

/-- DaRT's `∞ > [k : φ(k)] > 1` (`RING_000038`) gives a `v ∉ φ(k)`. -/
theorem not_surjective_of_one_lt_finrank
    (h : 1 < Module.finrank ↥(SkewPolynomial.φ (R := k)).fieldRange k) :
    ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k) := fun hφ => by
  rw [finrank_fieldRange_eq_one_of_surjective hφ] at h
  exact lt_irrefl 1 h

/-- DaRT's `[k : φ(k)] = ∞` (`RING_000110`, `RING_000040`) gives a `v ∉ φ(k)`. -/
theorem not_surjective_of_not_finiteDimensional
    (h : ¬ FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k) :
    ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k) := fun hφ =>
  h (finiteDimensional_fieldRange_of_surjective hφ)

/-- **`(k × k, (a,b)(c,d) = (ac, φ(a)d + bc))` is not a left chain ring** as soon as `φ` is not
onto: the `φ(k)`-lines `φ(k)·1` and `φ(k)·v` are incomparable left ideals.  Equivalently,
`k[x; φ]/(x²)` is not a *right* chain ring. -/
theorem not_dual_ideal_total (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ¬ ∀ I J : Ideal (Dual k), I ≤ J ∨ J ≤ I := by
  intro h
  obtain ⟨v, hv⟩ := exists_not_mem_range hφ
  have key : ∀ u w : k, Submodule.span k {Twist.mk u} ≤ Submodule.span k {Twist.mk w} →
      ∃ a : k, SkewPolynomial.φ a * w = u := by
    intro u w hle
    obtain ⟨a, ha⟩ :=
      Submodule.mem_span_singleton.mp (hle (Submodule.mem_span_singleton_self (Twist.mk u)))
    exact ⟨a, congrArg Twist.val ha⟩
  rcases h (subIdeal (Submodule.span k {Twist.mk 1})) (subIdeal (Submodule.span k {Twist.mk v}))
    with hle | hle
  · obtain ⟨a, ha⟩ := key 1 v (subIdeal_le_subIdeal.mp hle)
    exact hv a⁻¹ (by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right ha)
  · obtain ⟨a, ha⟩ := key v 1 (subIdeal_le_subIdeal.mp hle)
    rw [mul_one] at ha
    exact hv a ha

/-- **`(k × k, (a,b)(c,d) = (ac, φ(a)d + bc))` is not left duo** as soon as `φ` is not onto:
`φ(k)·x` is a left ideal containing `x = (0,1)`, and `(0,1)·(v,0) = (0,v) ∉ φ(k)·x` for any
`v ∉ φ(k)`.  Equivalently, `k[x; φ]/(x²)` is not a *right* duo ring. -/
theorem not_dual_duo (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ¬ ∀ I : Ideal (Dual k), I.IsTwoSided := by
  intro h
  obtain ⟨v, hv⟩ := exists_not_mem_range hφ
  have := h (subIdeal (Submodule.span k {(Twist.mk 1 : Twist k)}))
  have hb : (pair 0 1 : Dual k) ∈ subIdeal (Submodule.span k {(Twist.mk 1 : Twist k)}) :=
    ⟨rfl, Submodule.mem_span_singleton_self _⟩
  have hmul : (pair 0 1 : Dual k) * pair v 0 = pair 0 v := by
    rw [pair_mul]; simp
  have hmem := hmul ▸ Ideal.mul_mem_right (pair v 0) _ hb
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (mem_subIdeal.mp hmem).2
  have hval : SkewPolynomial.φ a * 1 = v := congrArg Twist.val ha
  rw [mul_one] at hval
  exact hv a hval

/-- **`(k × k, (a,b)(c,d) = (ac, φ(a)d + bc))` is not a dual ring** as soon as `φ` is not onto:
for the simple left ideal `B = φ(k)·x` one has `l(r(B)) = k·x ⊋ B`.  Equivalently, `k[x; φ]/(x²)`
does not satisfy the *right* dual condition — DaRT's reason for `RING_000038`. -/
theorem not_dual_annihilator (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ¬ ∀ B : Ideal (Dual k),
      {x : Dual k | ∀ y : Dual k, (∀ b ∈ B, b * y = 0) → x * y = 0} = (B : Set (Dual k)) := by
  intro h
  obtain ⟨v, hv⟩ := exists_not_mem_range hφ
  have hB := h (subIdeal (Submodule.span k {Twist.mk 1}))
  have hmem : pair 0 v ∈ {x : Dual k | ∀ y : Dual k,
      (∀ b ∈ subIdeal (Submodule.span k {(Twist.mk 1 : Twist k)}), b * y = 0) → x * y = 0} := by
    intro y hy
    have hb : pair 0 1 ∈ subIdeal (Submodule.span k {(Twist.mk 1 : Twist k)}) :=
      ⟨rfl, Submodule.mem_span_singleton_self _⟩
    have h1 := hy _ hb
    rw [pair_zero_one_mul] at h1
    exact mul_eq_zero_of_fst rfl (pair_eq_zero_iff.mp h1).2
  rw [hB] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem.2
  have hval : SkewPolynomial.φ a * 1 = v := congrArg Twist.val ha
  rw [mul_one] at hval
  exact hv a hval

end FieldNeg

/-! ### The ideal `(x²)` -/

/-- DaRT's ideal `(x²) ⊆ R[x; φ]`. -/
noncomputable def sqIdeal (R : Type*) [CommRing R] [MulSemiringAction (Multiplicative ℕ) R] :
    Ideal (SkewPolynomial R) := Ideal.span {SkewPolynomial.X ^ 2}

/-- `(x²)` is **two-sided**: `x²·g = (φ²g)·x²` (`SkewPolynomial.X_pow_mul`). -/
instance : (sqIdeal R).IsTwoSided where
  mul_mem_of_left b ha := by
    rw [sqIdeal, Submodule.mem_span_singleton] at ha ⊢
    obtain ⟨c, rfl⟩ := ha
    refine ⟨c * SkewPolynomial.sum b
      fun a r => SkewPolynomial.monomial a ((⇑SkewPolynomial.φ)^[2] r), ?_⟩
    rw [smul_eq_mul, smul_eq_mul, mul_assoc, ← SkewPolynomial.X_pow_mul, mul_assoc]

theorem coeff_mul_X_sq (g : SkewPolynomial R) (n : ℕ) :
    (g * SkewPolynomial.X ^ 2).coeff n = if 2 ≤ n then g.coeff (n - 2) else 0 := by
  rw [← SkewPolynomial.monomial_one_right_eq_X_pow, DartLean.SkewPolynomial.coeff_mul]
  by_cases h : 2 ≤ n
  · rw [ite_eq_left h, Finset.sum_eq_single (n - 2, 2)]
    · rw [SkewPolynomial.coeff_monomial, ite_eq_left rfl, iterate_map_one, mul_one]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hj : j ≠ 2 := by
        rintro rfl
        exact hne (Prod.ext (by omega) rfl)
      rw [SkewPolynomial.coeff_monomial, ite_eq_right (Ne.symm hj)]
      simp
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have hj : ij.2 ≠ 2 := by omega
    rw [SkewPolynomial.coeff_monomial, ite_eq_right (Ne.symm hj)]
    simp

/-- **A skew polynomial with vanishing constant and linear coefficients is a multiple of `x²`**:
shift its coefficients down by two. -/
theorem exists_mul_X_sq {f : SkewPolynomial R}
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) : ∃ g, g * SkewPolynomial.X ^ 2 = f := by
  classical
  refine ⟨SkewPolynomial.mk (Finset.range (SkewPolynomial.natDegree f + 1))
    (fun m => f.coeff (m + 2)), ?_⟩
  ext n
  rw [coeff_mul_X_sq, DartLean.SkewPolynomial.coeff_mk]
  by_cases h : 2 ≤ n
  · rw [ite_eq_left h]
    by_cases hm : n - 2 ∈ Finset.range (SkewPolynomial.natDegree f + 1)
    · rw [ite_eq_left hm]
      congr 1
      omega
    · rw [ite_eq_right hm]
      rw [Finset.mem_range] at hm
      exact (SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [ite_eq_right h]
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · exact h0.symm
    · exact h1.symm

/-! ### The isomorphism -/

theorem coeff_zero_mul (f g : SkewPolynomial R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 :=
  map_mul DartLean.SkewPolynomial.constantCoeffHom f g

theorem coeff_one_mul (f g : SkewPolynomial R) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * SkewPolynomial.φ (g.coeff 0) := by
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- `f ↦ (f₀, f₁)`, a ring homomorphism into the **opposite** of `Dual R`. -/
def toOpDual : SkewPolynomial R →+* (Dual R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (pair (f.coeff 0) (f.coeff 1))
  map_one' := by
    rw [SkewPolynomial.coeff_one_zero,
      show (1 : SkewPolynomial R).coeff 1 = 0 from by simp [SkewPolynomial.coeff_one]]
    exact op_pair_one
  map_zero' := by
    rw [SkewPolynomial.coeff_zero, SkewPolynomial.coeff_zero]
    exact op_pair_zero
  map_add' f g := by
    rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_add]
    exact op_pair_add _ _ _ _
  map_mul' f g := by
    rw [coeff_zero_mul, coeff_one_mul,
      show f.coeff 0 * g.coeff 0 = g.coeff 0 * f.coeff 0 from mul_comm _ _,
      show f.coeff 0 * g.coeff 1 + f.coeff 1 * SkewPolynomial.φ (g.coeff 0)
        = SkewPolynomial.φ (g.coeff 0) * f.coeff 1 + g.coeff 1 * f.coeff 0 from by ring]
    exact op_pair_mul _ _ _ _

theorem toOpDual_apply (f : SkewPolynomial R) :
    toOpDual f = MulOpposite.op (pair (f.coeff 0) (f.coeff 1)) := rfl

theorem toOpDual_surjective : Function.Surjective (toOpDual (R := R)) := by
  rintro ⟨y⟩
  refine ⟨SkewPolynomial.C (TrivSqZeroExt.fst y) +
    SkewPolynomial.monomial 1 (TrivSqZeroExt.snd y).val, ?_⟩
  rw [toOpDual_apply, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add,
    SkewPolynomial.coeff_C_zero, SkewPolynomial.coeff_C_ne_zero one_ne_zero,
    SkewPolynomial.coeff_monomial_succ, SkewPolynomial.coeff_monomial, ite_eq_left rfl,
    add_zero, zero_add]
  rfl

theorem ker_toOpDual : RingHom.ker (toOpDual (R := R)) = sqIdeal R := by
  ext f
  rw [RingHom.mem_ker, toOpDual_apply, sqIdeal, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h' : pair (f.coeff 0) (f.coeff 1) = 0 := by
      have := congrArg MulOpposite.unop h
      simpa using this
    obtain ⟨h0, h1⟩ := pair_eq_zero_iff.mp h'
    obtain ⟨g, hg⟩ := exists_mul_X_sq h0 h1
    exact ⟨g, by rw [smul_eq_mul, hg]⟩
  · rintro ⟨g, rfl⟩
    rw [smul_eq_mul]
    refine congrArg MulOpposite.op ?_
    rw [coeff_mul_X_sq, coeff_mul_X_sq, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact pair_eq_zero_iff.mpr ⟨rfl, rfl⟩

/-- **`R[x; φ]/(x²)` is the opposite of `R ⊕ R` with `(a,b)(c,d) = (ac, φ(a)d + bc)`.** -/
noncomputable def equivOpDual : (SkewPolynomial R ⧸ sqIdeal R) ≃+* (Dual R)ᵐᵒᵖ :=
  (Ideal.quotEquivOfEq ker_toOpDual.symm).trans
    (RingHom.quotientKerEquivOfSurjective toOpDual_surjective)

/-! ### Ideal-lattice structure of `Dual k` and `(Dual k)ᵐᵒᵖ`

The atom/coatom facts and the left-module analogue of `op_ideal_cases`.  Kept here, beside
`op_ideal_cases` itself, rather than in `DartLean/Slop/Idealization/SkewSquareZeroLength.lean`: these are
pure lattice statements, and that file imports `CompositionLength.lean`, which sits above the
property/theorem layer and must not be pulled into the three ring `Def.lean`s that import
this file.  The composition *lengths* built on top of these live there. -/

section IdealLattice

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- `opRad` is a minimal nonzero left ideal of `(Dual k)ᵐᵒᵖ`: by `op_ideal_cases` there is no
ideal strictly between `⊥` and it. -/
theorem isAtom_opRad : IsAtom (opRad : Ideal ((Dual k)ᵐᵒᵖ)) := by
  constructor
  · intro h
    have hmem : opair (0 : k) 1 ∈ (⊥ : Ideal ((Dual k)ᵐᵒᵖ)) := h ▸ opair_mem_opRad.mpr rfl
    rw [Ideal.mem_bot, opair_eq_zero_iff] at hmem
    exact one_ne_zero hmem.2
  · intro J hJ
    rcases op_ideal_cases J with h | h | h
    · exact h
    · subst h; exact absurd hJ (lt_irrefl _)
    · subst h; exact absurd (hJ.trans_le le_top) (lt_irrefl _)

/-- `opRad` is a maximal left ideal of `(Dual k)ᵐᵒᵖ`: by `op_ideal_cases` there is no ideal
strictly between it and `⊤`. -/
theorem isCoatom_opRad : IsCoatom (opRad : Ideal ((Dual k)ᵐᵒᵖ)) := by
  constructor
  · intro h
    have hmem : opair (1 : k) 0 ∈ opRad := h ▸ Submodule.mem_top
    rw [opair_mem_opRad] at hmem
    exact one_ne_zero hmem
  · intro J hJ
    rcases op_ideal_cases J with h | h | h
    · subst h; exact absurd (hJ.trans_le bot_le) (lt_irrefl _)
    · subst h; exact absurd hJ (lt_irrefl _)
    · exact h

/-- `subIdeal V` is always a proper ideal: it misses the unit `pair 1 0`. -/
theorem subIdeal_ne_top (V : Submodule k (Twist k)) : subIdeal V ≠ (⊤ : Ideal (Dual k)) := by
  intro h
  have hmem : pair (1 : k) 0 ∈ subIdeal V := h ▸ Submodule.mem_top
  rw [mem_subIdeal, fst_pair] at hmem
  exact one_ne_zero hmem.1

/-- `Dual R`'s addition is componentwise: `pair a b + pair c d = pair (a+c) (b+d)`. -/
theorem pair_add (a b c d : k) : pair a b + pair c d = pair (a + c) (b + d) := rfl

/-- The `k`-submodule of `Twist k` read off an ideal `I` all of whose elements have vanishing
constant term: `{m | pair 0 m.val ∈ I}`.  Auxiliary to `ideal_eq_subIdeal_or_top`. -/
private def idealTwistSubmodule (I : Ideal (Dual k)) : Submodule k (Twist k) where
  carrier := {m | pair (0 : k) m.val ∈ I}
  zero_mem' := by
    change pair (0 : k) (0 : Twist k).val ∈ I
    have h1 : (0 : Twist k).val = (0 : k) := rfl
    have h2 : pair (0 : k) (0 : k) = (0 : Dual k) := rfl
    rw [h1, h2]
    exact I.zero_mem
  add_mem' {m n} hm hn := by
    change pair (0 : k) (m + n).val ∈ I
    have hval : (m + n).val = m.val + n.val := rfl
    have hsplit : pair (0 : k) (m.val + n.val) = pair 0 m.val + pair 0 n.val := by
      rw [pair_add, add_zero]
    rw [hval, hsplit]
    exact I.add_mem hm hn
  smul_mem' a m hm := by
    change pair (0 : k) (a • m).val ∈ I
    have heq : pair (0 : k) (a • m).val = pair a (0 : k) * pair 0 m.val := by
      rw [Twist.smul_def, Twist.val_mk, pair_mul, mul_zero, zero_mul, add_zero]
    rw [heq]
    exact I.mul_mem_left _ hm

/-- **Every left ideal of `Dual k` is `subIdeal V` for some `V`, or `⊤`.**  The left-module
analogue of `op_ideal_cases` for the un-opposed ring: `Dual k`'s left ideals below `⊤` are read
off exactly the `k`-submodules of `Twist k`. -/
theorem ideal_eq_subIdeal_or_top (I : Ideal (Dual k)) :
    (∃ V : Submodule k (Twist k), I = subIdeal V) ∨ I = ⊤ := by
  classical
  by_cases htop : ∃ z ∈ I, TrivSqZeroExt.fst z ≠ 0
  · obtain ⟨z, hzI, hz⟩ := htop
    exact Or.inr (I.eq_top_of_isUnit_mem hzI (isUnit_pair hz))
  · push Not at htop
    refine Or.inl ⟨idealTwistSubmodule I, ?_⟩
    ext z
    rw [mem_subIdeal]
    constructor
    · intro hz
      have hz0 : TrivSqZeroExt.fst z = 0 := htop z hz
      refine ⟨hz0, ?_⟩
      change pair (0 : k) (TrivSqZeroExt.snd z).val ∈ I
      rw [show (0 : k) = TrivSqZeroExt.fst z from hz0.symm, pair_fst_snd]
      exact hz
    · rintro ⟨hz0, hzV⟩
      rw [← pair_fst_snd z, hz0]
      exact hzV

/-- `subIdeal`'s range is exactly the ideals `≤ subIdeal ⊤`: the `⊆` direction is monotonicity,
the `⊇` direction is `ideal_eq_subIdeal_or_top` (any such ideal is `≠ ⊤`, since `subIdeal ⊤ ≠ ⊤`,
so it must be a `subIdeal`). -/
theorem range_subIdeal_eq_Iic :
    Set.range (subIdeal (R := k)) = Set.Iic (subIdeal (⊤ : Submodule k (Twist k))) := by
  ext I
  simp only [Set.mem_range, Set.mem_Iic]
  constructor
  · rintro ⟨V, rfl⟩
    exact subIdeal_le_subIdeal.mpr le_top
  · intro hI
    have hne : I ≠ ⊤ := by
      intro h
      subst h
      exact absurd (le_antisymm le_top hI) (subIdeal_ne_top ⊤)
    rcases ideal_eq_subIdeal_or_top I with ⟨V, hV⟩ | hV
    · exact ⟨V, hV.symm⟩
    · exact absurd hV hne

/-- `subIdeal ⊤` is a coatom of `Ideal (Dual k)`: by `ideal_eq_subIdeal_or_top`, any ideal
properly above it is `⊤`. -/
theorem isCoatom_subIdealTop :
    IsCoatom (subIdeal (⊤ : Submodule k (Twist k)) : Ideal (Dual k)) := by
  refine ⟨subIdeal_ne_top ⊤, fun J hJ => ?_⟩
  rcases ideal_eq_subIdeal_or_top J with ⟨V, rfl⟩ | hJtop
  · have hV : (⊤ : Submodule k (Twist k)) ≤ V := subIdeal_le_subIdeal.mp hJ.le
    have hVtop : V = ⊤ := top_le_iff.mp hV
    rw [hVtop] at hJ
    exact absurd hJ (lt_irrefl _)
  · exact hJtop

end IdealLattice

/-! ### Commutators

Used by `RING_000040`'s `PROP_000051` (polynomial identity) via `P51.P_51_of_comm_sq_zero`. -/

section Commutator

variable {R : Type*} [CommRing R] [MulSemiringAction (Multiplicative ℕ) R]

/-- `Dual R`'s subtraction is componentwise, mirroring `SkewSquareZero.pair_add`. -/
private theorem pair_sub {R : Type*} [CommRing R] [MulSemiringAction (Multiplicative ℕ) R]
    (a b c d : R) : pair a b - pair c d = pair (a - c) (b - d) := rfl

/-- **Every commutator of `SkewSquareZero.Dual R` (`R` a commutative ring) squares to zero.**
Generic in the twist. -/
theorem comm_sq_zero {R : Type*} [CommRing R]
    [MulSemiringAction (Multiplicative ℕ) R] (x y : Dual R) :
    (x * y - y * x) * (x * y - y * x) = 0 := by
  induction x using pair_cases with
  | _ a b =>
    induction y using pair_cases with
    | _ c d =>
      rw [pair_mul, pair_mul, pair_sub, mul_comm a c, sub_self, pair_mul]
      simp only [map_zero, zero_mul, mul_zero, add_zero]
      rfl

end Commutator

end SkewSquareZero

end DartLean
