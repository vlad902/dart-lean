module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000042`: the local right-not-left Kasch ring `k[[x]] ⊕ k[[x]]·y`

DaRT: *Let `k` be a countably infinite field.  Let `S` be the power series ring over `k` in two
noncommuting variables `x, y`.  Let `I` be the completion of `(y², yx)` inside `S`.  The ring is
`R = S/I`.*

`k` is a free parameter, so `R_42` is an explicit function of `R_42.Param`, the type of countably
infinite fields; every cell about it is stated for an arbitrary `prm`.

## The model: Lam's `k[[x]] ⊕ k[[x]]y`

The source is T. Y. Lam, *Exercises in Modules and Rings* (Springer 2007), Ex. 8.13, p. 211:

> *"Let `k` be any field, and `S` be the ring of power series in two (noncommuting) variables
> `x, y`.  We take `R` to be `S/(y², yx)`, which is a local ring with unique maximal left (resp.
> right) ideal `m = (x,y)/(y², yx)`.  **In working with `R`, it is convenient to use the
> representation `R = k[[x]] ⊕ k[[x]]y`.**"*

The closed ideal `I` consists of the series supported on words containing `yy` or `yx`, so the
words `xⁱ` and `xⁱy` index the coefficients of `S/I`, and that is the representation formalized
here:

  `R = k[[x]] ⊕ k[[x]]·y`,   `y·c(x) = c(0)·y`,   `y² = 0`,

i.e. `(a + by)(c + dy) = ac + (ad + b·c(0))y` (`R_42.pair_mul`) — the trivial extension
`k[[x]] ⋉ M` with `M = k[[x]]` carrying the ordinary left action and the right action twisted
through `PowerSeries.constantCoeff` (`R_42.Tail`). -/

/-- DaRT's free parameter for `RING_000042`: a countably infinite field `k`. -/
structure R_42.Param where
  /-- The coefficient field. -/
  k : Type u
  [field : Field k]
  [countable : Countable k]
  [infinite : Infinite k]

attribute [instance] R_42.Param.field R_42.Param.countable R_42.Param.infinite

/-- Vacuity guard: an empty `Param` would make every cell about `R_42` vacuously true.  Witness:
`ℚ`, lifted into `Type u`. -/
instance R_42.Param.nonempty : Nonempty R_42.Param.{u} := ⟨{ k := ULift.{u} ℚ }⟩

/-! ## Lam's model `k[[x]] ⊕ k[[x]]·y`

Generic in the coefficient field; `R_42.Param`'s field is plugged in at the end. -/

namespace R_42

variable {k : Type u} [Field k]

/-- `ε : k[[x]] → k[[x]]`, `c ↦ c(0)` — the endomorphism through which `y` twists what it
passes: `y·c(x) = c(0)·y`. -/
noncomputable def eps (k : Type u) [Field k] : PowerSeries k →+* PowerSeries k :=
  (PowerSeries.C).comp (PowerSeries.constantCoeff)

@[simp] theorem eps_apply (c : PowerSeries k) :
    eps k c = PowerSeries.C (PowerSeries.constantCoeff c) := rfl

/-- `M = k[[x]]·y`, as a `k[[x]]`-bimodule: the left action is the ordinary one, the **right**
action is twisted by `ε` (`m·c = m·c(0)`).  A type synonym for `k[[x]]`, so the twisted right
action cannot be confused with `k[[x]]`'s action on itself. -/
def Tail (k : Type u) [Field k] : Type u := PowerSeries k

namespace Tail

/-- The element `b·y` of `M`. -/
def mk (b : PowerSeries k) : Tail k := b

/-- The coefficient of `y`. -/
def val (m : Tail k) : PowerSeries k := m

@[simp] theorem val_mk (b : PowerSeries k) : (mk b).val = b := rfl
@[simp] theorem mk_val (m : Tail k) : mk m.val = m := rfl

end Tail

noncomputable instance : AddCommGroup (Tail k) := inferInstanceAs (AddCommGroup (PowerSeries k))

noncomputable instance : Module (PowerSeries k) (Tail k) :=
  inferInstanceAs (Module (PowerSeries k) (PowerSeries k))

noncomputable instance : Module (PowerSeries k)ᵐᵒᵖ (Tail k) :=
  letI : Module (PowerSeries k)ᵐᵒᵖ (Tail k) :=
    inferInstanceAs (Module (PowerSeries k)ᵐᵒᵖ (PowerSeries k))
  Module.compHom (Tail k) (RingHom.op (eps k))

theorem smul_def (a : PowerSeries k) (m : Tail k) : a • m = Tail.mk (a * m.val) := rfl

theorem op_smul_def (c : (PowerSeries k)ᵐᵒᵖ) (m : Tail k) :
    c • m = Tail.mk (m.val * eps k c.unop) := rfl

instance : SMulCommClass (PowerSeries k) (PowerSeries k)ᵐᵒᵖ (Tail k) where
  smul_comm a c m := by
    rw [op_smul_def, smul_def, smul_def, op_smul_def]
    simp only [Tail.val_mk]
    exact congrArg Tail.mk (mul_assoc _ _ _).symm

/-- **Lam's ring `k[[x]] ⊕ k[[x]]·y`** (Ex. 8.13), as a trivial extension. -/
abbrev Lam (k : Type u) [Field k] : Type u := TrivSqZeroExt (PowerSeries k) (Tail k)

/-- The element `a + b·y`. -/
def pair (a b : PowerSeries k) : Lam k := (a, Tail.mk b)

@[simp] theorem fst_pair (a b : PowerSeries k) : TrivSqZeroExt.fst (pair a b) = a := rfl
@[simp] theorem snd_val_pair (a b : PowerSeries k) :
    (TrivSqZeroExt.snd (pair a b)).val = b := rfl

/-- **`(a + by)(c + dy) = ac + (ad + b·c(0))y`** — Lam's multiplication, by `rfl`. -/
theorem pair_mul (a b c d : PowerSeries k) :
    pair a b * pair c d = pair (a * c) (a * d + b * eps k c) := rfl

theorem pair_add (a b c d : PowerSeries k) :
    pair a b + pair c d = pair (a + c) (b + d) := rfl

@[simp] theorem pair_zero : pair (0 : PowerSeries k) 0 = 0 := rfl

@[simp] theorem pair_one : pair (1 : PowerSeries k) 0 = 1 := rfl

theorem pair_eq_zero_iff {a b : PowerSeries k} : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [TrivSqZeroExt.ext_iff]
  exact Iff.rfl

theorem pair_inj {a b c d : PowerSeries k} : pair a b = pair c d ↔ a = c ∧ b = d := by
  rw [TrivSqZeroExt.ext_iff]
  exact Iff.rfl

/-- Every element of `Lam k` is `pair` of its own components — lets a proof about an arbitrary
element rewrite through `pair_mul`. -/
@[simp] theorem pair_fst_snd (x : Lam k) : pair x.fst x.snd.val = x := rfl

/-- `x ∈ R`. -/
noncomputable def xElt (k : Type u) [Field k] : Lam k := pair PowerSeries.X 0

/-- `y ∈ R`. -/
noncomputable def yElt (k : Type u) [Field k] : Lam k := pair 0 1

/-- **`y² = 0`.** -/
@[simp] theorem yElt_sq : yElt k * yElt k = 0 := by
  rw [yElt, pair_mul]
  simp

/-- **`yx = 0`.** -/
@[simp] theorem yElt_mul_xElt : yElt k * xElt k = 0 := by
  rw [yElt, xElt, pair_mul]
  simp

/-- **`x` is not a unit**: its `k⟦X⟧`-component `X` is not a unit in `k⟦X⟧`. Used by the
right co-Hopfian failure, `not_P_83_right_R_42`. -/
theorem not_isUnit_xElt : ¬ IsUnit (xElt k) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, xElt, fst_pair, PowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.constantCoeff_X]
  exact not_isUnit_zero

/-- **The right annihilator of `x` is trivial**: `x * (c + dy) = Xc + (Xd)y` and `X` is a
non-zero-divisor in `k⟦X⟧`. Used by the right co-Hopfian failure, `not_P_83_right_R_42`. -/
theorem eq_zero_of_xElt_mul_eq_zero {b : Lam k} (hb : xElt k * b = 0) : b = 0 := by
  rw [← pair_fst_snd b, xElt, pair_mul, pair_eq_zero_iff] at hb
  obtain ⟨hb1, hb2⟩ := hb
  simp only [zero_mul, add_zero] at hb2
  have hXne : (PowerSeries.X : PowerSeries k) ≠ 0 := PowerSeries.X_ne_zero
  have hbfst : b.fst = 0 := (mul_eq_zero.mp hb1).resolve_left hXne
  have hbsnd : b.snd.val = 0 := (mul_eq_zero.mp hb2).resolve_left hXne
  rw [← pair_fst_snd b, hbfst, hbsnd]
  rfl

/-- **`y·c(x) = c(0)·y`**, Lam's commutation rule. -/
theorem yElt_mul_pair (c : PowerSeries k) :
    yElt k * pair c 0 = pair (eps k c) 0 * yElt k := by
  rw [yElt, pair_mul, pair_mul]
  simp

theorem nontrivial : Nontrivial (Lam k) := inferInstance

end R_42

/-! ## The ring -/

/-- **DART `RING_000042`**: Lam's `R = k[[x]] ⊕ k[[x]]·y` with `y·c(x) = c(0)·y` and `y² = 0`. -/
@[implicit_reducible]
noncomputable def R_42 (prm : R_42.Param.{u}) : Type u := R_42.Lam prm.k

noncomputable instance (prm : R_42.Param.{u}) : Ring (R_42 prm) :=
  inferInstanceAs (Ring (R_42.Lam prm.k))

instance (prm : R_42.Param.{u}) : Nontrivial (R_42 prm) :=
  inferInstanceAs (Nontrivial (R_42.Lam prm.k))

/-- The class of `x` in `R`. -/
noncomputable def x_42 (prm : R_42.Param.{u}) : R_42 prm := R_42.xElt prm.k

/-- The class of `y` in `R`. -/
noncomputable def y_42 (prm : R_42.Param.{u}) : R_42 prm := R_42.yElt prm.k

theorem y_42_sq (prm : R_42.Param.{u}) : y_42 prm * y_42 prm = 0 := R_42.yElt_sq

theorem y_42_mul_x_42 (prm : R_42.Param.{u}) : y_42 prm * x_42 prm = 0 := R_42.yElt_mul_xElt

attribute [dart_ring] R_42

end DartLean
