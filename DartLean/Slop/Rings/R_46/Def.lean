module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Rings.R_69.Def
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

/-! # `RING_000046` — Varadarajan's left-not-right coHopfian ring

DART: *the ring is* `[[F₂, F₂], [0, ℤ_(2)]]` *where the field of two elements `F₂` is given the
natural right `ℤ_(2)`-module structure by localizing `ℤ` at the prime ideal `(2)`.*

`ℤ_(2)` is `DartLean/Slop/Rings/R_69/Def.lean`'s `R_69`, and the right action of `ℤ_(2)` on `F₂`
is through the residue map `ℤ_(2) → ℤ_(2)/(2) = F₂`, built here as `R_46.residue`: `ℤ_(2)` is the
localization of `ℤ` at `(2)`, and an odd integer is a unit mod `2`, so `IsLocalization.lift`
factors `ℤ → F₂` through `ℤ_(2)`.  (This is exactly DART's "reduce numerator and denominator mod
`2`", which is well defined because every denominator is odd.)

The triangular ring itself is the `Triangular` recipe of `DartLean/Slop/Triangular/TriangularRing.lean`.

DART records no subsets for this ring; its recorded dimensions are cardinality `ℵ₀`
(`R_46_card_eq`) and composition length `∞`.  `is_commutative = false` is
`R_46_not_forall_mul_comm`.
-/

/-- Every odd integer is a unit mod `2`. -/
theorem R_46_isUnit_of_mem_primeCompl (y : m_69.primeCompl) :
    IsUnit ((Int.castRingHom (ZMod 2)) (y : ℤ)) := by
  have hy : ¬ ((2 : ℤ) ∣ (y : ℤ)) := by
    intro h
    exact y.property (Ideal.mem_span_singleton.mpr h)
  have hne : ((y : ℤ) : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hy
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [show ((Int.castRingHom (ZMod 2)) (y : ℤ)) = ((y : ℤ) : ZMod 2) from rfl, h1 _ hne]
  exact isUnit_one

/-- **The residue map `ℤ_(2) → F₂`.**  `ℤ → F₂` sends every odd integer to a unit, so it factors
through the localization `ℤ_(2)`. -/
noncomputable def R_46residue : R_69 →+* ZMod 2 :=
  IsLocalization.lift (M := m_69.primeCompl) (S := R_69) (g := Int.castRingHom (ZMod 2))
    R_46_isUnit_of_mem_primeCompl

/-- `ℤ_(2)ᵐᵒᵖ → F₂`, the residue map read on the opposite ring (`ℤ_(2)` is commutative). -/
noncomputable def R_46residueOp : R_69ᵐᵒᵖ →+* ZMod 2 :=
  R_46residue.comp ((RingEquiv.toOpposite R_69).symm : R_69ᵐᵒᵖ →+* R_69)

/-- The off-diagonal entry of `RING_000046`: `F₂`, as an `(F₂, ℤ_(2))`-bimodule. -/
def R_46N : Type := ZMod 2

namespace R_46N

instance : AddCommGroup R_46N := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Module (ZMod 2) R_46N := inferInstanceAs (Module (ZMod 2) (ZMod 2))
instance : Fintype R_46N := inferInstanceAs (Fintype (ZMod 2))
instance : Countable R_46N := inferInstanceAs (Countable (ZMod 2))
instance : Nontrivial R_46N := inferInstanceAs (Nontrivial (ZMod 2))

/-- Read an element of `F₂` as an off-diagonal entry. -/
def of (q : ZMod 2) : R_46N := q

/-- Read an off-diagonal entry as an element of `F₂`. -/
def val (n : R_46N) : ZMod 2 := n

@[simp] theorem val_of (q : ZMod 2) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_46N) : of (val n) = n := rfl

/-- The right `ℤ_(2)`-action on `F₂`, through the residue map. -/
noncomputable instance : Module R_69ᵐᵒᵖ R_46N := Module.compHom (ZMod 2) R_46residueOp

instance : SMulCommClass (ZMod 2) R_69ᵐᵒᵖ R_46N := by
  refine ⟨fun a b n => ?_⟩
  change (a * (R_46residueOp b * val n) : ZMod 2) = R_46residueOp b * (a * val n)
  ring

end R_46N

/-- **DART's `RING_000046`**: the triangular ring `[[F₂, F₂], [0, ℤ_(2)]]`. -/
@[implicit_reducible]
noncomputable def R_46 := Triangular (ZMod 2) R_69 R_46N

noncomputable instance : Ring R_46 := inferInstanceAs (Ring (Triangular (ZMod 2) R_69 R_46N))

instance : Nontrivial R_46 :=
  inferInstanceAs (Nontrivial (Triangular (ZMod 2) R_69 R_46N))

instance : Countable R_46 := inferInstanceAs (Countable ((ZMod 2 × R_69) × R_46N))

instance : Infinite R_46 := inferInstanceAs (Infinite ((ZMod 2 × R_69) × R_46N))

namespace R_46

/-- The matrix `[[a, n], [0, b]]` with `a, n : F₂` and `b : ℤ_(2)`. -/
noncomputable def mk (a : ZMod 2) (b : R_69) (n : ZMod 2) : R_46 :=
  Triangular.mk a b (R_46N.of n)

theorem mk_eq_mk_iff {a a' n n' : ZMod 2} {b b' : R_69} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  rw [mk, mk, Triangular.mk_eq_mk_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => congrArg R_46N.val h, fun h => congrArg R_46N.of h⟩

theorem mk_mul_mk (a a' n n' : ZMod 2) (b b' : R_69) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') (a * n' + n * R_46residue b') := by
  change (Triangular.mk a b (R_46N.of n) * Triangular.mk a' b' (R_46N.of n') :
      Triangular (ZMod 2) R_69 R_46N) = _
  rw [Triangular.mk_mul_mk]
  refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
  change (a * n' + R_46residueOp (MulOpposite.op b') * n : ZMod 2)
    = a * n' + n * R_46residue b'
  rw [mul_comm n]
  rfl

end R_46

/-- `R_46` is not commutative — DART's `is_commutative = false`. -/
theorem R_46_not_forall_mul_comm : ¬ ∀ x y : R_46, x * y = y * x :=
  Triangular.not_forall_mul_comm (A := ZMod 2) (B := R_69) (N := R_46N)

attribute [dart_ring] R_46

end DartLean
