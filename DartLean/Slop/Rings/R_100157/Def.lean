module

public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Slop.Triangular.TriangularSerial
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.GroupTheory.GroupAction.Ring

/-!
# A left Ore triangular ring with a non-Ore corner

Let `A` be a domain which is a `ℚ`-algebra, and let `N = ∏_{a ∈ A} A / A a` (a left `A`-module,
and a `ℚ`-vector space on the right).  In the triangular ring `T = [[A, N], [0, ℚ]]`
**every regular element is a unit** (`isUnit_of_mem_nonZeroDivisors`):

* for `x = [[a, n], [0, q]]` with `q = 0`, `E₂₂ · x = 0`;
* if `a` is not a unit of `A`, then `1 ∉ A a` (a one-sided inverse in a domain is two-sided), so
  the element `m ∈ N` with `[1]` in the `a`-th slot is nonzero and `a · m = 0`, whence
  `x · [[0, m], [0, 0]] = 0`;
* otherwise the diagonal of `x` is a unit, so `x` is a unit.

Hence `nonZeroDivisors T` consists of units and `T` is trivially (left) Ore (`P_94_left`), while
its corner `E₁₁ T E₁₁ ≅ A` (`Triangular.cornerOf_A`) can be a non-Ore domain such as
`ℚ⟨x, y⟩` (`RING_000165`).  This is the witness for `¬ MP_7 P_94`; compare A. W. Chatters,
*Three examples concerning the Ore condition in Noetherian rings*, Proc. Edinburgh Math. Soc. 23
(1980) 187–192, Example 2.2, where the extra off-diagonal annihilators likewise make regularity in
the big ring strictly stronger than in the corner.
-/

@[expose] public section

namespace DartLean

namespace R_100157

open Triangular

universe u

variable (A : Type u) [Ring A] [Algebra ℚ A]

/-- The left `A`-module `∏_{a ∈ A} A / A a`. -/
def Mod : Type u := (a : A) → A ⧸ Submodule.span A {a}

instance : AddCommGroup (Mod A) :=
  inferInstanceAs (AddCommGroup ((a : A) → A ⧸ Submodule.span A {a}))

instance : Module A (Mod A) := inferInstanceAs (Module A ((a : A) → A ⧸ Submodule.span A {a}))

/-- The (central) `ℚ`-vector space structure of `Mod A`. -/
instance instModuleRat : Module ℚ (Mod A) :=
  inferInstanceAs (Module ℚ ((a : A) → A ⧸ Submodule.span A {a}))

instance : SMulCommClass A ℚ (Mod A) :=
  inferInstanceAs (SMulCommClass A ℚ ((a : A) → A ⧸ Submodule.span A {a}))

/-- `ℚ` acts on the right of `Mod A` through its (commutative) scalar action. -/
instance : Module ℚᵐᵒᵖ (Mod A) :=
  Module.compHom (Mod A) (RingEquiv.toOpposite ℚ).symm.toRingHom

instance : SMulCommClass A ℚᵐᵒᵖ (Mod A) :=
  ⟨fun a q m => smul_comm a (MulOpposite.unop q) m⟩

variable {A}

omit [Algebra ℚ A] in
/-- In a domain, a non-unit `a` kills a nonzero element of `Mod A`. -/
theorem exists_smul_eq_zero [IsDomain A] {a : A} (ha : ¬ IsUnit a) :
    ∃ m : Mod A, m ≠ 0 ∧ a • m = 0 := by
  classical
  let m : Mod A := Pi.single (M := fun b : A => A ⧸ Submodule.span A {b}) a
    (Submodule.Quotient.mk 1)
  refine ⟨m, fun h => ?_, ?_⟩
  · have h1 := congrFun h a
    change Pi.single (M := fun b : A => A ⧸ Submodule.span A {b}) a
      (Submodule.Quotient.mk 1) a = 0 at h1
    rw [Pi.single_eq_same, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    rw [smul_eq_mul] at hc
    have ha0 : a ≠ 0 := by rintro rfl; simp at hc
    have hac : a * c = 1 := by
      have : (a * c - 1) * a = 0 := by rw [sub_mul, mul_assoc, hc, mul_one, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ha0)
    exact ha ⟨⟨a, c, hac, hc⟩, rfl⟩
  · funext b
    change a • Pi.single (M := fun b : A => A ⧸ Submodule.span A {b}) a
      (Submodule.Quotient.mk 1) b = 0
    by_cases hb : b = a
    · subst hb
      rw [Pi.single_eq_same, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        smul_eq_mul, mul_one]
      exact Submodule.mem_span_singleton_self b
    · rw [Pi.single_eq_of_ne hb, smul_zero]

/-- **Every regular element of `T = [[A, Mod A], [0, ℚ]]` is a unit.** -/
theorem isUnit_of_mem_nonZeroDivisors [IsDomain A] {x : Triangular A ℚ (Mod A)}
    (hx : x ∈ nonZeroDivisors (Triangular A ℚ (Mod A))) : IsUnit x := by
  rw [mem_nonZeroDivisors_iff] at hx
  obtain ⟨hl, hr⟩ := hx
  rw [← mk_fst_snd x] at hl hr ⊢
  set a := x.fst.1
  set q := x.fst.2
  set n := x.snd.val
  have hq : q ≠ 0 := by
    rintro hq0
    have h := hr eB (by rw [eB, mk_mul_mk, hq0]; simp)
    rw [eB, mk_eq_zero_iff] at h
    exact one_ne_zero h.2.1
  have ha : IsUnit a := by
    by_contra ha
    obtain ⟨m, hm, ham⟩ := exists_smul_eq_zero ha
    have h := hl (off m) (by rw [off, mk_mul_mk]; simp [ham])
    exact hm (off_eq_zero_iff.mp h)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_mk, Prod.isUnit_iff]
  exact ⟨ha, hq.isUnit⟩

/-- A submonoid of units is an Ore set. -/
@[instance_reducible]
noncomputable def oreSetOfIsUnit {R : Type*} [Monoid R] (S : Submonoid R)
    (hS : ∀ s ∈ S, IsUnit s) : OreLocalization.OreSet S where
  ore_right_cancel r₁ r₂ s h := ⟨1, by
    obtain ⟨u, hu⟩ := hS s s.property
    have := congrArg (· * (↑u⁻¹ : R)) h
    simp only [mul_assoc, ← hu, Units.mul_inv, mul_one] at this
    simp [this]⟩
  oreNum r s := r * ↑(hS s s.property).unit⁻¹
  oreDenom _ _ := 1
  ore_eq r s := by
    rw [mul_assoc]
    change (1 : R) * r = r * ((↑(hS s s.property).unit⁻¹ : R) * ↑(hS s s.property).unit)
    rw [Units.inv_mul, one_mul, mul_one]

/-- **`T = [[A, Mod A], [0, ℚ]]` is (left) Ore**: its regular elements are all units. -/
theorem P_94_left [IsDomain A] : P_94.left (Triangular A ℚ (Mod A)) :=
  ⟨oreSetOfIsUnit _ fun _ hs => isUnit_of_mem_nonZeroDivisors hs⟩

end R_100157

end DartLean
