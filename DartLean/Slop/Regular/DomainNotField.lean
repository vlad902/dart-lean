module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.RingProperties.P_151.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

universe u

namespace DartLean

/-! # Refutations that come from "a domain which is not a field", and from regular non-units

Two small toolkits used all over the infinite-product rings (`RING_000104` `∏ ℚ[[X,Y]]`,
`RING_000105` `Ẑ = ∏_p ℤ_p`, …):

* several element-level regularity properties collapse to "field" on a domain — `P_46`
  (π-regular, `isField_of_P_46_of_isDomain` in `DartLean/Slop/Triangular/TriangularCornerReflect.lean`),
  `P_14` (von Neumann regular) and `P_151` (periodic).  So *any* domain that is not a field refutes all three, and by corner descent
  (`DartLean/Slop/Products/PiFactor.lean`) so does any product having such a factor.

  In particular this settles `P_151` **without** the false shortcut "finite ⟹ periodic": the
  argument here is `xⁿ = x`, `n > 1`, in a domain forces `x = 0` or `x` a unit.

* `P_83` (co-Hopfian) fails exactly when some element is left-regular but not a unit, and such
  an element in one factor of a product produces one in the product.  Conversely a **commutative**
  self-injective ring is co-Hopfian, which turns any regular non-unit into a refutation of `P_80`
  as well.
-/

section DomainField

variable (R : Type u) [CommRing R] [IsDomain R]

/-- **A von Neumann regular domain is a field.**  `x = x y x` cancels to `y x = 1`. -/
theorem isField_of_P_14_of_isDomain (h : P_14 R) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨y, hy⟩ := h a
  have h1 : a * (y * a) = a * 1 := by rw [mul_one, ← mul_assoc]; exact hy.symm
  exact ⟨y, by rw [mul_comm]; exact mul_left_cancel₀ ha h1⟩

/-- A domain that is not a field is not von Neumann regular. -/
theorem not_P_14_of_isDomain_of_not_isField (h : ¬ IsField R) : ¬ P_14 R :=
  fun hp => h (isField_of_P_14_of_isDomain R hp)

/-- **A periodic domain is a field.**  From `a ^ (m+1) = a` with `m ≥ 1` and `a ≠ 0`, cancelling
`a` in the domain gives `a ^ m = 1`, so `a` is a unit.

Note this is the *only* route available: "finite ⟹ periodic" is false, and periodicity of a
domain has to be broken by an explicit non-unit, not by a cardinality argument. -/
theorem isField_of_P_151_of_isDomain (h : P_151 R) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨n, hn, hx⟩ := h a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h1 : a * (a ^ m - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ']
    exact sub_eq_zero.mpr hx
  have h2 : a ^ m = 1 := by
    rcases mul_eq_zero.mp h1 with h' | h'
    · exact absurd h' ha
    · exact sub_eq_zero.mp h'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨a ^ k, by rw [← pow_succ']; exact h2⟩

/-- A domain that is not a field is not periodic. -/
theorem not_P_151_of_isDomain_of_not_isField (h : ¬ IsField R) : ¬ P_151 R :=
  fun hp => h (isField_of_P_151_of_isDomain R hp)

end DomainField

section CoHopfian

/-- **A left-regular non-unit refutes `P_83`** (co-Hopfian). -/
theorem not_P_83_of_regular_nonunit {R : Type u} [Ring R] {x : R}
    (hreg : ∀ y : R, y * x = 0 → y = 0) (hnu : ¬ IsUnit x) : ¬ P_83.left R :=
  fun h => hnu (h x hreg)

/-- A nonzero non-unit of a domain is a left-regular non-unit, so a domain that is not a field
is not co-Hopfian. -/
theorem not_P_83_of_isDomain_of_not_isUnit {R : Type u} [CommRing R] [IsDomain R] {x : R}
    (hx : x ≠ 0) (hnu : ¬ IsUnit x) : ¬ P_83.left R :=
  not_P_83_of_regular_nonunit (fun _ hy => by
    rcases mul_eq_zero.mp hy with h | h
    · exact h
    · exact absurd h hx) hnu

/-- **A commutative self-injective ring is co-Hopfian.**  `isUnit_of_leftAnn_eq_bot` needs
Dedekind finiteness, which is free in a commutative ring, and P-injectivity, which is a
consequence of self-injectivity. -/
theorem P_83_left_of_injective_of_comm (R : Type u) [CommRing R] (h : Module.Injective R R) :
    P_83.left R := by
  have hdf : IsDedekindFiniteMonoid R := ⟨fun {a b} hab => by rwa [mul_comm]⟩
  exact fun _ hx => isUnit_of_leftAnn_eq_bot hdf (pInjective_of_injective h) hx

/-- **A commutative ring with a regular non-unit is not self-injective.**  This is the negative
half of `LOG_000235` specialized to the commutative case, where the two-sidedness of Utumi's
hypothesis is automatic. -/
theorem not_P_80_left_of_not_P_83_of_comm (R : Type u) [CommRing R] (h : ¬ P_83.left R) :
    ¬ P_80.left R :=
  fun hp => h (P_83_left_of_injective_of_comm R hp)

end CoHopfian

section Pi

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **A regular non-unit in one factor gives a regular non-unit in the product**, so a product
with a non-co-Hopfian factor of this shape is not co-Hopfian.

The witness is `Function.update 1 i₀ x`: it is left-regular because every other coordinate is
`1`, and it is not a unit because its `i₀` coordinate is not. -/
theorem not_P_83_pi (i₀ : ι) {x : R i₀} (hreg : ∀ y : R i₀, y * x = 0 → y = 0)
    (hnu : ¬ IsUnit x) : ¬ P_83.left (∀ j, R j) := by
  classical
  set z : ∀ j, R j := Function.update (1 : ∀ j, R j) i₀ x with hz
  have hzi : z i₀ = x := by simp [hz]
  have hzj : ∀ j, j ≠ i₀ → z j = 1 := fun j hj => by simp [hz, hj]
  refine not_P_83_of_regular_nonunit (x := z) (fun y hy => ?_) (fun hu => ?_)
  · funext j
    have hj := congrFun hy j
    simp only [Pi.mul_apply, Pi.zero_apply] at hj
    rcases eq_or_ne j i₀ with rfl | hne
    · rw [hzi] at hj
      exact hreg (y j) hj
    · rw [hzj j hne, mul_one] at hj
      exact hj
  · exact hnu (hzi ▸ hu.map (Pi.evalRingHom R i₀))

end Pi

end DartLean
