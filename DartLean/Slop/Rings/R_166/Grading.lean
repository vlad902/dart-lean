module

public import DartLean.Slop.Rings.R_166.Def
public import DartLean.RingProperty
public import Mathlib.Algebra.Star.Free
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace DartLean

open Polynomial

/-! # Degree tools for `R_166 = ℤ⟨x₀, x₁, …⟩`

* `R_166.hom`: the homogenisation `xᵢ ↦ xᵢ t`, `ℤ⟨x⟩ → ℤ⟨x⟩[t]` (`t` central); `natDegree`
  of `hom r` is the degree of `r` and its leading coefficient is the top homogeneous component.
  It is injective (evaluate at `t = 1`, `eval_one_hom`), so on the domain `ℤ⟨x⟩` degrees add
  (`natDegree_hom_mul`) and leading coefficients multiply.
* A degree-`0` element is an integer (`eq_algebraMap_of_natDegree_eq_zero`).
* Words ending in different letters are independent: `∑ₙ hₙ xₙ = 0 ⟹ hₙ = 0`
  (`eq_zero_of_sum_mul_x_eq_zero`), via the monoid-algebra model.
* `R_166.starEquiv`: word reversal as a ring isomorphism `R_166 ≃+* R_166ᵐᵒᵖ`, which moves every
  left-handed property to the right (`right_of_left`). -/

namespace R_166

/-- The free generator `xᵢ`. -/
noncomputable def x (i : ℕ) : FreeAlgebra ℤ ℕ := FreeAlgebra.ι ℤ i

/-- Homogenisation `xᵢ ↦ xᵢ t`. -/
noncomputable def hom : FreeAlgebra ℤ ℕ →ₐ[ℤ] (FreeAlgebra ℤ ℕ)[X] :=
  FreeAlgebra.lift ℤ fun i => C (x i) * X

theorem x_ne_zero (i : ℕ) : x i ≠ 0 := FreeAlgebra.ι_ne_zero i

theorem hom_x (i : ℕ) : hom (x i) = C (x i) * X := by
  simp [hom, x]

/-- Evaluation at the central element `t = 1`. -/
noncomputable def ev1 : (FreeAlgebra ℤ ℕ)[X] →+* FreeAlgebra ℤ ℕ :=
  eval₂RingHom' (RingHom.id _) 1 fun a => Commute.one_right a

theorem ev1_comp_hom : ev1.comp hom.toRingHom = RingHom.id _ := by
  have : (ev1.comp hom.toRingHom).toIntAlgHom = AlgHom.id ℤ (FreeAlgebra ℤ ℕ) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change ev1 (hom (x i)) = x i
    rw [hom_x]
    simp [ev1]
  exact congrArg AlgHom.toRingHom this

theorem eval_one_hom (r : FreeAlgebra ℤ ℕ) : ev1 (hom r) = r :=
  congrArg (fun φ : FreeAlgebra ℤ ℕ →+* FreeAlgebra ℤ ℕ => φ r) ev1_comp_hom

theorem hom_injective : Function.Injective hom := fun a b h => by
  rw [← eval_one_hom a, ← eval_one_hom b, h]

theorem hom_ne_zero {r : FreeAlgebra ℤ ℕ} (hr : r ≠ 0) : hom r ≠ 0 := fun h =>
  hr (hom_injective (by rw [h, map_zero]))

theorem natDegree_hom_mul {a b : FreeAlgebra ℤ ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (hom (a * b)).natDegree = (hom a).natDegree + (hom b).natDegree := by
  rw [map_mul, natDegree_mul (hom_ne_zero ha) (hom_ne_zero hb)]

theorem leadingCoeff_hom_mul (a b : FreeAlgebra ℤ ℕ) :
    (hom (a * b)).leadingCoeff = (hom a).leadingCoeff * (hom b).leadingCoeff := by
  rw [map_mul, leadingCoeff_mul]

theorem natDegree_hom_x (i : ℕ) : (hom (x i)).natDegree = 1 := by
  rw [hom_x, natDegree_C_mul_X]
  exact FreeAlgebra.ι_ne_zero i

theorem leadingCoeff_hom_x (i : ℕ) : (hom (x i)).leadingCoeff = x i := by
  rw [hom_x, leadingCoeff_C_mul_X]

theorem constantCoeff_comp_hom :
    (constantCoeff : (FreeAlgebra ℤ ℕ)[X] →+* _).comp hom.toRingHom =
      (algebraMap ℤ (FreeAlgebra ℤ ℕ)).comp
        (FreeAlgebra.algebraMapInv : FreeAlgebra ℤ ℕ →ₐ[ℤ] ℤ).toRingHom := by
  have : ((constantCoeff : (FreeAlgebra ℤ ℕ)[X] →+* _).comp hom.toRingHom).toIntAlgHom =
      ((algebraMap ℤ (FreeAlgebra ℤ ℕ)).comp
        (FreeAlgebra.algebraMapInv : FreeAlgebra ℤ ℕ →ₐ[ℤ] ℤ).toRingHom).toIntAlgHom := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change constantCoeff (hom (x i)) =
      algebraMap ℤ (FreeAlgebra ℤ ℕ) (FreeAlgebra.algebraMapInv (x i))
    rw [hom_x]
    simp [x, FreeAlgebra.algebraMapInv]
  exact congrArg AlgHom.toRingHom this

/-- A degree-`0` element of `ℤ⟨x⟩` is an integer. -/
theorem eq_algebraMap_of_natDegree_eq_zero {c : FreeAlgebra ℤ ℕ}
    (h : (hom c).natDegree = 0) :
    c = algebraMap ℤ (FreeAlgebra ℤ ℕ) (FreeAlgebra.algebraMapInv c) := by
  have h1 := eq_C_of_natDegree_eq_zero h
  have h2 : (hom c).coeff 0 = algebraMap ℤ _ (FreeAlgebra.algebraMapInv c) := by
    have := congrArg (fun φ : FreeAlgebra ℤ ℕ →+* FreeAlgebra ℤ ℕ => φ c) constantCoeff_comp_hom
    simpa using this
  rw [← eval_one_hom c, h1, h2]
  simp [ev1]

/-! ### Words ending in different letters -/

/-- The monoid-algebra model. -/
noncomputable abbrev e : FreeAlgebra ℤ ℕ ≃ₐ[ℤ] MonoidAlgebra ℤ (FreeMonoid ℕ) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem e_x (i : ℕ) : e (x i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
  change (FreeAlgebra.lift ℤ fun j => MonoidAlgebra.single (FreeMonoid.of j) 1) (FreeAlgebra.ι ℤ i) = _
  rw [FreeAlgebra.lift_ι_apply]

theorem of_ne_of_mul (d w : FreeMonoid ℕ) {n m : ℕ} (h : n ≠ m) :
    d * FreeMonoid.of n ≠ w * FreeMonoid.of m := fun hc => by
  have := congrArg FreeMonoid.toList hc
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this
  exact h (List.singleton_inj.mp (List.append_inj' this rfl).2)

/-- The coefficient of `w xₘ` in `∑ₙ hₙ xₙ` is the coefficient of `w` in `hₘ`. -/
theorem coeff_sum_mul_x (F : Finset ℕ) (h : ℕ → FreeAlgebra ℤ ℕ) {m : ℕ} (hm : m ∈ F)
    (w : FreeMonoid ℕ) :
    (e (∑ n ∈ F, h n * x n)).coeff (w * FreeMonoid.of m) = (e (h m)).coeff w := by
  classical
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · rw [show e (h m * x m) = e (h m) * e (x m) from map_mul e _ _, e_x,
      MonoidAlgebra.coeff_mul_single_mul, mul_one]
  · intro n _ hnm
    rw [show e (h n * x n) = e (h n) * e (x n) from map_mul e _ _, e_x]
    exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d => of_ne_of_mul d w hnm
  · intro hmF
    exact absurd hm hmF

theorem eq_zero_of_sum_mul_x_eq_zero (F : Finset ℕ) (h : ℕ → FreeAlgebra ℤ ℕ)
    (hsum : ∑ n ∈ F, h n * x n = 0) {m : ℕ} (hm : m ∈ F) : h m = 0 := by
  apply e.injective
  rw [map_zero]
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [← coeff_sum_mul_x F h hm w, hsum, map_zero]
  rfl

/-! ### Word reversal -/

/-- Word reversal, as a ring isomorphism onto the opposite ring. -/
noncomputable def starEquiv : R_166 ≃+* R_166ᵐᵒᵖ :=
  letI : StarRing R_166 := inferInstanceAs (StarRing (FreeAlgebra ℤ ℕ))
  starRingEquiv

end R_166

/-- Every left-handed property of `R_166` holds on the right (word reversal). -/
theorem R_166.right_of_left {P : RingProperty} (h : P.left R_166) : P.right R_166 :=
  P.well_defined R_166.starEquiv h

/-- Every right-handed property of `R_166` holds on the left (word reversal). -/
theorem R_166.left_of_right {P : RingProperty} (h : P.right R_166) : P.left R_166 :=
  P.well_defined R_166.starEquiv.symm h

end DartLean
