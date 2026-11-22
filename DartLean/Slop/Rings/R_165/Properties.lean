module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_165.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Rings.R_112.Properties
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Localization.NonOreDomain

@[expose] public section

/-! # `R_165`: ring-property facts

Proofs of `P_m` facts about `R_165` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-! ### `RING_000165` (`ℚ⟨x, y⟩`) does not have stable range 1

DART's witness, verbatim: "use `X = 1 + x`, `A = 1 - x`, `B = x²`".  Indeed
`(1 + x)(1 - x) + x² = 1`, and `(1 - x) + Y x²` is never a unit: killing the second generator and
sending the first to `X` gives a ring hom onto `ℚ[X]`, under which the element becomes
`1 - X + s X²`, whose degree-`1` coefficient is `-1 ≠ 0`, so it is not a constant and hence not a
unit of `ℚ[X]`. -/

/-- `ℚ⟨x, y⟩ →+* ℚ[X]`: send the first generator to `X` and kill the second. -/
noncomputable def R_165ToPoly : R_165 →+* ℚ[X] :=
  (FreeAlgebra.lift ℚ (fun i : Fin 2 => if i = 0 then (X : ℚ[X]) else 0)).toRingHom

/-- The distinguished generator, as an element of `R_165`. -/
def g_165 : R_165 := FreeAlgebra.ι ℚ (0 : Fin 2)

theorem R_165ToPoly_g : R_165ToPoly g_165 = X := by
  change (FreeAlgebra.lift ℚ _) (FreeAlgebra.ι ℚ (0 : Fin 2)) = X
  rw [FreeAlgebra.lift_ι_apply]
  simp

/-- `PROP_000027` (stable range 1) fails for `RING_000165`. -/
@[dart_ring_property]
theorem not_P_27_R_165 : ¬ P_27 R_165 := by
  have key : ∀ s : ℚ[X], ¬ IsUnit (1 - X + s * X ^ 2) := by
    intro s hs
    have hdeg : (1 - X + s * X ^ 2 : ℚ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hs
    have hzero : (1 - X + s * X ^ 2 : ℚ[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_sub, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    norm_num at hzero
  refine StableRangeRefute.not_isStableRange1_of_hom R_165ToPoly
    (1 - g_165) (g_165 ^ 2) (1 + g_165) (by noncomm_ring) ?_
  intro s
  rw [map_sub, map_one, map_pow, R_165ToPoly_g]
  exact key s

end

section

namespace R_165.FreeAlgebraGrading

variable (k : Type*) [CommRing k] (X : Type*)

/-- The word-length coaction `ψ : k⟨X⟩ → k⟨X⟩[u]`, `x ↦ x·u` on generators. -/
noncomputable def psi : FreeAlgebra k X →ₐ[k] Polynomial (FreeAlgebra k X) :=
  FreeAlgebra.lift k fun i => Polynomial.monomial 1 (FreeAlgebra.ι k i)

theorem evalOne_psi (x : FreeAlgebra k X) : evalOne _ (psi k X x) = x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [psi, evalOne, Polynomial.eval₂RingHom']
  | grade1 i => rw [psi, FreeAlgebra.lift_ι_apply, evalOne_monomial]
  | mul p q hp hq => rw [map_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

theorem psi_coeff_zero (x : FreeAlgebra k X) :
    (psi k X x).coeff 0 = algebraMap k _ (FreeAlgebra.algebraMapInv x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [psi]
  | grade1 i =>
      rw [psi, FreeAlgebra.lift_ι_apply]
      simp [FreeAlgebra.algebraMapInv]
  | mul p q hp hq =>
      rw [map_mul, map_mul, Polynomial.mul_coeff_zero, hp, hq, map_mul]
  | add p q hp hq =>
      rw [map_add, map_add, Polynomial.coeff_add, hp, hq, map_add]

/-- **The word-length grading of a free algebra**, as a `Coaction`. -/
noncomputable def coaction : Coaction k (FreeAlgebra k X) where
  psi := (psi k X : FreeAlgebra k X →+* Polynomial (FreeAlgebra k X))
  eps := (FreeAlgebra.algebraMapInv : FreeAlgebra k X →ₐ[k] k)
  incl := algebraMap k (FreeAlgebra k X)
  evalOne_psi := evalOne_psi k X
  psi_coeff_zero := psi_coeff_zero k X

end R_165.FreeAlgebraGrading

/-- **`RING_000165` (`ℚ⟨x, y⟩`) is stably finite** (`PROP_000042`): it is connected-graded by word
length over the field `ℚ` (`Coaction.isStablyFiniteRing`). -/
@[dart_ring_property]
theorem P_42_R_165 : P_42 R_165 := by
  dsimp [P_42, R_165]
  exact (R_165.FreeAlgebraGrading.coaction ℚ (Fin 2)).isStablyFiniteRing

end

section

/-! ### `RING_000165 = ℚ⟨x,y⟩`: the left ideals `Rx` and `Ry` meet trivially

Every word in the support of `p * x` ends in the letter `x`, every word in the support of `q * y`
ends in `y`, so `p * x = q * y` forces both to vanish.  Via `NonOreDomain` this makes `R_165` not
(left) Ore (`P_94`, `P_69`), not duo (`P_84`), not uniform (`P_105`), of infinite uniform
dimension (`P_85`) and not Goldie (`P_86`). -/

namespace R_165

open MonoidAlgebra

/-- Every word in the support of `f * [i]` ends in `i`. -/
theorem mem_support_mul_single {f : DartLean.R_165.A} {i : Fin 2} {w : FreeMonoid (Fin 2)}
    (hw : w ∈ (f * single (FreeMonoid.of i) 1).coeff.support) :
    ∃ u : FreeMonoid (Fin 2), w = u * FreeMonoid.of i := by
  classical
  obtain ⟨u, _, v, hv, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hw)
  simp only [coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
  split_ifs at hv with hv'
  · exact ⟨u, by rw [hv']⟩
  · exact absurd rfl hv

theorem eq_zero_of_mul_eq {f g : DartLean.R_165.A}
    (h : f * single (FreeMonoid.of 0) 1 = g * single (FreeMonoid.of 1) 1) :
    g * single (FreeMonoid.of 1) 1 = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ : ((g * single (FreeMonoid.of 1) 1).coeff.support).Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hne (by ext1; exact h0)
  obtain ⟨u, rfl⟩ := mem_support_mul_single hw
  rw [← h] at hw
  obtain ⟨u', hu'⟩ := mem_support_mul_single hw
  have := congrArg (fun w => (FreeMonoid.toList w).reverse) hu'
  simp at this

end R_165

/-- The generators `x = gen 0`, `y = gen 1` of `R_165 = ℚ⟨x,y⟩`. -/
noncomputable def R_165.gen (i : Fin 2) : R_165 := FreeAlgebra.ι ℚ i

open R_165 MonoidAlgebra in
/-- In `ℚ⟨x,y⟩`, `p * x = q * y` forces `q * y = 0`. -/
theorem R_165.mul_eq_mul_eq_zero (p q : R_165)
    (h : p * R_165.gen 0 = q * R_165.gen 1) : q * R_165.gen 1 = 0 := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
  have he : ∀ i, e (R_165.gen i) = single (FreeMonoid.of i) 1 := fun i => by
    simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid, R_165.gen]
  have h' : e p * e (R_165.gen 0) = e q * e (R_165.gen 1) :=
    (map_mul e p _).symm.trans ((congrArg e h).trans (map_mul e q _))
  rw [he, he] at h'
  apply e.injective
  refine (map_mul e q _).trans ?_
  rw [he, eq_zero_of_mul_eq h']
  exact (map_zero e).symm

theorem R_165.gen_ne_zero (i : Fin 2) : R_165.gen i ≠ 0 :=
  FreeAlgebra.ι_ne_zero i

/-- `PROP_000094` (Ore) fails on the left for `RING_000165`: `Rx ∩ Ry = 0`. -/
@[dart_ring_property]
theorem not_P_94_left_R_165 : ¬ P_94.left R_165 :=
  NonOreDomain.not_P_94_left (R_165.gen_ne_zero 0) (R_165.gen_ne_zero 1) R_165.mul_eq_mul_eq_zero

end

section

/-- `PROP_000086` (Goldie) fails on the left for `RING_000165`: `Rx ∩ Ry = 0`
(`R_165.mul_eq_mul_eq_zero`, `NonOreDomain`). -/
@[dart_ring_property]
theorem not_P_86_left_R_165 : ¬ P_86.left R_165 :=
  NonOreDomain.not_P_86_left (R_165.gen_ne_zero 0) (R_165.gen_ne_zero 1)
    R_165.mul_eq_mul_eq_zero

end

section

/-! ### `RING_000165` is a free ideal ring

`R_165 = ℚ⟨x, y⟩` is the free associative algebra on two generators over `ℚ`.  Cohn's theorem
(*Free Ideal Rings and Localization in General Rings*, Theorem 2.5.3 together with
Theorem 2.4.6) says that a filtered ring satisfying the **weak algorithm** is a fir, and that
the free algebra satisfies the weak algorithm for its natural (degree) filtration.  Both halves
are proved in `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean` and `DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean`:

* `Filtration.free_of_hasWeakAlgorithm` — weak algorithm ⟹ every left ideal is free;
* `FA.hasWeakAlgorithm_filtration` — the free algebra satisfies the weak algorithm;
* `FA.invariantBasisNumber_fa` — unique rank, pulled back along the augmentation `FA.eps`.

`PROP_000093` is chiral (`symmetric: false` in DART), so both sides are needed.  The right-hand
side comes from the left-hand side through the word-reversal isomorphism
`freeAlgebraOpAlgEquiv : FreeAlgebra R X ≃ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ`; the free algebra, unlike a
general fir, *is* isomorphic to its opposite.
-/

@[dart_ring_property]
theorem P_93_left_R_165 : P_93.left R_165 :=
  P_93.well_defined
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).symm.toRingEquiv
    ⟨fun I => FA.free_of_ideal I, FA.invariantBasisNumber_fa⟩

@[dart_ring_property]
theorem P_93_right_R_165 : P_93.right R_165 :=
  P_93.well_defined (freeAlgebraOpAlgEquiv ℚ (Fin 2)).toRingEquiv P_93_left_R_165

end

section

@[dart_ring_property]
theorem P_149_R_165 : P_149 R_165 := by
  dsimp [P_149, R_165]
  have h1 : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

end

section

/-- The algebra hom into the opposite ring sending each generator to (the opposite of) itself;
its `unop` is a "word-reversal" anti-automorphism of `FreeAlgebra ℚ (Fin 2)`. -/
private noncomputable def R_165_rev : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] (FreeAlgebra ℚ (Fin 2))ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ (fun x => MulOpposite.op (FreeAlgebra.ι ℚ x))

private noncomputable def R_165_revFun (a : FreeAlgebra ℚ (Fin 2)) : FreeAlgebra ℚ (Fin 2) :=
  (R_165_rev a).unop

private theorem R_165_revFun_add (a b : FreeAlgebra ℚ (Fin 2)) :
    R_165_revFun (a + b) = R_165_revFun a + R_165_revFun b := by
  simp only [R_165_revFun, map_add, MulOpposite.unop_add]

private theorem R_165_revFun_mul (a b : FreeAlgebra ℚ (Fin 2)) :
    R_165_revFun (a * b) = R_165_revFun b * R_165_revFun a := by
  simp only [R_165_revFun, map_mul, MulOpposite.unop_mul]

private theorem R_165_revFun_invol (a : FreeAlgebra ℚ (Fin 2)) :
    R_165_revFun (R_165_revFun a) = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [R_165_revFun, R_165_rev]
  | grade1 x => simp [R_165_revFun, R_165_rev, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb => rw [R_165_revFun_mul, R_165_revFun_mul, ha, hb]
  | add a b ha hb => rw [R_165_revFun_add, R_165_revFun_add, ha, hb]

@[instance_reducible]
private noncomputable def R_165_revStarRing : StarRing (FreeAlgebra ℚ (Fin 2)) where
  star := R_165_revFun
  star_involutive := R_165_revFun_invol
  star_mul := R_165_revFun_mul
  star_add := R_165_revFun_add

@[dart_ring_property]
theorem P_163_R_165 : P_163 R_165 := by
  dsimp [P_163, R_165]
  exact ⟨R_165_revStarRing⟩

end

end DartLean
