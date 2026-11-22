module

public import DartLean.Slop.Socle.MarkovMaxPICenter
public import DartLean.Slop.PI.PITNilpotent
public import DartLean.Slop.RingTheorems.T_100180
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingProperties.P_51.Def

@[expose] public section

universe u

namespace DartLean

/-! # Markov 1981: T_100100 / T_100101 / T_100165 reduced to the central-polynomial core

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242.

Everything in Markov's Theorem 1.5 and Corollary 1.8 that does **not** need a Kaplansky (central)
polynomial is proved in `MarkovMaxPI.lean` / `MarkovMaxPICenter.lean`.  What remains is a single
"core" pair of statements, Markov's Lemmas 2.3–2.5 and 2.7 (induction on PI degree, Kaplansky
polynomial, Azumaya algebras, localization of the regular centre):

* `CoreMax`  — a semiprime PI ring satisfying condition (4) is a **left** max ring (Lemma 2.5);
* `CoreSPR`  — a semiprime PI ring satisfying condition (4) is strongly π-regular
  (Lemma 2.7, (4) ⟹ (6)).

This file proves that these two statements imply the DaRT entries:

* `P_148_right_iff_P_45_of_core`  — **T_100100** (semiprime PI: right max ⟺ strongly π-regular);
* `P_148_right_iff_P_46_of_core`  — **T_100101** (semiprime PI: right max ⟺ π-regular);
* `P_148_right_iff_left_of_core`  — **T_100165** (PI: right max ⟺ left max, Markov Cor. 1.8), which
  needs only `CoreMax`; its non-semiprime part is Thm 1.4 (`MarkovMaxPI.P_148_left_iff`) plus
  Prop. 1.7 (`P_97_right_iff_left_of_P_51`).

Once `CoreMax`/`CoreSPR` are proved, the `T_` files are one-liners. -/

namespace MarkovMaxPI

/-- **The remaining core, part 1** (Markov Lemma 2.5): semiprime PI + condition (4) ⟹ left max. -/
def CoreMax : Prop :=
  ∀ (R : Type u) [Ring R], P_11 R → P_51 R → CenterRegularQuot R → P_148.left R

/-- **The remaining core, part 2** (Markov Lemma 2.7, (4) ⟹ (6)): semiprime PI + condition (4) ⟹
strongly π-regular. -/
def CoreSPR : Prop :=
  ∀ (R : Type u) [Ring R], P_11 R → P_51 R → CenterRegularQuot R → P_45 R

variable {R : Type u} [Ring R]

/-- Condition (4) transports along ring isomorphisms. -/
theorem CenterRegularQuot.of_ringEquiv {S : Type u} [Ring S] (e : R ≃+* S)
    (h : CenterRegularQuot R) : CenterRegularQuot S := fun A _ f hf hA =>
  h A (f.comp e.toRingHom) (hf.comp e.surjective) hA

/-- Condition (4) passes to `Rᵐᵒᵖ`. -/
theorem CenterRegularQuot.op (h : CenterRegularQuot R) : CenterRegularQuot Rᵐᵒᵖ :=
  CenterRegularQuot.of_op (R := Rᵐᵒᵖ) (h.of_ringEquiv (RingEquiv.opOp R))

/-- `CoreMax` gives right max rings too. -/
theorem P_148_right_of_coreMax (core : CoreMax.{u}) (h11 : P_11 R) (h51 : P_51 R)
    (h4 : CenterRegularQuot R) : P_148.right R :=
  core Rᵐᵒᵖ (P_11.symmetric h11) (P_51.symmetric h51) h4.op

/-- **Markov Thm 1.5 (1) ⟺ (2) for semiprime PI rings, modulo `CoreMax`.** -/
theorem P_148_right_iff_left_of_semiprime_of_core (core : CoreMax.{u}) (h11 : P_11 R)
    (h51 : P_51 R) : P_148.right R ↔ P_148.left R :=
  ⟨fun h => core R h11 h51 (centerRegularQuot_of_P_148_right h),
    fun h => P_148_right_of_coreMax core h11 h51 (centerRegularQuot_of_P_148_left h)⟩

/-- **T_100100 modulo the core**: semiprime PI: right max ⟺ strongly π-regular. -/
theorem P_148_right_iff_P_45_of_core (coreM : CoreMax.{u}) (coreS : CoreSPR.{u})
    (h11 : P_11 R) (h51 : P_51 R) : P_148.right R ↔ P_45 R :=
  ⟨fun h => coreS R h11 h51 (centerRegularQuot_of_P_148_right h),
    fun h => P_148_right_of_coreMax coreM h11 h51 (centerRegularQuot_of_P_45 h)⟩

/-- **T_100101 modulo the core**: semiprime PI: right max ⟺ π-regular. -/
theorem P_148_right_iff_P_46_of_core (coreM : CoreMax.{u}) (coreS : CoreSPR.{u})
    (h11 : P_11 R) (h51 : P_51 R) : P_148.right R ↔ P_46 R :=
  ⟨fun h => T_125 (coreS R h11 h51 (centerRegularQuot_of_P_148_right h)),
    fun h => P_148_right_of_coreMax coreM h11 h51 (centerRegularQuot_of_P_46 h)⟩

/-- `R ⧸ J(R)` is semiprime (no PI needed): `ā R̄ ā = 0` makes `R̄ ā` a nil left ideal. -/
theorem P_11_quotient_jacobson : P_11 (R ⧸ Ring.jacobson R) := by
  intro a ha
  have hJ : Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := Ring.jacobson_quotient_jacobson R
  have hmem : a ∈ Ring.jacobson (R ⧸ Ring.jacobson R) := by
    refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := Ideal.span {a}) ?_ (Ideal.subset_span rfl)
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc a, ha, mul_zero]⟩
  rw [hJ] at hmem
  exact (Submodule.mem_bot _).1 hmem

/-- **Markov Cor. 1.8, right ⟹ left, modulo `CoreMax`** (a PI right max ring is left max). -/
theorem P_148_left_of_right_of_core (core : CoreMax.{u}) (h51 : P_51 R)
    (h : P_148.right R) : P_148.left R := by
  have hq : P_148.right (R ⧸ Ring.jacobson R) :=
    P_148_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h
  have h51q : P_51 (R ⧸ Ring.jacobson R) :=
    P_51_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h51
  have hql : P_148.left (R ⧸ Ring.jacobson R) :=
    core _ P_11_quotient_jacobson h51q (centerRegularQuot_of_P_148_right hq)
  have hT : P_97.left R := (P_97_right_iff_left_of_P_51 h51).mp (T_388 h)
  exact P_148_left_of_quotient_jacobson hql hT

/-- **T_100165 modulo `CoreMax`** (Markov Cor. 1.8): a PI ring is right max iff it is left max. -/
theorem P_148_right_iff_left_of_core (core : CoreMax.{u}) (h51 : P_51 R) :
    P_148.right R ↔ P_148.left R := by
  refine ⟨P_148_left_of_right_of_core core h51, fun h => ?_⟩
  have h' : P_148.right Rᵐᵒᵖ := P_148.well_defined (RingEquiv.opOp R) h
  exact P_148_left_of_right_of_core core (P_51.symmetric h51) h'

end MarkovMaxPI

end DartLean
