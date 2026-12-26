module

public import DartLean.Slop.Rings.R_100365.Subsets
public import DartLean.Slop.Rings.R_100365.Properties

@[expose] public section

/-! # Faticoni 1987: Lemma 3.2(d), Thm 3.3(a)/(c), Lemma 5.2 and Thm 5.1 (b), (c) ⟹ (a) are false
without the note added in proof

T. G. Faticoni, *Semi-perfect FPF rings and applications*, J. Algebra 107 (1987) 297–315. The note
added in proof (p. 314) says "Lemma 3.2d and Theorem 3.3c are flawed. Assume `𝒞_r(0) = 𝒞(0)` in
3.2d, 3.3, 3.4, 4.2, and 5.1–5.5". Without that hypothesis the following are false; the
counterexample in each case is Dubrovin's chain ring `T = R_100365 ⟨ℚ⟩`, which is local (so
semiperfect and basic), right FPF, right Kasch, with essential right socle, and not right
self-injective (so not right PF). Its element `x̄ = ē₋₁` is right regular (`r(x̄) = 0`) but not left
regular (`ā x̄ = 0`), so `T` violates `𝒞_r(0) = 𝒞(0)`.

* **Lemma 3.2(d)** (for a semiperfect self-basic right FPF `S`): `𝒞_r(0) = 𝒞(0) = 𝒞(Z_r(S))` is a
  left and right Ore set in `S`. **Thm 3.3(c)** (for a semiperfect right FPF `R`):
  `𝒞_l(0) = 𝒞_r(0) = 𝒞(Z_r(R))`. Both are refuted already at `𝒞_r(0) ⊆ 𝒞_l(0)`, even for local
  rings (`not_faticoni1987_lemma32d`, `not_faticoni1987_thm33c`).
  This is also the abstract's "the set of left regular elements of R is the set of right regular
  elements of R".
* **Thm 3.3(a)**: a semiperfect right FPF ring has a right self-injective classical ring of
  quotients. In `T` every left regular element is a unit (`R_100365.isUnit_of_mul_eq_zero_imp`), so
  any classical right ring of quotients is `T` itself, which is not right self-injective
  (`not_faticoni1987_thm33a`). The statement refuted is weaker than 3.3(a): it drops "semiperfect"
  and "left" from the conclusion.
* **Lemma 5.2** and **Thm 5.1 (b) ⟹ (a)**: semiperfect, right FPF and essential right socle ⟹
  right PF (`not_faticoni1987_lemma52`).
* **Thm 5.1 (c) ⟹ (a)**: semiperfect, right FPF and right Kasch ⟹ right PF
  (`not_faticoni1987_thm51_c_imp_a`).

Here `𝒞_r(0) = {c : r(c) = 0}` (right regular, Faticoni (1.2)), `𝒞_l(0) = {c : l(c) = 0}` and
`𝒞(0) = 𝒞_r(0) ∩ 𝒞_l(0)`.
Right PF is `P_78.right`, essential right socle is `P_101.right`, right Kasch is `P_81.right`.
-/

namespace DartLean

open MulOpposite

/-- **Faticoni 1987 Lemma 3.2(d) is false without the note's hypothesis**: in a local (hence
semiperfect and self-basic) right FPF ring, a right regular element need not be left regular.
Witness: `x̄ ∈ R_100365 ⟨ℚ⟩`. -/
theorem not_faticoni1987_lemma32d :
    ¬ ∀ (R : Type) [Ring R], P_23 R → P_25 R → P_79.right R →
      ∀ c : R, (∀ r : R, c * r = 0 → r = 0) → ∀ r : R, r * c = 0 → r = 0 := fun h =>
  R_100365.abar_ne_zero (h (R_100365 ⟨ℚ⟩) (P_23_R_100365 ⟨ℚ⟩) (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩)
    (R_100365.xbar ⟨ℚ⟩) (fun _ hr => R_100365.eq_zero_of_xbar_mul_eq_zero hr) _ R_100365.abar_mul_xbar)

/-- **Faticoni 1987 Thm 3.3(c) (`𝒞_l(0) = 𝒞_r(0)`) is false without the note's hypothesis.** -/
theorem not_faticoni1987_thm33c :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R →
      ∀ c : R, (∀ r : R, c * r = 0 → r = 0) → ∀ r : R, r * c = 0 → r = 0 := fun h =>
  not_faticoni1987_lemma32d fun R _ _ h25 h79 => h R h25 h79

/-- `φ : R →+* Q` is a **classical right ring of quotients**: `φ` is injective, it sends regular
elements to units, and every `q ∈ Q` has the form `φ(a) φ(c)⁻¹` with `c` regular. -/
def IsClassicalRightQuotientRing {R Q : Type*} [Ring R] [Ring Q] (φ : R →+* Q) : Prop :=
  Function.Injective φ ∧ (∀ c : R, IsRegular c → IsUnit (φ c)) ∧
    ∀ q : Q, ∃ a c : R, IsRegular c ∧ q * φ c = φ a

/-- **Faticoni 1987 Thm 3.3(a) is false without the note's hypothesis**: a semiperfect right FPF
ring need not have a right self-injective classical right ring of quotients. Witness:
`R_100365 ⟨ℚ⟩`, whose regular elements are units, so that it is its own classical quotient ring. -/
theorem not_faticoni1987_thm33a :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R →
      ∃ (Q : Type) (_ : Ring Q) (φ : R →+* Q), IsClassicalRightQuotientRing φ ∧ P_80.right Q := by
  intro h
  obtain ⟨Q, _, φ, ⟨hinj, -, hq⟩, h80⟩ := h (R_100365 ⟨ℚ⟩) (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, c, hc, hqc⟩ := hq q
    obtain ⟨u, rfl⟩ := R_100365.isUnit_of_mul_eq_zero_imp (c := c) fun r hr =>
      hc.right (show r * c = 0 * c by rw [hr, zero_mul])
    refine ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hqc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  let e : R_100365 ⟨ℚ⟩ ≃+* Q := RingEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact not_P_80_right_R_100365 ⟨ℚ⟩ (P_80.well_defined (RingEquiv.op e.symm) h80)

/-- **Faticoni 1987 Lemma 5.2 and Thm 5.1 (b) ⟹ (a) are false without the note's hypothesis**:
a semiperfect right FPF ring with essential right socle need not be right PF. Witness:
`R_100365 ⟨ℚ⟩`. -/
theorem not_faticoni1987_lemma52 :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R → P_101.right R → P_78.right R := fun h =>
  not_P_78_right_R_100365 ⟨ℚ⟩
    (h _ (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩) (P_101_right_R_100365 ⟨ℚ⟩))

/-- **Faticoni 1987 Thm 5.1 (c) ⟹ (a) is false without the note's hypothesis**: a semiperfect
right FPF right Kasch ring need not be right PF. Witness: `R_100365 ⟨ℚ⟩`. This also answers Faith–Page
Open Question 7 ("is every right FPF Kasch ring right PF?") negatively under the right-Kasch
reading. -/
theorem not_faticoni1987_thm51_c_imp_a :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R → P_81.right R → P_78.right R := fun h =>
  not_P_78_right_R_100365 ⟨ℚ⟩
    (h _ (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩) (P_81_right_R_100365 ⟨ℚ⟩))

end DartLean
