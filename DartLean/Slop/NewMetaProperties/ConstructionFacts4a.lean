module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_123.Def
public import Mathlib.RingTheory.PowerSeries.Basic
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingTheorems.T_420
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! # Construction facts, polynomial and power series rings (C5–C8)

General facts about `R[X]` (and `R⟦X⟧`).

* **C6** `not_P_27_polynomial`: a nontrivial commutative `R` never has `R[X]` of stable range 1.
* **C8** `not_P_123_polynomial`, `not_P_123_powerSeries`: if `R` is not a GCD domain then
  neither is `R[X]` nor `R⟦X⟧` (via the general retract lemma `P_123_of_retract`).
* **C5** `P_6_polynomial`: `R` semiprimitive or reduced `⟹` `R[X]` semiprimitive (Amitsur).
* **C7** `P_72_left_polynomial`, `P_72_right_polynomial`: `R` reduced and (left/right) Rickart
  `⟹` `R[X]` (left/right) Rickart (Armendariz 1974, Thm A).
-/

namespace DartLean

namespace ConstructionFacts4

universe u

open Polynomial

/-! ### C6: `R[X]` never has stable range 1 for `R` commutative nontrivial -/

/-- **C6.** For a nontrivial commutative ring `R`, `R[X]` does not have stable range 1.
Witness: `(1 - X)(1 + X) + X² = 1`, yet `1 + X + y X²` is never a unit, since the units of
`R[X]` have nilpotent coefficients in positive degree and the `X`-coefficient here is `1`. -/
theorem not_P_27_polynomial {R : Type u} [CommRing R] [Nontrivial R] : ¬ P_27 R[X] := by
  intro h
  obtain ⟨y, hy⟩ := h (1 + X) (X ^ 2) (1 - X) (by ring)
  have h1 := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hy).2 1 one_ne_zero
  have hc : (1 + X + y * X ^ 2 : R[X]).coeff 1 = 1 := by
    simp [coeff_one, coeff_X, coeff_mul_X_pow']
  rw [hc] at h1
  exact not_isNilpotent_one h1

/-! ### C8: GCD domains descend along a ring retract -/

/-- **Retract lemma for `P_123`.** If `ι : R →+* S` has a left inverse ring hom `ε`
(`ε ∘ ι = id`) and `S` is a GCD domain, so is `R`. A gcd of `ι a, ι b` in `S` is pushed down by `ε`:
a common divisor `c` of `a, b` gives `ι c ∣ gcd`, hence `c ∣ ε gcd`; conversely `ε gcd ∣ ε (ι a) = a`. -/
theorem P_123_of_retract {R S : Type u} [Ring R] [Ring S] (ι : R →+* S) (ε : S →+* R)
    (hε : ∀ r, ε (ι r) = r) (h : P_123 S) : P_123 R := by
  obtain ⟨hcS, hdom, hgcd⟩ := h
  let _ : CommRing S := IsMulCommutative.instCommRing
  have hinj : Function.Injective ι := Function.LeftInverse.injective hε
  have hcR : IsMulCommutative R := ⟨⟨fun a b => hinj (by
    rw [map_mul, map_mul]; exact mul_comm _ _)⟩⟩
  refine ⟨hcR, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Nontrivial R := ⟨⟨0, 1, fun h01 => by
    have := congrArg ι h01
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  have hdomR : IsDomain R := Function.Injective.isDomain ι hinj
  refine ⟨hdomR, ?_⟩
  obtain ⟨g⟩ := hgcd
  classical
  refine ⟨gcdMonoidOfExistsGCD fun a b => ⟨ε (g.gcd (ι a) (ι b)), fun c => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hca, hcb⟩
    have := g.dvd_gcd (map_dvd ι hca) (map_dvd ι hcb)
    simpa [hε] using map_dvd ε this
  · intro hc
    refine ⟨hc.trans ?_, hc.trans ?_⟩
    · simpa [hε] using map_dvd ε (g.gcd_dvd_left (ι a) (ι b))
    · simpa [hε] using map_dvd ε (g.gcd_dvd_right (ι a) (ι b))

/-- **C8, polynomials.** `R[X]` a GCD domain `⟹` `R` a GCD domain. -/
theorem P_123_of_P_123_polynomial {R : Type u} [Ring R] (h : P_123 R[X]) : P_123 R :=
  P_123_of_retract Polynomial.C (Polynomial.constantCoeff) (fun r => by simp) h

/-- **C8, polynomials** (contrapositive form). -/
theorem not_P_123_polynomial {R : Type u} [Ring R] (h : ¬ P_123 R) : ¬ P_123 R[X] :=
  fun h' => h (P_123_of_P_123_polynomial h')

/-- **C8, power series.** `R⟦X⟧` a GCD domain `⟹` `R` a GCD domain. -/
theorem P_123_of_P_123_powerSeries {R : Type u} [Ring R] (h : P_123 (PowerSeries R)) :
    P_123 R :=
  P_123_of_retract (PowerSeries.C) (PowerSeries.constantCoeff) (fun r => by simp) h

/-- **C8, power series** (contrapositive form). -/
theorem not_P_123_powerSeries {R : Type u} [Ring R] (h : ¬ P_123 R) :
    ¬ P_123 (PowerSeries R) :=
  fun h' => h (P_123_of_P_123_powerSeries h')

/-! ### C5: semiprimitivity of `R[X]` -/

/-- **C5.** If `R` is semiprimitive or reduced, then `R[X]` is semiprimitive. Amitsur: every
coefficient of an element of `J(R[X])` lies in `J(R)` and is nilpotent. -/
theorem P_6_polynomial {R : Type u} [Ring R] (h : P_6 R ∨ P_10 R) : P_6 R[X] := by
  rcases h with h | h
  · exact Amitsur.jacobson_polynomial_eq_bot h
  · have : IsReduced R := h
    change Ring.jacobson R[X] = ⊥
    refine le_antisymm (fun f hf => ?_) bot_le
    rw [Ideal.mem_bot]
    exact AddMonoidAlgebra.ext <| Finsupp.ext fun n => by
      simpa using (Amitsur.isNilpotent_coeff hf n).eq_zero

/-! ### C7: reduced Rickart rings, polynomial extension (Armendariz) -/

section Rickart

variable {S : Type u} [Ring S]

/-- For an idempotent `E`, the left annihilators of `1 - E` and of `E` are complementary. -/
theorem isCompl_ker_mulRight_one_sub {E : S} (hE : IsIdempotentElem E) :
    IsCompl (LinearMap.ker (LinearMap.mulRight S (1 - E)))
      (LinearMap.ker (LinearMap.mulRight S E)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro g h1 h2
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply] at h1 h2
    rw [mul_sub, mul_one, h2, sub_zero] at h1
    exact h1
  · rw [codisjoint_iff, eq_top_iff]
    intro g _
    have hg : g = g * E + g * (1 - E) := by noncomm_ring
    rw [hg]
    refine Submodule.add_mem_sup ?_ ?_
    · simp [LinearMap.mem_ker, mul_assoc, mul_sub, hE.eq]
    · simp [LinearMap.mem_ker, mul_assoc, sub_mul, hE.eq]

/-- In a left Rickart ring, the left annihilator of `a` is `R e` for an idempotent `e`:
`r a = 0 ↔ r = r e`. -/
theorem exists_idem_of_P_72 (h : P_72.left S) (a : S) :
    ∃ e : S, IsIdempotentElem e ∧ e * a = 0 ∧ ∀ r : S, r * a = 0 ↔ r = r * e := by
  obtain ⟨p, hp⟩ := h a
  have h1 : (1 : S) ∈ LinearMap.ker (LinearMap.mulRight S a) ⊔ p := by
    rw [hp.sup_eq_top]; trivial
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp h1
  simp only [LinearMap.mem_ker, LinearMap.mulRight_apply] at he
  have key : ∀ r : S, r * a = 0 → r = r * e := by
    intro r hr
    have hmem : r - r * e ∈ LinearMap.ker (LinearMap.mulRight S a) := by
      simp [LinearMap.mem_ker, sub_mul, hr, mul_assoc, he]
    have hmem' : r - r * e ∈ p := by
      have : r - r * e = r * e' := by
        rw [eq_sub_of_add_eq' hee, mul_sub, mul_one]
      rw [this]; exact p.smul_mem r he'
    have := Submodule.disjoint_def.mp hp.disjoint _ hmem hmem'
    exact (sub_eq_zero.mp this)
  refine ⟨e, (key e he).symm, he, fun r => ⟨key r, fun hr => ?_⟩⟩
  rw [hr, mul_assoc, he, mul_zero]

/-- Finite version: in a reduced left Rickart ring, the common left annihilator of finitely
many elements is `R e` for a central idempotent `e`. -/
theorem exists_idem_finset [IsReduced S] (h : P_72.left S) (a : ℕ → S) (s : Finset ℕ) :
    ∃ e : S, IsIdempotentElem e ∧ ∀ r : S, (∀ j ∈ s, r * a j = 0) ↔ r = r * e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, IsIdempotentElem.one, fun r => by simp⟩
  | insert j s hj ih =>
    obtain ⟨e, he, hes⟩ := ih
    obtain ⟨f, hf, -, hfa⟩ := exists_idem_of_P_72 h (a j)
    have hc : ∀ x : S, e * x = x * e := DartLean.IsIdempotentElem.mul_comm_of_isReduced he
    have hfc : ∀ x : S, f * x = x * f := DartLean.IsIdempotentElem.mul_comm_of_isReduced hf
    refine ⟨e * f, ?_, fun r => ?_⟩
    · change e * f * (e * f) = e * f
      rw [mul_assoc, ← mul_assoc f e f, ← hc f, mul_assoc, hf.eq, ← mul_assoc, he.eq]
    · rw [Finset.forall_mem_insert, hfa, hes]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← mul_assoc, ← h2, ← h1]
      · intro hr
        constructor
        · have : r * f = r * (e * f) * f := by rw [← hr]
          rw [this, mul_assoc, mul_assoc, hf.eq, ← hr]
        · have : r * e = r * (e * f) * e := by rw [← hr]
          rw [this, mul_assoc, mul_assoc, hfc e, ← mul_assoc e e f, he.eq, ← hr]

end Rickart

/-- **C7 (left).** `R` reduced and left Rickart `⟹` `R[X]` left Rickart (Armendariz,
*A note on extensions of Baer and p.p.-rings*, J. Austral. Math. Soc. 18 (1974) 470–473, Thm A).
The left annihilator of `f ∈ R[X]` is `R[X]·C e`, `e` the central idempotent generating the common
left annihilator of the coefficients of `f`; reduced rings are Armendariz (`T_420`). -/
theorem P_72_left_polynomial {R : Type u} [Ring R] (hred : P_10 R) (h : P_72.left R) :
    P_72.left R[X] := by
  have : IsReduced R := hred
  intro f
  obtain ⟨e, he, hes⟩ := exists_idem_finset h f.coeff (Finset.range (f.natDegree + 1))
  have hE : IsIdempotentElem (C e : R[X]) := by
    change C e * C e = C e; rw [← C_mul, he.eq]
  refine ⟨LinearMap.ker (LinearMap.mulRight R[X] (C e)), ?_⟩
  have hker : LinearMap.ker (LinearMap.mulRight R[X] f) =
      LinearMap.ker (LinearMap.mulRight R[X] (1 - C e)) := by
    ext g
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply]
    have hcoef : (∀ i, ∀ j ∈ Finset.range (f.natDegree + 1), g.coeff i * f.coeff j = 0) ↔
        g * (1 - C e) = 0 := by
      constructor
      · intro H
        ext i
        have := (hes (g.coeff i)).mp (H i)
        simp only [mul_sub, mul_one, coeff_sub, coeff_mul_C, coeff_zero]
        rw [← this, sub_self]
      · intro H i
        have := congrArg (fun p => p.coeff i) H
        simp only [mul_sub, mul_one, coeff_sub, coeff_mul_C, coeff_zero, sub_eq_zero] at this
        exact (hes (g.coeff i)).mpr this
    rw [← hcoef]
    constructor
    · intro hgf i j _
      exact T_420 hred g f hgf i j
    · intro H
      ext n
      rw [coeff_mul, coeff_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.2 ≤ f.natDegree
      · exact H _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
      · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hp), mul_zero]
  rw [hker]
  exact isCompl_ker_mulRight_one_sub hE

/-- **C7 (right).** `R` reduced and right Rickart `⟹` `R[X]` right Rickart, via
`R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]`. -/
theorem P_72_right_polynomial {R : Type u} [Ring R] (hred : P_10 R) (h : P_72.right R) :
    P_72.right R[X] := by
  have : IsReduced R := hred
  have hred' : P_10 Rᵐᵒᵖ := (inferInstance : IsReduced Rᵐᵒᵖ)
  exact P_72.well_defined (opRingEquiv R).symm (P_72_left_polynomial hred' h)

end ConstructionFacts4

end DartLean
