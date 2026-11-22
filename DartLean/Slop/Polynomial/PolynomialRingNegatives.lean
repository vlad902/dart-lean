module

public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace DartLean

open Polynomial

/-! # Properties a polynomial ring `D[X]` over a domain never (or rarely) has

* `PolyNeg.not_stableRangeOne`: `D[X]` never has stable range one: `X·X + (1 − X²) = 1`, while
  `X + y(1 − X²)` is never a unit, since a unit of `D[X]` is a constant `c` and `X² − 1` cannot
  divide the degree-one `X − c`.
* `PolyNeg.not_isHLocal`: if `D` is not a field, `D[X]` is not `h`-local: for a nonzero maximal
  `m` of `D`, the nonzero prime `m D[X]` lies in the two distinct maximal ideals
  `ker (D[X] → D/m, X ↦ 0)` and `ker (D[X] → D/m, X ↦ 1)`.
* `PolyNeg.primal_of_polynomial`: if `D[X]` is primal (pre-Schreier) so is `D`: a factorization of
  a nonzero constant has constant factors. -/

namespace PolyNeg

variable {D : Type*} [CommRing D] [IsDomain D]

/-- **`D[X]` does not have stable range one.** -/
theorem not_stableRangeOne :
    ¬ ∀ a b x : D[X], x * a + b = 1 → ∃ y : D[X], IsUnit (a + y * b) := by
  intro h
  obtain ⟨y, hy⟩ := h X (1 - X ^ 2) X (by ring)
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hy
  have hdvd : (X ^ 2 - C 1 : D[X]) ∣ X - C r := ⟨y, by rw [hr]; simp only [map_one]; ring⟩
  have := Polynomial.natDegree_le_of_dvd hdvd (X_sub_C_ne_zero r)
  rw [natDegree_X_pow_sub_C, natDegree_X_sub_C] at this
  omega

/-- The evaluation `D[X] → D/m`, `X ↦ c`. -/
noncomputable def evMod (m : Ideal D) (c : D) : D[X] →+* D ⧸ m :=
  (Ideal.Quotient.mk m).comp (Polynomial.evalRingHom c)

omit [IsDomain D] in
theorem evMod_surjective (m : Ideal D) (c : D) : Function.Surjective (evMod m c) := by
  intro z
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨C d, by simp [evMod]⟩

omit [IsDomain D] in
theorem ker_evMod_isMaximal (m : Ideal D) [m.IsMaximal] (c : D) :
    (RingHom.ker (evMod m c)).IsMaximal :=
  letI := Ideal.Quotient.field m
  RingHom.ker_isMaximal_of_surjective _ (evMod_surjective m c)

omit [IsDomain D] in
theorem map_C_le_ker_evMod (m : Ideal D) (c : D) : m.map C ≤ RingHom.ker (evMod m c) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  simp [evMod, Ideal.Quotient.eq_zero_iff_mem.mpr hx]

/-- **If `D` is not a field, `D[X]` is not `h`-local.** -/
theorem not_isHLocal (hD : ¬ IsField D) : ¬ IsHLocal D[X] := by
  rintro ⟨-, h2⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    exact hD (Ring.isField_iff_maximal_bot.mpr hm)
  have hP : (m.map C : Ideal D[X]).IsPrime := 
    haveI := hm.isPrime; Ideal.isPrime_map_C_of_isPrime
  have hP0 : (m.map C : Ideal D[X]) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
    intro h
    have : C x ∈ (m.map C : Ideal D[X]) := Ideal.mem_map_of_mem _ hx
    rw [h, Ideal.mem_bot, C_eq_zero] at this
    exact hx0 this
  obtain ⟨M, -, huniq⟩ := h2 _ hP hP0
  have h0 := huniq _ ⟨ker_evMod_isMaximal m 0, map_C_le_ker_evMod m 0⟩
  have h1 := huniq _ ⟨ker_evMod_isMaximal m 1, map_C_le_ker_evMod m 1⟩
  have hX : (X : D[X]) ∈ RingHom.ker (evMod m 0) := by simp [evMod]
  rw [h0, ← h1, RingHom.mem_ker] at hX
  simp only [evMod, RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, eval_X,
    map_one] at hX
  exact one_ne_zero (Ideal.Quotient.mk m |>.map_one ▸ hX)

/-- **Primality (pre-Schreier) descends from `D[X]` to `D`.** -/
theorem primal_of_polynomial
    (h : ∀ a b c : D[X], a ∣ b * c → ∃ b' c' : D[X], a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    (a b c : D) (habc : a ∣ b * c) : ∃ b' c' : D, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c := by
  by_cases ha : a = 0
  · subst ha
    rcases mul_eq_zero.mp (zero_dvd_iff.mp habc) with rfl | rfl
    · exact ⟨0, 1, by ring, dvd_refl 0, one_dvd c⟩
    · exact ⟨1, 0, by ring, one_dvd b, dvd_refl 0⟩
  have hC : C a ∣ C b * C c := by rw [← C_mul]; exact map_dvd C habc
  obtain ⟨u, w, heq, hu, hw⟩ := h _ _ _ hC
  have hCa : (C a : D[X]) ≠ 0 := by simpa using ha
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at heq; exact hCa heq
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at heq; exact hCa heq
  have hdeg := natDegree_mul hu0 hw0
  rw [← heq, natDegree_C] at hdeg
  have hu' : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hw' : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  refine ⟨u.coeff 0, w.coeff 0, C_injective ?_, ?_, ?_⟩
  · rw [C_mul, ← hu', ← hw', heq]
  · rw [hu', C_dvd_iff_dvd_coeff] at hu
    simpa using hu 0
  · rw [hw', C_dvd_iff_dvd_coeff] at hw
    simpa using hw 0

end PolyNeg

end DartLean
