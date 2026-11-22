module

public import DartLean.Slop.Annihilators.MatrixAnnihilatorWitness
public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.RingTheorems.T_100004
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.Dimension.GlobalDimPID
public import DartLean.Slop.Regular.StablyFinite
public import DartLean.Slop.Rings.R_1.P_65
public import DartLean.RingProperties.P_65.Def
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-! # `M₂(ℤ)` is Baer, but `M₂(ℤ)⟦X⟧` is not

The witness for `¬ MP_14 P_7`.

* **Baer side** (Small's theorem, Lam, *Lectures on Modules and Rings*, GTM 189, (7.63)/(7.55)):
  over a commutative left semihereditary Noetherian ring `S`, `Mₙ(S)` is left Rickart
  (`isLeftRickartRing_matrix`) and orthogonally finite (Noetherian), hence left Baer
  (`T_100004Aux.exists_isIdempotentElem_leftAnnihilator`).  `ℤ` is a PID, hence hereditary.
* **Non-Baer side**: `M₂(S)⟦X⟧ ≅ M₂(S⟦X⟧)` (`matrixPowerSeriesRingEquiv`), and in `S⟦X⟧` the pair
  `2, X` is coprime but not comaximal, so `MatrixAnnihilator.not_exists_isCompl` applies. -/

namespace DartLean

universe u

namespace MatrixIntBaer

/-- **`Mₙ(S)` is left Baer** for `S` commutative, Noetherian and (left) semihereditary. -/
theorem P_7_left_matrix {S : Type u} [CommRing S] [IsNoetherianRing S]
    (hS : IsLeftSemihereditaryRing S) (n : ℕ) : P_7.left (Matrix (Fin n) (Fin n) S) := by
  rw [P_7_left_iff_exists_isIdempotentElem]
  intro X
  obtain ⟨e, he, hx⟩ := T_100004Aux.exists_isIdempotentElem_leftAnnihilator
    (isLeftRickartRing_matrix hS n) (orthogonallyFinite_of_isNoetherianRing inferInstance) X
  exact ⟨e, he, (T_100004Aux.eq_span_singleton_iff he _).mpr fun x => by
    simpa only [mem_leftAnnihilator] using hx x⟩

/-- The base ring `ℤ`, lifted to `Type u`. -/
abbrev IntU : Type u := ULift.{u} ℤ

theorem P_65_left_intU : P_65.left IntU.{u} :=
  P_65.ulift_iff.mpr P_65_left_R_1

instance : IsDomain IntU.{u} := P_65_left_intU.1

instance : IsNoetherianRing IntU.{u} := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

theorem isLeftSemihereditaryRing_intU : IsLeftSemihereditaryRing IntU.{u} :=
  T_58 (P_70_left_of_P_65_left P_65_left_intU)

/-- **`M₂(ℤ)` is Baer.** -/
theorem P_7_left_matrix_intU : P_7.left (Matrix (Fin 2) (Fin 2) IntU.{u}) :=
  P_7_left_matrix isLeftSemihereditaryRing_intU 2

section PowerSeries

open _root_.PowerSeries

variable {S : Type u} [CommRing S] [IsDomain S]

/-- `C c` and `X` are coprime in `(PowerSeries S)` for `c ≠ 0`. -/
theorem hcop_C_X {c : S} (hc : c ≠ 0) (a b : (PowerSeries S)) (h : a * X = b * C c) :
    ∃ t : (PowerSeries S), a = t * C c ∧ b = t * X := by
  have h0 : constantCoeff b = 0 := by
    have := congrArg constantCoeff h
    simp only [map_mul, constantCoeff_X, mul_zero, constantCoeff_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hc
  obtain ⟨t, rfl⟩ := X_dvd_iff.mpr h0
  refine ⟨t, ?_, mul_comm _ _⟩
  have hX : (X : PowerSeries S) ≠ 0 := X_ne_zero
  apply mul_right_cancel₀ hX
  rw [h]; ring

omit [IsDomain S] in
/-- `C c` and `X` are not comaximal in `(PowerSeries S)` for `c` a nonunit. -/
theorem hone_C_X {c : S} (hc : ¬ IsUnit c) (u v : (PowerSeries S)) : u * C c + v * X ≠ 1 := by
  intro h
  have := congrArg constantCoeff h
  simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero,
    map_one] at this
  exact hc (IsUnit.of_mul_eq_one_right _ this)

/-- **`M₂((PowerSeries S))` is not Baer** as soon as `S` is a domain that is not a field-like ring
(has a nonzero nonunit). -/
theorem not_P_7_left_matrix_powerSeries {c : S} (hc0 : c ≠ 0) (hc : ¬ IsUnit c) :
    ¬ P_7.left (Matrix (Fin 2) (Fin 2) (PowerSeries S)) := fun h =>
  MatrixAnnihilator.not_exists_isCompl (C c) X (hcop_C_X hc0)
    (fun h0 => hc0 (by simpa using congrArg constantCoeff h0)) (hone_C_X hc)
    (h {MatrixAnnihilator.A (C c) X})

end PowerSeries

theorem two_ne_zero_intU : (2 : IntU.{u}) ≠ 0 := fun h => by
  have := congrArg ULift.down h
  simp at this

theorem not_isUnit_two_intU : ¬ IsUnit (2 : IntU.{u}) := fun h => by
  have := h.map (ULift.ringEquiv (R := ℤ))
  simp only [map_ofNat] at this
  exact absurd (Int.isUnit_iff.mp this) (by omega)

/-- **`M₂(ℤ)⟦X⟧` is not Baer.** -/
theorem not_P_7_left_powerSeries :
    ¬ P_7.left (PowerSeries (Matrix (Fin 2) (Fin 2) IntU.{u})) := fun h =>
  not_P_7_left_matrix_powerSeries two_ne_zero_intU not_isUnit_two_intU
    (P_7.well_defined (matrixPowerSeriesRingEquiv (Fin 2) IntU.{u}).symm h :
      P_7.left (Matrix (Fin 2) (Fin 2) (PowerSeries IntU.{u})))

end MatrixIntBaer

end DartLean
