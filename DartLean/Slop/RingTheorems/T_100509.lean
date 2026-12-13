module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_55.Def
public import DartLean.RingProperties.P_60.Def
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100509` — a finite ring is neither a characteristic-0 field nor an algebraically closed
field

It also records **T_100510** (same hypothesis, second conclusion).

**No citation.**  In characteristic `0` the elements `n · 1`
are pairwise distinct (Mathlib `CharZero.infinite`), and over a finite field
`{a₁, …, aₙ}` the polynomial `∏ (X - aᵢ) + 1` has no root (Mathlib's `Infinite` instance for
algebraically closed fields).

**Consequence.** Together with `LOG_000310` (ordered ⟹
characteristic 0) and `LOG_000302` this also gives "finite ⟹ not an ordered / Euclidean
field". -/

variable {R : Type u} [Ring R]

/-- A finite ring is not a characteristic-0 field. -/
theorem not_P_60_of_P_43 (h : P_43 R) : ¬ P_60 R := by
  rintro ⟨hf, hc⟩
  let := hf.toField
  have : Finite R := h
  exact not_finite R

/-- A finite ring is not an algebraically closed field. -/
theorem not_P_55_of_P_43 (h : P_43 R) : ¬ P_55 R := by
  rintro ⟨hf, hc⟩
  let := hf.toField
  have : Finite R := h
  exact not_finite R

/-- **T_100509 + T_100510** (DaRT side codes `0 ⟹ 0`): a finite ring is neither a characteristic-0
field nor an algebraically closed field. -/
@[dart_ring_theorem]
theorem T_100509 (h : P_43 R) : ¬ P_60 R ∧ ¬ P_55 R :=
  ⟨not_P_60_of_P_43 h, not_P_55_of_P_43 h⟩

end DartLean
