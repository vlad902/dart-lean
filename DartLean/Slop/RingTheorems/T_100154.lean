module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100154` — a simple ring has classical Krull dimension `0`

**Citation** (`T_100154/CITE.yaml`): J. C. McConnell and J. C. Robson, *Noncommutative Noetherian
Rings*, AMS Graduate Studies in Mathematics 30 (2001), 6.4.6, p. 205: a simple right Noetherian
ring has Krull dimension `0` (dimension of the prime spectrum, 6.4.4).

**Generalization.**  T_100154 asks for *simple ∧ right Noetherian ⟹ `DIM_000001 = 0`*.  The Noetherian
hypothesis is only needed for McConnell–Robson's setting; a simple ring has `⊥` as its only prime
two-sided ideal, so `T_100154` is stated (and `LOG.yaml` records the row) for every simple ring.
`T_100154_of_noetherian` is the literal T_100154 statement. -/

/-- **`T_100154`**: a simple ring has classical Krull dimension `0`. -/
@[dart_ring_theorem]
theorem T_100154 (R : Type u) [Ring R] (h : P_3 R) : ringClassicalKrullDim R = 0 := by
  have : IsSimpleRing R := h
  exact ringClassicalKrullDim_eq_zero_of_isSimpleRing R

/-- The literal T_100154 statement (the right-Noetherian hypothesis is unused). -/
theorem T_100154_of_noetherian (R : Type u) [Ring R] (h : P_3 R) (_ : P_64.right R) :
    ringClassicalKrullDim R = 0 :=
  T_100154 R h

end DartLean
