module

public import DartLean.RingMetaProperty

@[expose] public section

namespace DartLean

/-!
# Shape adapters for metaproperties: binary products and right-hand matrix rings

`MP_5 P` ("stable under finite products") is stated for a `Pi`-type `∀ i, R i`, but DART presents
several rings as a binary product `A × B` (e.g. `RING_000150`, the `10`-adic numbers
`≅ ℤ₂ × ℤ₅`).  `RingProperty.left_prod_of_MP_5` bridges the two through
`RingEquiv.piFinTwo ![A, B]`, the same device `isCatenaryOrder_prod`
(`DartLean.Slop.Dimension.CatenaryDisjointUnion`) uses for catenarity.

Stated for `Type 0` factors because `MP_5` forces the index type and the factors into a common
universe and the index here is `Fin 2 : Type 0`.
-/

/-- The two-element family `![A, B]`, as a family of (not necessarily commutative) rings. -/
abbrev ringPairFam (A B : Type) : Fin 2 → Type := ![A, B]

instance instRingPairFam (A B : Type) [Ring A] [Ring B] : ∀ i, Ring (ringPairFam A B i)
  | 0 => inferInstanceAs (Ring A)
  | 1 => inferInstanceAs (Ring B)

/-- **A ring property stable under finite products holds for a binary product.** -/
theorem RingProperty.left_prod_of_MP_5 {P : RingProperty} (h : MP_5.{0} P) {A B : Type}
    [Ring A] [Ring B] (hA : P.left A) (hB : P.left B) : P.left (A × B) := by
  have hpi : P.left (∀ i, ringPairFam A B i) := by
    refine h (ringPairFam A B) fun i ↦ ?_
    match i with
    | 0 => exact hA
    | 1 => exact hB
  exact P.well_defined (RingEquiv.piFinTwo (ringPairFam A B)) hpi

/-- **`MP_2` also gives the *right*-hand matrix cell.**  `MP_2 P` says `P.left R → P.left Mₙ(R)`;
applying it to `Rᵐᵒᵖ` and transporting along `RingEquiv.mopMatrix : Mₙ(Rᵐᵒᵖ) ≃+* Mₙ(R)ᵐᵒᵖ` gives
`P.right R → P.right Mₙ(R)`.  (Transposition alone is not multiplicative over a noncommutative
`R`; `mopMatrix` is the correct anti-isomorphism.) -/
theorem RingProperty.right_matrix_of_MP_2 {P : RingProperty} (h : MP_2.{u} P) {R : Type u}
    [Ring R] (n : ℕ) (hn : 0 < n) (hR : P.right R) :
    P.right (Matrix (Fin n) (Fin n) R) :=
  P.well_defined RingEquiv.mopMatrix (h (R := Rᵐᵒᵖ) n hn hR)

end DartLean
