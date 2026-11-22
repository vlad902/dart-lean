module

public import DartLean.Slop.Endomorphism.EndPrimitive
public import DartLean.Slop.Rings.R_70.Def
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-- **`RING_000070` is left primitive** — a fact DART does **not** record (its `properties.yaml`
has 146 entries and `PROP_000074` is not among them, nor is `PROP_000009`).

Bergman/Šter's ring contains *every* rank-one column-finite matrix `rankOne i w`
(`toeplitz_70_rankOne`: such a matrix has only finitely many nonzero rows), so the standard module
`ℚ^{(ℕ)}` stays faithful and simple over it — exactly DART's own reason for `RING_000173` and
`RING_000174`.  `EndFinsupp.P_74_left_of_rankOne` applies verbatim. -/
@[dart_ring_property]
theorem P_74_left_R_70 : P_74.left R_70 :=
  EndFinsupp.P_74_left_of_rankOne (K := ℚ) (ι := ℕ) (R_70sub ℚ).subtype Subtype.val_injective
    (fun i w => ⟨⟨EndFinsupp.rankOne i w, toeplitz_70_rankOne i w⟩, rfl⟩)

end DartLean
