module

public import DartLean.Slop.Injectivity.FIInjectiveSocle
public import DartLean.Slop.RingProperties.P_48.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100749` — FI-injective on both sides ∧ essential right socle ⟹ `I₀`

**No citation.**  The argument is original to this project (via
`FISemilocal.exists_idem` from `T_100627`); a search of the held FI- and P-injectivity literature
(Nicholson–Yousif) found no prior statement.  The formalization (`FISocle.isSemipotentRing`,
left-handed: FI on both sides ∧ essential *left* socle) is:

* `J = Z_l` (left FI ⟹ left P-injective, `T_160`).
* **Rank-one projection** (`FISocle.exists_rankOne`): for `x ∉ J` the essential socle gives `k`
  in a minimal left ideal with `k x ≠ 0`; with `m = k x` and `K` a complement of `R m`, left FI
  and P-injectivity give `a = t x` with `K a = 0`, `m a = m`.  Then `ā` is a nonzero idempotent
  of `R̄ = R ⧸ J` and `R̄ ā` is a minimal left ideal: for `y ∉ J` with `ȳ ā = ȳ`, a minimal
  left ideal `R q` with `q y a ≠ 0` lands (via `R q y ⊆ R m ⊕ K`) on `R m`, and FI again gives
  `w` with `w y ≡ a (mod J)`.  No route through `Soc(R̄)` essential or
  Brauer's lemma is needed; no structure of `R̄` is needed.
* **Semipotence** (`FISemilocal.isSemipotentRing_of_minimal`): the T_100627 argument (shift `c ∈ a R`
  from left FI, mirror shift `d ∈ R c` from right FI, minimality forces `c̄ d̄ = c̄`,
  `FISemilocal.exists_idem` makes `d` group-invertible, corner-unit lift) gives a nonzero
  idempotent in `R x`.

The essential socle and left
FI are used on the same side; right FI enters only through the mirror shift and
`FISemilocal.exists_idem`. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100749** (side codes `1:108 ∧ 2:101 ⟹ 0:48`): *FI-injective (left and right) ∧
essential left socle ⟹ `I₀`*. -/
theorem T_100749_left : P_108.left R ∧ P_108.right R ∧ P_101.left R → P_48 R :=
  fun ⟨hL, hR, hS⟩ => isSemipotentRing_iff.mp (FISocle.isSemipotentRing hL hR hS)

/-- **T_100749** (side codes `1:108 ∧ 3:101 ⟹ 0:48`): *FI-injective (left and right) ∧ essential
right socle ⟹ `I₀`*. -/
@[dart_ring_theorem]
theorem T_100749 : P_108.left R ∧ P_108.right R ∧ P_101.right R → P_48 R := fun ⟨hL, hR, hS⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (T_100749_left (R := Rᵐᵒᵖ) ⟨hR, (RingProperty.left_iff_right_op R).mp hL, hS⟩)

end DartLean
