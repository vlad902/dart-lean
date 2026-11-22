module

public import DartLean.Slop.Dimension.CatenaryLowDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100048` — Krull dimension `≤ 2` reaches `catenary`


The proposed DaRT rows live in `T_100048/LOG.yaml`, `LOG_2.yaml`, `LOG_3.yaml` — three rows, one
per recorded value of `DIM_000001`, because the engine matches ground values and has no `≤`.
Read the rule shape there rather than from this docstring.

`ring_dim_deduced("n",0,1)` is `DIM_000001`, the classical Krull dimension, formalized as
`ringClassicalKrullDim` (`DartLean/Slop/Dimension/ClassicalKrullDimension.lean`) exactly as in `T_544` and
`T_100036`; `ringClassicalKrullDim_eq_ringKrullDim` identifies it with Mathlib's `ringKrullDim`
once commutativity is in hand.

## Divergence from T_100048 as written: the rows carry a `commutative` conjunct

T_100048 proposes the three rows **without** `ring_deduced("has",0,1)`, on the grounds that
`PROP_000131` is `commutative_only` and `LOG_000353` likewise carries no such conjunct.  The rows
shipped here **do** carry it.  Two reasons:

* `LOG_000353`'s hypothesis is `PROP_000132` (universally catenary), itself `commutative_only`,
  so commutativity comes for free from the hypothesis.  The same holds for the only four other
  active DaRT rules whose conclusion is a `commutative_only` property (`LOG_000291`, `303`,
  `304`, `371`): every one of them has `PROP_000054` (field) among its hypotheses.  A
  `DIM_000001` hypothesis forces nothing of the kind, so T_100048's rows would be the **first** DaRT
  rule to conclude a `commutative_only` property from hypotheses that do not imply commutativity,
  and they would fire on the 30 recorded non-commutative rings with `DIM_000001 ≤ 2`.
* In this repo the divergence is not cosmetic but *necessary*: `P_131` is built with
  `SymmetricRingProperty.ofCommRingProperty`, so `P_131 R` unfolds to
  `∃ _ : IsMulCommutative R, IsCatenaryOrder (PrimeSpectrum R)` and is **false** for any
  non-commutative ring.  The conjunct-free statement is therefore not provable as stated.

## Strengthening: the Lean content is strictly more general than the rows

Commutativity is an artefact of `PROP_000131`'s packaging, not of the mathematics.  The engine of
the proof, `isCatenaryOrder_of_krullDim_le_two` (`DartLean/Slop/Dimension/CatenaryLowDim.lean`), is purely
order-theoretic.  `isCatenaryOrder_primeTwoSided_of_ringClassicalKrullDim_le_two` below records
the consequence for an **arbitrary, possibly non-commutative** ring: if the poset of prime
two-sided ideals has Krull dimension `≤ 2` then it is catenary.  That statement has no
`commutative_only` property in it and so needs no commutativity hypothesis.

`T_100048_le_two` covers the three rows uniformly with `≤ 2` in place of a ground value; the
three `T_100048`/`_2`/`_3` statements are the literal transcriptions the rows call for.

**Not an iff.**  The converse fails badly: a catenary ring may have any dimension whatsoever, and
DaRT itself records catenary rings of dimension `∞`.  Hence `variety: 0` on all three rows —
they must not be unioned in the reverse direction.

**`2` is sharp**, so there is no fourth row: at dimension `3` the poset `p ⋖ a ⋖ b ⋖ q`,
`p ⋖ c ⋖ q` has saturated chains of lengths `3` and `2` between the same pair (module docstring
of `CatenaryLowDim.lean`).

The hypothesis excludes the zero ring on its own: it has no prime ideal, so its
`ringClassicalKrullDim` is `⊥` rather than a numeral.

## Citation

Matsumura, *Commutative Ring Theory* (CUP 1989) = DaRT's `PUB_000062`, **§31, Corollary 2, p. 255**:

> *"A Noetherian ring of dimension `d` is catenary if `d ≤ 2` and is universally catenary if
> `d ≤ 1`.  Proof.  The first assertion is obvious from the definitions […]"*

Two notes on the fit.

* The source says **Noetherian**; the rows and the Lean theorems do not.  §31 is a Noetherian
  chapter throughout, and Matsumura's own one-line proof ("obvious from the definitions") does
  not use the hypothesis for the `d ≤ 2` half.  Our statement is therefore *stronger* than what
  is literally printed, and the excess is exactly the existence conjunct of `IsCatenaryOrder`
  (a saturated chain between any two comparable primes), which over a Noetherian ring is
  automatic and which `isCatenaryOrder_of_krullDim_le_two` supplies directly in dimension `≤ 2`.
  This is flagged rather than papered over.
* The citation is to *catenary* in Matsumura's sense (§31 preamble, p. 250: all maximal chains
  between a fixed pair `p ⊂ q` have the same length), i.e. the **pair-local** reading, which is
  what `IsCatenaryOrder` formalizes and what DaRT's data requires.  It is *not* the literal
  reading of `PROP_000131`'s (now-corrected) definition text; see the erratum on `P_131`.

The Stacks Project section on catenary rings (10.105, tags `00NI`–`0ECF`) contains no
low-dimension statement, so there is no `@[stacks]` tag to attach here.
-/

section Noncommutative

variable {R : Type u} [Ring R]

/-- **The prime two-sided ideals of a ring of classical Krull dimension `≤ 2` form a catenary
order**, with no commutativity assumed anywhere.

This is the actual mathematical content of T_100048; `P_131`'s `commutative_only` packaging is what
forces the `P_1` conjunct on the DaRT-shaped statements below.  Immediate from
`isCatenaryOrder_of_krullDim_le_two`, since `ringClassicalKrullDim` *is* `Order.krullDim` of this
poset. -/
theorem isCatenaryOrder_primeTwoSided_of_ringClassicalKrullDim_le_two
    (h : ringClassicalKrullDim R ≤ (2 : ℕ∞)) :
    IsCatenaryOrder {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
  isCatenaryOrder_of_krullDim_le_two h

end Noncommutative

variable {R : Type u} [Ring R]

/-- **A commutative ring of classical Krull dimension `≤ 2` is catenary** — the uniform form of
T_100048's three rows.

Matsumura, *Commutative Ring Theory*, §31, Corollary 2, p. 255. -/
theorem T_100048_le_two (hcomm : P_1 R) (h : ringClassicalKrullDim R ≤ (2 : ℕ∞)) : P_131 R := by
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_131_of_ringKrullDim_le_two R (by rwa [← ringClassicalKrullDim_eq_ringKrullDim])

/-- **T_100048, row 1** (`T_100048/LOG.yaml`): *"ring is commutative AND has Krull dimension
(classical) 0 `===>` ring is catenary."*

Matsumura, *Commutative Ring Theory*, §31, Corollary 2, p. 255. -/
@[dart_ring_theorem]
theorem T_100048 : P_1 R ∧ ringClassicalKrullDim R = 0 → P_131 R := fun ⟨hcomm, hdim⟩ =>
  T_100048_le_two hcomm (by rw [hdim]; exact_mod_cast (by norm_num : (0 : ℕ) ≤ 2))

/-- **T_100048, row 2** (`T_100048/LOG_2.yaml`): *"ring is commutative AND has Krull dimension
(classical) 1 `===>` ring is catenary."*

Matsumura, *Commutative Ring Theory*, §31, Corollary 2, p. 255. -/
@[dart_ring_theorem]
theorem T_100048_2 : P_1 R ∧ ringClassicalKrullDim R = 1 → P_131 R := fun ⟨hcomm, hdim⟩ =>
  T_100048_le_two hcomm (by rw [hdim]; exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2))

/-- **T_100048, row 3** (`T_100048/LOG_3.yaml`): *"ring is commutative AND has Krull dimension
(classical) 2 `===>` ring is catenary."*

Matsumura, *Commutative Ring Theory*, §31, Corollary 2, p. 255.  `2` is sharp: see the header. -/
@[dart_ring_theorem]
theorem T_100048_3 : P_1 R ∧ ringClassicalKrullDim R = 2 → P_131 R := fun ⟨hcomm, hdim⟩ =>
  T_100048_le_two hcomm (le_of_eq hdim)

end DartLean
