module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is local AND has Jacobson radical `X` `===>` has Unique maximal ideal `X`."*

No `@[dart_ring_theorem]` tag: `SUBSET_000010`'s heads need an `IsLocalRing` instance, so the rule
can't be stated about every ring. Each ring's cell is stated by hand instead, as
`R_<n>_maximalIdeal_eq` next to its `R_<n>_jacobson_eq`.

**Why it is worth adding.** `SUBSET_000010` is documented as *"the elements in the unique maximal
ideal (applies only to local rings)"* and `SUBSET_000001` as the Jacobson radical, so on the only
rings where the former is defined the two columns hold the *same* set — yet DaRT keeps them as two
independently hand-entered columns and the second one has **four rows**. Of the
four existing `SUBSET_000010` rows, three (`RING_000023`, `RING_000025`, `RING_000044`) also carry
a Jacobson radical and in all three the two strings are character-identical.

**Citation.** Lam, *A First Course in Noncommutative Rings*, 2nd ed. (GTM 131), Theorem (19.1) and
Proposition (19.2)(a), pp. 279–281 — DaRT's own `PUB_000002`, already the citation attached to
`PROP_000023`. This is **not** a definitional unfolding and so is cited rather than skipped:
DaRT *defines* `PROP_000023` as "`R/J(R)` is a division ring", and the passage from that to "`J(R)`
is the unique maximal left ideal" is exactly Lam's (19.1)(3) ⟺ (1), whose proof also records
`R \ U(R) = rad R` (so the unique maximal left ideal is the nonunits, which is how it is spelled
below).

**Sides.** DaRT's `SUBSET_000001` is worded on the right ("intersection of all maximal right
ideals"); per this project's left-handed convention `Ring.jacobson R` is the intersection
of the maximal *left* ideals, which is the same set (`rad R` is two-sided), and it is what every
`R_<n>/Subsets.lean` in this repo already records. The DaRT row is `symmetric: true`, matching.

**Strengthening.** DaRT's proposed row is an implication (`variety: 0`); `T_100031` below is
proved as an **equivalence** under the locality hypothesis — a recorded set is the Jacobson radical
iff it is (the carrier of) a maximal left ideal. This is *not* an argument for promoting the DaRT
row to `variety: 1`, and `LOG.yaml` keeps `variety: 0`: the engine's `logic_to_rulelist` would
re-derive *every* hypothesis from the conclusion, including `ring is local`, and deriving locality
from the mere presence of a `SUBSET_000010` value is sound only by DaRT's bookkeeping convention
that the column is reserved for local rings, not by any theorem. The mathematics is symmetric; the
bookkeeping is not.

**Where the content lives.** The generic, reusable half of T_100031 was already in this repo and is
*not* re-proved here: `IsLocalRing.nonunitsIdeal` and `eq_nonunitsIdeal_of_isMaximal`
(`DartLean/Slop/Radicals/LocalRingBasic.lean`) and `IsLocalRing.nonunitsIdeal_isMaximal` /
`IsLocalRing.jacobson_eq_nonunitsIdeal` (`DartLean/Slop/QuasiFrobenius/FrobeniusLocal.lean`), all stated for a
general possibly-noncommutative `[Ring R] [IsLocalRing R]`. That is strictly more general than the
Mathlib lemma **T_100031**'s text points at, `IsLocalRing.ringJacobson_eq_maximalIdeal`, which needs
`CommRing` (Mathlib's `IsLocalRing.maximalIdeal` is `CommSemiring`-only). So this file is the
DaRT-shaped assembly of existing generic lemmas. -/
theorem T_100031 (h : P_23 R) (s : Set R) :
    (Ring.jacobson R : Set R) = s ↔ ∃ m : Ideal R, m.IsMaximal ∧ (m : Set R) = s := by
  have : IsLocalRing R := h
  have hj : Ring.jacobson R = IsLocalRing.nonunitsIdeal R :=
    IsLocalRing.jacobson_eq_nonunitsIdeal R
  constructor
  · rintro rfl
    refine ⟨Ring.jacobson R, ?_, rfl⟩
    rw [hj]
    exact IsLocalRing.nonunitsIdeal_isMaximal R
  · rintro ⟨m, hm, rfl⟩
    rw [hj, IsLocalRing.eq_nonunitsIdeal_of_isMaximal hm]

/-- The other half of DART's `SUBSET_000010`, *"the elements in the **unique** maximal ideal"*: a
local ring really does have exactly one maximal left ideal, so the set produced by `T_100031` is
well defined.  (Lam, *A First Course in Noncommutative Rings*, (19.1)(1).) -/
theorem T_100031_existsUnique_isMaximal (h : P_23 R) : ∃! m : Ideal R, m.IsMaximal := by
  have : IsLocalRing R := h
  exact ⟨IsLocalRing.nonunitsIdeal R, IsLocalRing.nonunitsIdeal_isMaximal R,
    fun _ hm => IsLocalRing.eq_nonunitsIdeal_of_isMaximal hm⟩

/-- A division ring is local: for each `a`, either `a` or `1 - a = 1` is a unit. -/
theorem isLocalRing_of_isDivisionRing (h : IsDivisionRing R) : IsLocalRing R := by
  have := h.nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : a = 0
  · right; simp [ha]
  · exact .inl (h.forall_isUnit a ha)

/-- A division ring's unique maximal (left) ideal is `0`: its nonunits are `{0}`. With
`Ring.jacobson R = ⊥` this is `T_100031`'s copy of the Jacobson radical. -/
theorem nonunitsIdeal_eq_bot_of_isDivisionRing [IsLocalRing R] (h : IsDivisionRing R) :
    IsLocalRing.nonunitsIdeal R = ⊥ := by
  have := h.nontrivial
  ext x
  rw [IsLocalRing.mem_nonunitsIdeal, Ideal.mem_bot]
  refine ⟨fun hx => by_contra fun h0 => hx (h.forall_isUnit x h0), ?_⟩
  rintro rfl
  exact not_isUnit_zero

/-- `isLocalRing_of_isDivisionRing` for a `DivisionRing` instance. -/
theorem isLocalRing_of_divisionRing (D : Type u) [DivisionRing D] : IsLocalRing D :=
  isLocalRing_of_isDivisionRing ⟨inferInstance, fun _ ha => ha.isUnit⟩

/-- `nonunitsIdeal_eq_bot_of_isDivisionRing` for a `DivisionRing` instance. -/
theorem nonunitsIdeal_eq_bot_of_divisionRing (D : Type u) [DivisionRing D] :
    @IsLocalRing.nonunitsIdeal D _ (isLocalRing_of_divisionRing D) = ⊥ :=
  @nonunitsIdeal_eq_bot_of_isDivisionRing D _ (isLocalRing_of_divisionRing D)
    ⟨inferInstance, fun _ ha => ha.isUnit⟩

end DartLean
