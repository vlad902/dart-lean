module

public import DartLean.Slop.Rings.R_16.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_14.Properties
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

/-! # `R_16`: ring-property facts

Proofs of `P_m` facts about `R_16` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000016` is Baer (`PROP_000007`)**, for every `n > 1` (DART records
`has_on_left = has_on_right = true`, reason "brute force", for `T_2(F_2)`).
`UpperTri.baer_UT` proves this for `T_n(K)` over any field `K` and every `n`: `P_7` is a
`SymmetricRingProperty`, so a single cell covers both sides. -/
@[dart_ring_property]
theorem P_7_R_16 (prm : R_16.Param) : P_7 (R_16 prm) := by
  dsimp [P_7]
  exact UpperTri.baer_UT (K := ZMod 2) (m := prm.n)

end

section

/-- **`PROP_000034` ("2-primal") holds for `RING_000016`.**  `P_34_UT` (in `P_34/Meta.lean`):
every prime two-sided ideal of `T_n(F_2)` is completely prime, since `T_n(F_2)`'s strictly upper
triangular ideal is nil and the quotient `F_2ⁿ` is commutative. -/
@[dart_ring_property]
theorem P_34_R_16 (prm : R_16.Param) : P_34 (R_16 prm) := by
  dsimp [P_34]
  exact P_34_UT prm.n (by have := prm.one_lt_n; omega) (ZMod 2)

end

section

/-- **`RING_000016` is finite (`PROP_000043`).**  DART's reason ("it has eight elements") is
written for `n = 2`, but the cell itself holds for every `n`: `UT n (ZMod 2)` is a subtype of the
finite matrix type `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
@[dart_ring_property]
theorem P_43_R_16 (prm : R_16.Param) : P_43 (R_16 prm) := by
  dsimp [P_43, R_16]
  infer_instance

end

section

/-! ### `PROP_000077` (serial) for `RING_000016`, both sides

DaRT records `has_on_left = has_on_right = True`, both directly input; for `RING_000016` it even spells
the `n = 2` witnesses out (`[[a,0],[0,0]]` and `[[0,b],[0,c]]`).  `T_n(K)` is the direct sum of its
`n` columns `R e_{jj}` (`UpperTri.iSupIndep_colIdeal`, `UpperTri.iSup_colIdeal_eq_top`), and each
column is uniserial: the left ideals inside `R e_{jj}` are exactly the flags `colFlag j i`
(`UpperTri.exists_colFlag_of_le_colIdeal`), which are linearly ordered
(`UpperTri.le_total_of_le_colIdeal`).  The right-hand cell is the left one transported along
`UpperTri.antiEquivOp`. -/

/-- **`RING_000016` is left serial** (`PROP_000077`, `has_on_left`). -/
@[dart_ring_property]
theorem P_77_left_R_16 (prm : R_16.Param) : P_77.left (R_16 prm) := by
  change P_77.left (UpperTri.UT prm.n (ZMod 2))
  refine ⟨ULift (Fin prm.n), ?_⟩
  exact UpperTri.serial_data_UT prm.n (ZMod 2) Equiv.ulift

/-- **`RING_000016` is right serial** (`PROP_000077`, `has_on_right`). -/
@[dart_ring_property]
theorem P_77_right_R_16 (prm : R_16.Param) : P_77.right (R_16 prm) :=
  P_77.well_defined (UpperTri.antiEquivOp prm.n (ZMod 2)) (P_77_left_R_16 prm)

end

section

/-! ### `RING_000016 = T_n(F_2)` is not quasi-continuous, on either side

DART records `PROP_000109` for `RING_000016` as `has_on_left = has_on_right = false`, both
directly input, with the reasons *"`[[0,0],[0,1]]R + [[0,0],[1,1]]R` is not of the form `eR`"*
(right) and *"symmetry (isomorphic to opposite ring)"* (left).

The reason is written with two `2 × 2` matrices, but the phenomenon is uniform in `n`: the
left-handed mirror of DART's pair is `e = E_11`, `f = E_11 + E_12`, two idempotents of `T_n(F_2)`
with `Re ⊓ Rf = 0` whose sum `Re + Rf` contains `E_12 = f - e`, and `E_12` annihilates all of
`Re + Rf` on the right.  A complemented left ideal has an idempotent generator `u` with `x·u = x`
for all `x` in it (`exists_idempotentGenerator_of_isCompl`), which would force `E_12 = E_12·u = 0`.
So `Re + Rf` is not a direct summand and the second clause of `P_109` fails — note this is
independent of the first clause, which *does* hold (`P_110_left_R_16`, `T_157`).

`UpperTri.exists_idempotent_pair_span_sup` packages the matrix computation for `T_m(K)`,
`1 < m`, over any nontrivial commutative ring. -/

/-- **`RING_000016` is not left quasi-continuous (`PROP_000109`)**, for every `n > 1`. -/
@[dart_ring_property]
theorem not_P_109_left_R_16 (prm : R_16.Param) : ¬ P_109.left (R_16 prm) := by
  intro h
  obtain ⟨e, f, z, he, hf, hef, hz0, hzmem, hzann⟩ :=
    UpperTri.exists_idempotent_pair_span_sup (K := ZMod 2) prm.one_lt_n
  obtain ⟨p, hp⟩ := h.2 e f he hf hef
  obtain ⟨u, huS, hgen⟩ := exists_idempotentGenerator_of_isCompl hp
  exact hz0 (by rw [← hgen z hzmem, hzann u huS])

/-- **`RING_000016` is not right quasi-continuous (`PROP_000109`)**, for every `n > 1`: transport
of `not_P_109_left_R_16` along the anti-automorphism `T_n(F_2) ≃+* T_n(F_2)ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_109_right_R_16 (prm : R_16.Param) : ¬ P_109.right (R_16 prm) := fun h =>
  not_P_109_left_R_16 prm (P_109.well_defined (UpperTri.antiEquivOp prm.n (ZMod 2)).symm h)

end

section

/-! ### `RING_000016 = T_n(F_2)` is a CS ring, on both sides

DART records `PROP_000110` for `RING_000016` as `has_on_left = has_on_right = true`, both directly
input, with the reasons *"Inspection: all rt ideals are summands except the radical and socle, and
those turn out not to be complements"* (right) and *"symmetry (isomorphic to opposite ring)"*
(left).

The "inspection" is an enumeration of the right ideals of the **eight-element** ring `T_2(F_2)`,
but the cell is a claim about every `n > 1`.  It is nevertheless correct for every `n`, and indeed
over every field: `UpperTri.isCSRing_UT` proves that `T_m(K)` is left CS for every `m > 0` and
every field `K`, by exhibiting the summand explicitly.  Writing `V` for the subspace of `Kᵐ`
spanned by the rows of the members of a left ideal `I`, the summand is
`D = {y | every row of y lies in V} = (T_m K)·u`, where `u` is the matrix of the projection onto
`V` along a complement chosen compatibly with the standard flag — that choice is the only place
the ordering of the coordinates (i.e. triangularity) is used.

(An exhaustive machine enumeration of the right-ideal lattices of `T_2(F_2)`, `T_3(F_2)` and
`T_4(F_2)` — 7, 40 and 362 right ideals, the same counts on the left by the symmetry below —
agrees: every one of them is essential in a summand.)

The right-hand side is DART's own reason made into a theorem: `UpperTri.antiEquivOp` is the
isomorphism `T_m(K) ≃+* T_m(K)ᵐᵒᵖ` given by reflection in the antidiagonal. -/

/-- **`RING_000016` is left CS (`PROP_000110`)**, for every `n > 1`. -/
@[dart_ring_property]
theorem P_110_left_R_16 (prm : R_16.Param) : P_110.left (R_16 prm) :=
  fun I _ => UpperTri.isCSRing_UT (K := ZMod 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_of_lt prm.one_lt_n)) I

/-- **`RING_000016` is right CS (`PROP_000110`)**, for every `n > 1`: transport of
`P_110_left_R_16` along the anti-automorphism `T_n(F_2) ≃+* T_n(F_2)ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_110_right_R_16 (prm : R_16.Param) : P_110.right (R_16 prm) :=
  P_110.well_defined (UpperTri.antiEquivOp prm.n (ZMod 2)) (P_110_left_R_16 prm)

end

section

/-- **`PROP_000163` (involutive) holds for `RING_000016`.**  The antidiagonal reflection
`UpperTri.instStarRingUT` is a `StarRing` structure on `T_n(F_2)`. -/
@[dart_ring_property]
theorem P_163_R_16 (prm : R_16.Param) : P_163 (R_16 prm) := by
  dsimp [P_163]
  exact ⟨UpperTri.instStarRingUT⟩

end

section

/-- **`RING_000016` (`T_n(F_2)`) is subdirectly irreducible** (`PROP_000178`): the generic
`P_178_UT` over the field `𝔽_2`. -/
@[dart_ring_property]
theorem P_178_R_16 (prm : R_16.Param) : P_178 (R_16 prm) :=
  P_178_UT (K := ZMod 2) (by have := prm.one_lt_n; omega)

end

end DartLean
