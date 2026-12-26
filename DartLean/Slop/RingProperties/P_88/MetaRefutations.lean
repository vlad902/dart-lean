module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Polynomial.MvPolynomialIntImage
public import DartLean.Slop.Rings.R_100178.Def
public import DartLean.Slop.Rings.R_100162.Def
public import DartLean.Slop.Rings.R_100192.Def
public import DartLean.Slop.Rings.R_100240.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_88`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000088` (ACCP) does not pass to localizations (`METAPROP_000009`).  Witness
(Coykendall–Gotti, *Atomicity in integral domains*, arXiv:2406.02503, §6.1 Example 8, with `p = 2`):
`R = 𝔽₂[M]` for the Puiseux monoid `M = {0} ∪ ℚ_{≥1}` is ACCP (top exponents drop by `≥ 1` along a
proper divisor chain), while its localization at the monomials is a perfect non-field domain of
characteristic `2`, hence has no irreducibles and is not atomic, so not ACCP. -/
@[dart_metaproperty]
theorem not_MP_9_P_88.{u} : ¬ MP_9.{u} P_88 :=
  R_100178.localizationOf_T_R.not_MP_9 (P_88.ulift_iff.mpr R_100178.P_88_left_R)
    (fun h => R_100178.not_P_88_left_T (P_88.ulift_iff.mp h))

/-- `PROP_000088` (ACC on principal left ideals) is not matrix-invariant (`METAPROP_000002`).
Witness: a left-handed variant of P. P. Nielsen's ring (*The behavior of ascending chain conditions
on submodules of bounded finite generation in direct sums*, Israel J. Math. 215 (2016) 339–347),
`NielsenRing = 𝔽₂⟨r, v_p⟩ ⋉ V` (`DartLean/Slop/Rings/R_100162/Def.lean`), which has ACCP on the left while
`M₂(NielsenRing)` has the strictly ascending chain `M₂·[[aₖ, aₖ₊₁], [0, 0]]`. -/
@[dart_metaproperty]
theorem not_MP_2_P_88.{u} : ¬ MP_2.{u} P_88 :=
  (show MatrixRingOf (Matrix (Fin 2) (Fin 2) NielsenRing) NielsenRing from
      ⟨2, two_pos, ⟨RingEquiv.refl _⟩⟩).not_MP_2
    (P_88.ulift_iff.mpr P_88_left_nielsenRing)
    (fun h => not_P_88_left_matrix_nielsenRing (P_88.ulift_iff.mp h))

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_88` -/

/-- **ACCP is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000088`).

Via the finite-stalk engine: every stalk of `BooleanWitness` is `𝔽₂`, whose ideal lattice is
finite, so the poset of principal ideals is finite and `WellFoundedGT` holds.  But
`BooleanWitness` has the strictly increasing chain of **principal** ideals `(t_n)`, where
`t_n` is the indicator of `[0, n)` (`booleanWitnessTrunc`): `t_m * t_n = t_m` for `m ≤ n` gives
the inclusions, and `t_{n+1} ∉ (t_n)` (evaluate at coordinate `n`) gives strictness.

This is the sharpest form of `not_MP_11_P_64`: the failure of Noetherianness for `∏_ℕ 𝔽₂` is
already visible on *principal* ideals.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_88 : ¬ MP_11 P_88 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_ ?_
  · intro K _ _ hfin
    have hfid : Finite (Ideal K) :=
      Finite.of_injective (fun I : Ideal K => (I : Set K)) SetLike.coe_injective
    exact (inferInstance : WellFoundedGT {I : Ideal K // I.IsPrincipal})
  · intro h
    have hwf : WellFoundedGT {I : Ideal BooleanWitness // I.IsPrincipal} := h
    refine not_strictMono_of_wellFoundedGT
      (fun n => (⟨Ideal.span {booleanWitnessTrunc n}, ⟨⟨_, rfl⟩⟩⟩ :
        {I : Ideal BooleanWitness // I.IsPrincipal})) ?_
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact Subtype.mk_lt_mk.mpr (lt_of_le_of_ne
      (booleanWitnessTrunc_span_le (Nat.le_succ n)) (booleanWitnessTrunc_span_ne n))

/-- Every finite ring has ACCP: its ideal lattice — a fortiori the poset of principal ideals — is
finite. -/
theorem P_88_of_finite {R : Type u} [Ring R] [Finite R] : P_88.left R := by
  have _ : Finite (Ideal R) :=
    Finite.of_injective (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  exact (inferInstance : WellFoundedGT {I : Ideal R // I.IsPrincipal})

/-- **`∏_{n ∈ ℕ} 𝔽₂` fails ACCP**, via the truncation idempotents. -/
theorem not_P_88_booleanWitness : ¬ P_88.left BooleanWitness.{u} := by
  intro h
  have hwf : WellFoundedGT {I : Ideal BooleanWitness.{u} // I.IsPrincipal} := h
  refine not_strictMono_of_wellFoundedGT
    (fun n => (⟨Ideal.span {booleanWitnessTrunc.{u} n}, ⟨⟨_, rfl⟩⟩⟩ :
      {I : Ideal BooleanWitness.{u} // I.IsPrincipal})) ?_
  refine strictMono_nat_of_lt_succ fun n => ?_
  exact Subtype.mk_lt_mk.mpr (lt_of_le_of_ne
    (booleanWitnessTrunc_span_le (Nat.le_succ n)) (booleanWitnessTrunc_span_ne n))

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_88 : ¬ MP_6.{u} P_88 :=
  not_MP_6_of_booleanWitness (P_88_of_finite (R := F2Witness.{u})) not_P_88_booleanWitness

end

/-- `PROP_000088` (ACC on principal ideals) does not pass to adic completions (`METAPROP_000013`).
Witness (`DartLean/Slop/Rings/R_100192/Def.lean`): `R = ℤ[X_n : n ∈ ℕ]` is a UFD domain, so it
has `P_88`; along `I = ker(f ↦ (f(δ_m))_m : R → ℤ^ℕ)` the variables are orthogonal idempotents
modulo `I`, which lift to infinitely many nonzero orthogonal idempotents of `R̂_I`, and those kill
`P_88`. -/
@[dart_metaproperty]
theorem not_MP_13_P_88.{u} : ¬ MP_13.{u} P_88 := fun h => by
  obtain ⟨g, hg, h0⟩ := R_100192.exists_orthogonal.{u}
  exact R_100192.not_P_88 hg h0 (h _ R_100192.ker_evalDelta_ne_top (P_88_left_mvPolynomial_int (ULift.{u} ℕ)))

/-- **`MP_10` (centre) — REFUTED.**  DART-unrecorded.  Witness `T = [[ℚ[X], ℚ], [0, ℤ]]`, `ℚ[X]`
acting on `ℚ` by evaluation at `0` (`DartLean/Slop/Rings/R_100240/Def.lean`): `T` has ACC on
principal left ideals (`P_88_left_R_100240`), while its centre `≅ ℤ + Xℚ[X] = R_36` has the
strictly ascending chain `(X) ⊊ (X/2) ⊊ (X/4) ⊊ ⋯` (`R_100240.not_P_88_center`). -/
@[dart_metaproperty]
theorem not_MP_10_P_88.{u} : ¬ MP_10.{u} P_88 := fun h =>
  R_100240.not_P_88_center
    (P_88.transfer (Subring.centerCongr ULift.ringEquiv)
      (h (P_88.ulift_iff.mpr P_88_left_R_100240)))

end DartLean
