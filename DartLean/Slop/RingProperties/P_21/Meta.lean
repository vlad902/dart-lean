module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.Products.PiChainConditions

@[expose] public section

namespace DartLean

universe u

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000021`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_21` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_21 : MP_7 P_21 := by
  dsimp [MP_7, P_21, RingProperty.left]
  intro R _ e he h
  exact isNilpotent_jacobson_corner_of_isNilpotent he h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000021`).

`DartLean/Slop/Radicals/JacobsonIdempotent.lean` already proves exactly this transfer for an *arbitrary*
idempotent: `J(eRe) = e J(R) e` (`mem_corner_jacobson_iff`) propagates to powers
(`val_mem_jacobson_pow_of_mem_jacobson_pow`), so `J(R) ^ n = 0` forces `J(eRe) ^ n = 0`.
(The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_21 : MP_8 P_21 := MP_8_of_MP_7 MP_7_P_21

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART records `METAPROP_000006` false for `PROP_000021` but leaves `METAPROP_000005` unrecorded;
both are settled here. -/

/-- **Finite products — TRUE.**  `J(∏ᵢ Rᵢ) = ∏ᵢ J(Rᵢ)` holds with no finiteness
(`PiIdeal.jacobson_pi`), a power of a product ideal sits inside the product of the powers
(`PiIdeal.pi_pow_le`), and over a finite index type the single exponent `sup ᵢ Nᵢ` kills every
coordinate at once. -/
@[dart_metaproperty]
theorem MP_5_P_21 : MP_5.{u} P_21 := by
  classical
  dsimp [MP_5, P_21, RingProperty.left]
  intro ι _ _ R _ hR
  cases nonempty_fintype ι
  choose N hN using hR
  have key : Ideal.pi (fun i => Ring.jacobson (R i)) ^ (Finset.univ.sup N)
      ≤ (⊥ : Ideal (∀ i, R i)) := by
    refine (PiIdeal.pi_pow_le _ _).trans ?_
    intro x hx
    have hxi : ∀ i, x i = 0 := by
      intro i
      have hle : Ring.jacobson (R i) ^ (Finset.univ.sup N) ≤ Ring.jacobson (R i) ^ (N i) :=
        Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i))
      have hmem := hle ((Ideal.mem_pi _ _).mp hx i)
      rw [hN i] at hmem
      simpa using hmem
    simpa [Submodule.mem_bot, funext_iff] using hxi
  refine ⟨Finset.univ.sup N, ?_⟩
  rw [PiIdeal.jacobson_pi]
  exact le_bot_iff.mp key

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both **TRUE** -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000021`).

`J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`) and `Mₙ(I)^k ≤ Mₙ(I^k)` (`matrix_ideal_pow_le`,
proved entrywise from `(AB)ᵢⱼ = ∑ₖ AᵢₖBₖⱼ ∈ I·I'`), so `J(R)^k = 0` forces `J(Mₙ(R))^k = 0` with
the *same* nilpotency index — `isNilpotent_ring_jacobson_matrix` in
`DartLean/Slop/Radicals/MatrixJacobson.lean`. -/
@[dart_metaproperty]
theorem MP_2_P_21 : MP_2 P_21 := by
  dsimp [MP_2, P_21, RingProperty.left]
  intro R _ n _ h
  exact isNilpotent_ring_jacobson_matrix h

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000021`).

Free from `MP_2_P_21` and `MP_8_P_21` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_21 : MP_1 P_21 := MP_1_of_MP_2_and_MP_8 MP_2_P_21 MP_8_P_21

/-! ### Polynomial rings (`MP_12`) — **TRUE**, via Amitsur's theorem

DART-unrecorded (`METAPROP_000012` has no record for `PROP_000021`);
settled by formalizing Amitsur's theorem in
`DartLean/Slop/Radicals/Amitsur.lean`.

`MP_12 P_21` is true, and the two halves pull in opposite directions.  `J(R)[X] ⊆ J(R[X])` is
free when `J(R)` is nilpotent (a nilpotent ideal lies in the radical, and `J(R)^k = 0` gives
`(J(R)[X])^k = 0`).  For the reverse — the one that matters — **Amitsur's theorem** (Lam, *A First
Course in Noncommutative Rings*, 2nd ed., Theorem 5.10) gives `J(R[X]) = N[X]` with
`N = J(R[X]) ∩ R` nil, hence `N ⊆ J(R)`, hence `N^k = 0` and `J(R[X])^k = (N[X])^k = 0`: the
nilpotency index does not even grow.

Engine: `DartLean/Slop/Radicals/Amitsur.lean` (`Amitsur.isNilpotent_jacobson_polynomial`, built on
`Amitsur.jacobson_polynomial_le : J(R[X]) ≤ (J R)[X]` and
`Amitsur.polynomialIdeal_pow_le : (I[X])^k ≤ (I^k)[X]`). -/

/-- **Polynomial rings.**  `J(R)` nilpotent `⟹` `J(R[X])` nilpotent, with the same index. -/
@[dart_metaproperty]
theorem MP_12_P_21 : MP_12 P_21 := by
  dsimp [MP_12, P_21, RingProperty.left]
  intro R _ h
  exact Amitsur.isNilpotent_jacobson_polynomial h

end DartLean
