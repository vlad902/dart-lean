module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Products.PiNilpotencyIndex
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace DartLean

universe u

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000022`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_22` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_22 : MP_7 P_22 := by
  dsimp [MP_7, P_22, RingProperty.left]
  intro R _ e he h q hq
  exact (Corner.isNilpotent_coe_iff he).1 (h q.val ((mem_corner_jacobson_iff he).1 hq))

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000022`).

`J(eRe) = e J(R) e` (`mem_corner_jacobson_iff`, `DartLean/Slop/Radicals/JacobsonIdempotent.lean`), so an
element of `J(eRe)` is an element of `J(R)`, hence nilpotent in `R` — and nilpotence in the corner
is the same statement as nilpotence in `R` (`Corner.isNilpotent_coe_iff`).  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_22 : MP_8 P_22 := MP_8_of_MP_7 MP_7_P_22

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART records `METAPROP_000006` false for `PROP_000022` but leaves `METAPROP_000005` unrecorded;
both are settled here. -/

/-- **Finite products — TRUE.**  An element of `J(∏ᵢRᵢ) = ∏ᵢJ(Rᵢ)` is nilpotent in every
coordinate, and over a finite index type the sup of the finitely many degrees is a single
degree that works (`PiNilIndex.isNilpotent_pi_of_finite`). -/
@[dart_metaproperty]
theorem MP_5_P_22 : MP_5.{u} P_22 := by
  classical
  dsimp [MP_5, P_22, RingProperty.left]
  intro ι _ _ R _ hR x hx
  rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hx
  exact PiNilIndex.isNilpotent_pi_of_finite fun i => hR i (x i) (hx i)

/-! ### `MP_11` (locality) is **TRUE** for `P_22` -/

/-- **`MP_11` is TRUE for `P_22` (nil radical).**  DART-unrecorded.  Let `x ∈ J(R)` and `𝔭`
prime, `𝔭 ⊆ 𝔪` maximal.  Then `x/1 ∈ 𝔪R_𝔪 = J(R_𝔪)`, which is nil by hypothesis, so a power
of `x/1` vanishes and `x/1 ∈ 𝔭R_𝔪`, i.e. `x ∈ 𝔭`.  Hence `x` lies in every prime and is
nilpotent. -/
@[dart_metaproperty]
theorem MP_11_P_22 : MP_11 P_22 := by
  intro R _ _ H x hx
  refine (nilpotent_iff_mem_prime).mpr fun p hp => ?_
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hxm : x ∈ m := Ring.jacobson_le_of_isMaximal m hx
  have hmem : algebraMap R (Localization.AtPrime m) x ∈
      Ring.jacobson (Localization.AtPrime m) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hxm
  obtain ⟨n, hn⟩ := @H m hm.isPrime _ hmem
  have hd : Disjoint (m.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun a ha hap => ha (hpm hap)
  have hpp := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl
    (Localization.AtPrime m) p hp hd
  have : algebraMap R (Localization.AtPrime m) x ∈ p.map (algebraMap R _) :=
    hpp.mem_of_pow_mem n (by rw [hn]; exact zero_mem _)
  rw [← IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m) hp hd]
  exact this

end DartLean
