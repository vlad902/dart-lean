module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Matrix.CornerMorita
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_83` (co-Hopfian: every left-annihilator-free element is a unit)

DART's `metaproperties.yaml` for `PROP_000083` records `METAPROP_000001` (Morita),
`METAPROP_000003` (subrings), `METAPROP_000004` (quotients) and `METAPROP_000012` all **false**,
and says nothing about `METAPROP_000008` (full-idempotent corners).  `MP_8` is **true**, and is
proved below.

## What the property is, module-theoretically

`P_83 R` says that every `x ∈ R` whose *left* annihilator vanishes is a unit.  Left multiplication
`y ↦ y x` is an endomorphism of the left module `_R R` (and every endomorphism of `_R R` is of this
form), and `x` is a unit exactly when that endomorphism is bijective, so `P_83 R` is precisely

> the left regular module `_R R` is **co-Hopfian**: every injective endomorphism is surjective.

Co-Hopfian-ness is inherited by direct summands (`f : A → A` injective extends to `f ⊕ id_B` on
`A ⊕ B`, which is injective, hence surjective, hence `f` is), and for a **full** idempotent `e` the
left `eRe`-module `eRe` corresponds to the summand `Re` of `_R R`.  That is the conceptual reason
`MP_8` holds — and the reason it is *not* free from the generic engines: the hypothesis is about
`Module.End`, not about the ideal lattice.

## Why `MP_1` (Morita) is nevertheless false, consistently

Co-Hopfian-ness of a module does **not** pass to finite direct *sums* — the standard failure of
`MP_2` for this property — so DART's `MP_1 = false` is entirely on the matrix leg.  With
`MP_1 ↔ MP_2 ∧ MP_8` (`MP_8_of_MP_1` / `MP_1_of_MP_2_and_MP_8`) this leaves `MP_8` free to hold,
the same true-corner/false-matrix split already recorded for `P_7` (Baer), `P_92` (continuous) and
`P_98` (simple socle).

## The proof

Entirely elementary, through the Peirce completion `t := x + (1 - e)` of `x ∈ eRe`
(`Corner.addOneSub`, `DartLean/Slop/Matrix/CornerMorita.lean`), which satisfies `e t = t e = x`:

* if `x` has zero left annihilator **in `eRe`** then `t` has zero left annihilator **in `R`**
  (`Corner.eq_zero_of_mul_addOneSub_eq_zero`) — this is the only step that uses fullness, and it is
  exactly the step that fails for a general idempotent: from `y t = 0` one only learns that the
  truncations `e b y` of `y` kill `x`, hence vanish, and it takes `1 = ∑ᵢ aᵢ e bᵢ` to conclude
  `y = 0` from that;
* `P_83 R` then makes `t` a unit of `R`, and `e t⁻¹ e` inverts `x` in `eRe`
  (`Corner.isUnit_of_isUnit_addOneSub`, which needs no fullness).
-/

/-- **`MP_8` for `P_83` (co-Hopfian)**: a full-idempotent corner `eRe` of a co-Hopfian ring is
co-Hopfian.  DART-unrecorded (`METAPROP_000008` has no entry for `PROP_000083`). -/
@[dart_metaproperty]
theorem MP_8_P_83 : MP_8 P_83 := by
  dsimp [MP_8, P_83, RingProperty.left]
  intro R _ e he hfull hR q hq
  exact Corner.isUnit_of_isUnit_addOneSub he
    (hR _ fun _ hy => Corner.eq_zero_of_mul_addOneSub_eq_zero he hfull hq hy)

universe u

/-! ## Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000083`). -/

/-- **An arbitrary product of co-Hopfian rings is co-Hopfian.**

Both halves are coordinatewise, with nothing to keep uniform:

* *hypothesis*: if `y * x = 0` forces `y = 0` in `∏ᵢRᵢ`, then in each coordinate `yᵢ * xᵢ = 0`
  forces `yᵢ = 0` — feed the hypothesis the single-coordinate element `Pi.single i yᵢ`, which is
  killed in every other coordinate automatically.  So each `xᵢ` is a non-left-zero-divisor;
* *conclusion*: `x` is a unit of a product **iff** every `xᵢ` is a unit of `Rᵢ`
  (`Pi.isUnit_iff`) — the inverse is assembled coordinatewise.

No finiteness and no uniform bound; this is the same shape as `MP_6_P_11`,
and the unit-reassembly step is the one used for `MP_6_P_157`. -/
@[dart_metaproperty]
theorem MP_6_P_83 : MP_6.{u} P_83 := by
  classical
  dsimp [MP_6, P_83, RingProperty.left]
  intro ι _ R _ h x hx
  rw [Pi.isUnit_iff]
  intro i
  refine h i (x i) fun y hy => ?_
  have hs : (Pi.single i y : ∀ j, R j) * x = 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simpa using hy
    · simp [hj]
  have := congrFun (hx _ hs) i
  simpa using this

/-- **Finite products.**  The special case of `MP_6_P_83` via the generic bridge `MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_83 : MP_5.{u} P_83 := MP_5_of_MP_6 MP_6_P_83

/-! ### `MP_11` ("is local") is **TRUE** for `P_83` -/

section

/-- **`MP_11` ("is local") is TRUE for `P_83`.**  DART-unrecorded.  Commutatively, co-Hopfian means
"every non-zero-divisor is a unit".  A non-zero-divisor `x` of `R` stays one in every localization
(`IsLocalization.nonZeroDivisors_le_comap`), so by hypothesis `x/1` is a unit in `R_𝔪` for every
maximal `𝔪`, i.e. `x ∉ 𝔪`; lying in no maximal ideal, `x` is a unit. -/
@[dart_metaproperty]
theorem MP_11_P_83 : MP_11.{u} P_83 := by
  intro R _ _ H x hx
  by_contra hu
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun h => hu (Ideal.span_singleton_eq_top.mp h))
  have hnzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff.mpr ⟨fun y hy => hx y (by rwa [mul_comm]),
    fun y hy => hx y hy⟩
  have hloc := IsLocalization.nonZeroDivisors_le_comap m.primeCompl (Localization.AtPrime m) hnzd
  have hunit : IsUnit (algebraMap R (Localization.AtPrime m) x) :=
    H m _ fun y hy => (mem_nonZeroDivisors_iff.mp hloc).2 y hy
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m x).mp hunit
    (hxm (Ideal.mem_span_singleton_self x))

end

end DartLean
