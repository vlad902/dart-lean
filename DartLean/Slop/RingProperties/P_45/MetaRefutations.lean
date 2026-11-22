module

public import DartLean.Slop.Rings.R_100194.TruncatedSeqWitness
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Metaproperty refutations for `P_45`

Hand-written `not_MP_<k>_P_45` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-- Every finite ring is strongly π-regular: the powers of any element repeat. -/
theorem P_45_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_45.left (PiNilIndex.NilFactor.{u} i) :=
  fun x => PiNilIndex.exists_pow_eq_pow_succ_mul x

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` is not strongly π-regular.**  `(2)ᵢⁿ = (2)ᵢⁿ⁺¹y` says
`(2)ᵢⁿ = (2)ᵢⁿ·z` with `z = (2)ᵢ·y` in the radical, forcing `(2)ᵢⁿ(1 - z) = 0` with `1 - z` a
unit, i.e. `(2)ᵢⁿ = 0` — false in coordinate `i = n`. -/
theorem not_P_45_nilProd : ¬ P_45.left PiNilIndex.NilProd.{u} := by
  intro h
  obtain ⟨n, y, _hn, hxy⟩ := h PiNilIndex.twoElt.{u}
  refine PiNilIndex.pow_ne_pow_mul (n := n) (z := PiNilIndex.twoElt.{u} * y)
    (Ideal.mul_mem_right _ _ PiNilIndex.twoElt_mem_jacobson) ?_
  rw [← mul_assoc, ← pow_succ]
  exact hxy

/-- **Arbitrary products — REFUTED** (DART's recorded `METAPROP_000006` value, now proved). -/
@[dart_metaproperty]
theorem not_MP_6_P_45 : ¬ MP_6.{u} P_45 := fun h =>
  not_P_45_nilProd (h PiNilIndex.NilFactor.{u} P_45_nilFactor)

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000045`).  `MP_14 P_45` is **false**: in `R⟦X⟧` the element `X` satisfies no relation
`Xⁿ = X^{n+1} y`, since the `n`-th coefficient of `X^{n+1} y = Xⁿ · (X y)` is
`constantCoeff (X y) = 0` while `coeff n (Xⁿ) = 1` (`X_pow_ne_X_pow_mul`,
`DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`).  A field is the witness — every field is strongly
π-regular.

Conceptually this is the order function: `X` has order `1` and `X^{n+1} y` has order `≥ n+1`, so
the descending chain `X R⟦X⟧ ⊋ X² R⟦X⟧ ⊋ ⋯` never stabilizes, which is exactly the failure of
strong π-regularity (Dischinger, *C. R. Acad. Sci. Paris* **283** (1976) 571–573: strong
π-regularity is left-right symmetric and equivalent to DCC on the chains `aⁿR`).

DART already records `MP_12 P_45` false. -/

/-- A field is strongly π-regular (take `n = 1`, `y = x⁻¹`). -/
theorem QWitness.p45 : P_45.left QWitness.{u} := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, 0, one_pos, by simp⟩
  · exact ⟨1, x⁻¹, one_pos, by
      simp only [pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]⟩

end

/-- **`MP_13` fails for `P_45` (strongly π-regular).**  DART-unrecorded.  Witness
`A = ℚ·1 + ⨁ᵢ ℚ[t]/(t^{(i+1)²})` (strongly π-regular, `R_100194.P_45_ring`) completed at
`I = (t eᵢ : i ∈ ℕ)`: `x̂ = ∑ᵢ t^{i+1} eᵢ` lies in `J(Â)` but is not nilpotent, so `Â` is not even
π-regular (`R_100194.not_P_46_completion`). -/
@[dart_metaproperty]
theorem not_MP_13_P_45.{u} : ¬ MP_13.{u} P_45 := fun h =>
  R_100194.not_P_46_completion (K := ULift.{u} ℚ)
    (T_125 (h _ R_100194.I_ne_top R_100194.P_45_ring))

end DartLean
