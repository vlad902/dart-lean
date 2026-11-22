module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Regular.StableRange

@[expose] public section

universe u

namespace DartLean

/-! # `T_100090` — a semilocal ring with nil radical is co-Hopfian on both sides

**Citation** (`T_100090/CITE.yaml`): T. Y. Lam, *Exercises in Classical Ring Theory*, 2nd ed.,
Springer (2003), Ex. 21.23 and its comment, p. 308: if `J(R)` is nil and `R / J(R)` is
unit-regular, every non-unit is a left and a right zero-divisor; in particular this holds for
semilocal rings with nil radical (`R / J` semisimple, hence unit-regular).

**Strengthening.**  None: the statement is exactly the entry.

Proof (left-handed, `P_83.left`: an element with zero left annihilator is a unit).  Let `x` have
`y x = 0 ⟹ y = 0` and suppose `x` is not a unit.  `S = R / J` is semisimple, hence unit-regular
(`isUnit_of_isSemisimpleRing`): `x̄ = x̄ w̄ x̄` with `w̄` a unit, which lifts to a unit `w` of `R`.
`a = x w` has `ā` idempotent, and `ā ≠ 1` (else `x̄`, hence `x`, is a unit).  `h = 1 - a` has
`h - h²` nil, so `f = 1 - (1 - hⁿ)ⁿ` is an idempotent lift of `h̄ ≠ 0` commuting with `h`;
`n = f h - f ∈ J` is nilpotent with `f n = n f = n`.  Taking `k` least with `f nᵏ = 0` (`k ≥ 1`
as `f ≠ 0`), `y = f nᵏ⁻¹ ≠ 0` has `y h = y (f + n) = y`, i.e. `y a = 0`, so `y x = 0`. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_100090`. -/
theorem P_83_left_of_P_24_of_P_22 (h24 : P_24 R) (h22 : P_22 R) : P_83.left R := by
  intro x hx
  by_contra hxu
  set J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  have : IsArtinianRing (R ⧸ J) := h24
  have hss : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨w', hw'⟩ := isUnitRegular_of_isSemisimpleRing (R ⧸ J) (π x)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := J) (w' : R ⧸ J)
  have hwu : IsUnit w := isUnit_of_isUnit_quotient_jacobson R (hw ▸ w'.isUnit)
  set a := x * w with ha
  have hπa : π a = π x * w' := by rw [ha, map_mul]; exact congrArg _ hw
  have haidem : π a * π a = π a := by
    rw [hπa, ← mul_assoc, ← hw']
  have ha1 : π a ≠ 1 := by
    intro h1
    apply hxu
    refine isUnit_of_isUnit_quotient_jacobson R ?_
    have : π x = (w'⁻¹ : (R ⧸ J)ˣ) := by
      rw [← mul_one (π x), ← w'.mul_inv, ← mul_assoc, ← hπa, h1, one_mul]
    rw [show Ideal.Quotient.mk (Ring.jacobson R) x = π x from rfl, this]
    exact Units.isUnit _
  set h := 1 - a with hh
  have hπh : π h * π h = π h := by
    rw [hh, map_sub, map_one]
    exact (IsIdempotentElem.one_sub haidem).eq
  have hπh0 : π h ≠ 0 := by
    rw [hh, map_sub, map_one, sub_ne_zero]; exact ha1.symm
  -- `h - h²` is nil
  have hJ : h - h ^ 2 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, pow_two, hπh, sub_self]
  obtain ⟨N, hN⟩ := h22 _ hJ
  have hN' : (h - h ^ 2) ^ (N + 1) = 0 := by rw [pow_succ, hN, zero_mul]
  set f := 1 - (1 - h ^ (N + 1)) ^ (N + 1) with hf
  have hfi : IsIdempotentElem f := isIdempotentElem_one_sub_one_sub_pow_pow h (N + 1) hN'
  have hcomm : Commute f h :=
    (Commute.one_left h).sub_left
      (((Commute.one_left h).sub_left ((Commute.refl h).pow_left (N + 1))).pow_left (N + 1))
  have hπf : π f = π h := by
    have hpow : ∀ k : ℕ, π h ^ (k + 1) = π h := fun k => by
      induction k with
      | zero => rw [pow_one]
      | succ k ih => rw [pow_succ, ih, hπh]
    have hpow' : ∀ k : ℕ, (1 - π h) ^ (k + 1) = 1 - π h := fun k => by
      induction k with
      | zero => rw [pow_one]
      | succ k ih => rw [pow_succ, ih]; exact (IsIdempotentElem.one_sub hπh).eq
    rw [hf, map_sub, map_one, map_pow, map_sub, map_one, map_pow, hpow, hpow', sub_sub_cancel]
  have hf0 : f ≠ 0 := fun h0 => hπh0 (by rw [← hπf, h0, map_zero])
  set n := f * h - f with hn
  have hnJ : n ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hn, map_sub, map_mul, hπf, hπh, sub_self]
  have hfn : f * n = n := by rw [hn, mul_sub, ← mul_assoc, hfi.eq]
  have hnf : Commute n f := by
    rw [hn]; exact ((Commute.refl f).mul_left hcomm.symm).sub_left (Commute.refl f)
  obtain ⟨M, hM⟩ := h22 _ hnJ
  have hex : ∃ k, f * n ^ k = 0 := ⟨M, by rw [hM, mul_zero]⟩
  classical
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hk, h0, pow_zero, mul_one] at this
    exact hf0 this
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  set y := f * n ^ k' with hy
  have hy0 : y ≠ 0 := Nat.find_min hex (by omega)
  have hyn : y * n = 0 := by
    have := Nat.find_spec hex
    rw [← hk, hk'] at this
    rw [hy, mul_assoc, ← pow_succ]; exact this
  have hyf : y * f = y := by
    rw [hy, mul_assoc, ((hnf.pow_left k').eq), ← mul_assoc, hfi.eq]
  have hyh : y * h = y := by
    have : f * h = f + n := by rw [hn]; abel
    rw [← hyf, mul_assoc, this, mul_add, hyf, hyn, add_zero]
  have hya : y * a = 0 := by
    have : a = 1 - h := by rw [hh]; abel
    rw [this, mul_sub, mul_one, hyh, sub_self]
  apply hy0
  apply hx
  have : y * x * w = 0 := by rw [mul_assoc, ← ha, hya]
  obtain ⟨wu, rfl⟩ := hwu
  have := congrArg (· * (↑wu⁻¹ : R)) this
  simpa [mul_assoc] using this

/-- **`T_100090`**: a semilocal ring with nil Jacobson radical is co-Hopfian on both
sides. -/
@[dart_ring_theorem]
theorem T_100090 :
    P_24 R ∧ P_22 R → P_83.left R ∧ P_83.right R :=
  fun ⟨h24, h22⟩ => ⟨P_83_left_of_P_24_of_P_22 h24 h22,
    P_83_left_of_P_24_of_P_22 (R := Rᵐᵒᵖ) ((P_24.symmetric_iff R).mp h24)
      ((P_22.symmetric_iff R).mp h22)⟩

end DartLean
