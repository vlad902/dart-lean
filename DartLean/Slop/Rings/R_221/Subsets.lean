module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Rings.R_221.Coord
public import DartLean.Ring
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! # Subsets of `RING_000221`

DART records the Jacobson radical, the nilpotents, both singular ideals and both socles as `{0}`.
The units, zero divisors and idempotents are determined coordinatewise: a periodic sequence is a
unit iff every entry is `±1`, a zero divisor iff some entry is `0` (killed by the indicator of
that entry's residue class mod a period), and idempotent iff every entry is `0` or `1`.
-/

/-- DART's `SUBSET_000008` (left socle) for `RING_000221`: `{0}`.  The coordinate evaluations
separate points into `ℤ`. -/
@[dart_ring_fact]
theorem R_221_socle_eq : Ring.socle R_221 = ⊥ :=
  socle_eq_bot_of_intHom_separating fun b hb => by
    by_contra hc
    push Not at hc
    exact hb (R_221.eq_zero_of_ev fun n => hc (R_221.ev n).toAddMonoidHom)

/-- DART's `SUBSET_000007` (right socle) for `RING_000221`: `{0}`; `R_221` is commutative. -/
@[dart_ring_fact]
theorem R_221_socle_op_eq : Ring.socle R_221ᵐᵒᵖ = ⊥ := by
  rw [socle_op_eq_map_toOpposite, R_221_socle_eq, Ideal.map_bot]

/-- DART's `SUBSET_000002` (units) for `RING_000221`: the sequences with every entry `±1`
(each such sequence squares to `1`). -/
@[dart_ring_fact]
theorem R_221_units_eq :
    units R_221 = {x : R_221 | ∀ n, R_221.ev n x = 1 ∨ R_221.ev n x = -1} := by
  ext x
  refine ⟨fun hx n => Int.isUnit_iff.mp (R_221.isUnit_ev hx n), fun hx => ?_⟩
  have h : x * x = 1 := R_221.ext_ev fun n => by
    rw [map_mul, map_one]
    rcases hx n with h | h <;> rw [h] <;> norm_num
  exact ⟨⟨x, x, h, h⟩, rfl⟩

/-- DART's `SUBSET_000009` (zero divisors) for `RING_000221`: the sequences with some entry `0`.
If `x k = 0` and `x` has period `m`, the indicator of `{i | i ≡ k mod m}` kills `x`. -/
@[dart_ring_fact]
theorem R_221_zeroDivisors_eq :
    zeroDivisors R_221 = {x : R_221 | ∃ n, R_221.ev n x = 0} := by
  ext x
  change x ∉ nonZeroDivisors R_221 ↔ ∃ n, R_221.ev n x = 0
  rw [mem_nonZeroDivisors_iff_right]
  push Not
  constructor
  · rintro ⟨y, hyx, hy⟩
    by_contra! hx
    exact hy (R_221.eq_zero_of_ev fun n => by
      have := congrArg (R_221.ev n) hyx
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (hx n))
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, hper⟩ := x.property
    let y : R_221 := ⟨fun i => if i % m = k % m then 1 else 0, ⟨m, hm, fun i => by
      simp only [Nat.add_mod_right]⟩⟩
    refine ⟨y, R_221.ext_ev fun n => ?_, fun h => ?_⟩
    · rw [map_mul, map_zero, R_221.ev_apply, R_221.ev_apply]
      change (if n % m = k % m then (1 : ℤ) else 0) * x.val n = 0
      split_ifs with h
      · rw [← R_221.level_apply_mod (n := m) hper n, h, R_221.level_apply_mod (n := m) hper k]
        simpa using hk
      · simp
    · have := congrArg (R_221.ev k) h
      simp [y] at this

/-- DART's `SUBSET_000004` (idempotents) for `RING_000221`: the sequences with every entry `0`
or `1`, i.e. the indicators of finite unions of residue classes. -/
@[dart_ring_fact]
theorem R_221_idempotents_eq :
    idempotents R_221 = {x : R_221 | ∀ n, R_221.ev n x = 0 ∨ R_221.ev n x = 1} := by
  ext x
  change x * x = x ↔ _
  constructor
  · intro hx n
    have h := congrArg (R_221.ev n) hx
    rw [map_mul] at h
    have : R_221.ev n x * (R_221.ev n x - 1) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · intro hx
    refine R_221.ext_ev fun n => ?_
    rw [map_mul]
    rcases hx n with h | h <;> rw [h] <;> norm_num

end DartLean
