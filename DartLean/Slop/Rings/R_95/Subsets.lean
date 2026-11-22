module

public import DartLean.Slop.Rings.R_95.Def
public import DartLean.Slop.Socle.SubringPiFieldSocle
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Products.EvConstUnits
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_95_nilpotents_eq : nilpotents R_95 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

/-- DART's recorded Jacobson radical `{0}`: each coordinate evaluation `R → ℚ` is onto a field, so
its kernel is maximal, and those kernels meet in `0`. -/
@[dart_ring_fact]
theorem R_95_jacobson_eq : Ring.jacobson R_95 = ⊥ := EvConst.jacobson_eq_bot S_95


/-- DART's `SUBSET_000008` (left socle) for `RING_00095`: `⊕ ℚ`, the finitely supported
sequences.  Each `ℚ · δᵢ` is a minimal ideal, and every minimal ideal is one of these
(`SubringPiSocle.socle_evConst`). -/
@[dart_ring_fact]
theorem R_95_socle_eq : Ring.socle R_95 = SubringPiSocle.finsupp (EvConst S_95) :=
  SubringPiSocle.socle_evConst S_95

/-- DART's `SUBSET_000007` (right socle) for `RING_00095`: `R_95` is commutative, so the right
socle is the `op`-image of `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_95_socle_op_eq :
    Ring.socle R_95ᵐᵒᵖ =
      (SubringPiSocle.finsupp (EvConst S_95)).map
        (RingEquiv.toOpposite R_95 : R_95 →+* R_95ᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, R_95_socle_eq]

/-- The idempotents of Nicholson's `R(ℚ, ℤ_(2))` are the `0/1` sequences. -/
theorem R_95_mem_idempotents_iff (x : R_95) :
    x ∈ idempotents R_95 ↔ ∀ i, x.val i = 0 ∨ x.val i = 1 :=
  isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- `idempotents R_95` as a set (`R_95_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_95_idempotents_eq :
    (idempotents R_95 : Set R_95) = {x : R_95 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun y => R_95_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_95_units_eq : units R_95 = {x | (∀ n, x.val n ≠ 0) ∧
    ∃ b ∈ S_95, b⁻¹ ∈ S_95 ∧ ∃ N, ∀ i ≥ N, x.val i = b} := by
  ext x
  exact EvConst.isUnit_iff S_95 x

@[dart_ring_fact]
theorem R_95_zeroDivisors_eq : zeroDivisors R_95 = {x | ∃ n, x.val n = 0} := by
  ext x
  exact EvConst.mem_zeroDivisors_iff S_95 x

end DartLean
