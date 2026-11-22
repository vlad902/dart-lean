module

public import DartLean.Slop.Rings.R_96.Def
public import DartLean.Slop.Socle.SubringPiFieldSocle
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Products.EvConstUnits
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_96_nilpotents_eq : nilpotents R_96 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

/-- DART's recorded Jacobson radical `{0}`: each coordinate evaluation `R → ℚ` is onto a field, so
its kernel is maximal, and those kernels meet in `0`. -/
@[dart_ring_fact]
theorem R_96_jacobson_eq : Ring.jacobson R_96 = ⊥ := EvConst.jacobson_eq_bot S_96


/-- DART's `SUBSET_000008` (left socle) for `RING_00096`: `⊕ ℚ`, the finitely supported
sequences.  Each `ℚ · δᵢ` is a minimal ideal, and every minimal ideal is one of these
(`SubringPiSocle.socle_evConst`). -/
@[dart_ring_fact]
theorem R_96_socle_eq : Ring.socle R_96 = SubringPiSocle.finsupp (EvConst S_96) :=
  SubringPiSocle.socle_evConst S_96

/-- DART's `SUBSET_000007` (right socle) for `RING_00096`: `R_96` is commutative, so the right
socle is the `op`-image of `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_96_socle_op_eq :
    Ring.socle R_96ᵐᵒᵖ =
      (SubringPiSocle.finsupp (EvConst S_96)).map
        (RingEquiv.toOpposite R_96 : R_96 →+* R_96ᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, R_96_socle_eq]

/-- The idempotents of Nicholson's `R(ℚ, ℤ)` are the `0/1` sequences. -/
theorem R_96_mem_idempotents_iff (x : R_96) :
    x ∈ idempotents R_96 ↔ ∀ i, x.val i = 0 ∨ x.val i = 1 :=
  isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- `idempotents R_96` as a set (`R_96_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_96_idempotents_eq :
    (idempotents R_96 : Set R_96) = {x : R_96 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun y => R_96_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_96_units_eq : units R_96 = {x | (∀ n, x.val n ≠ 0) ∧
    ∃ b ∈ S_96, b⁻¹ ∈ S_96 ∧ ∃ N, ∀ i ≥ N, x.val i = b} := by
  ext x
  exact EvConst.isUnit_iff S_96 x

@[dart_ring_fact]
theorem R_96_zeroDivisors_eq : zeroDivisors R_96 = {x | ∃ n, x.val n = 0} := by
  ext x
  exact EvConst.mem_zeroDivisors_iff S_96 x

end DartLean
