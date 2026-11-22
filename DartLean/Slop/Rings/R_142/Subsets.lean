module

public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Socle.R93Tensor

@[expose] public section

namespace DartLean

/-- `R_142` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_142_zeroDivisors_eq : zeroDivisors R_142 = (units R_142)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_142

/-- `Ring.socle R_142` as a set (`DartLean.R_142.mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_142_socle_eq :
    (Ring.socle R_142 : Set R_142) = {x : R_142 | R_142.counit x = 0 ∧ R_142.counit' x = 0} :=
  Set.ext fun y => DartLean.R_142.mem_socle_iff (x := y)

/-- **`SUBSET_000007` (right socle) for `RING_000142`**: also `C ⊗ C`; `R_142` is semiprime, so its
left and right socles coincide. -/
theorem R_142_mem_socle_op_iff (x : R_142ᵐᵒᵖ) :
    x ∈ Ring.socle R_142ᵐᵒᵖ ↔ R_142.counit x.unop = 0 ∧ R_142.counit' x.unop = 0 :=
  R_142.op_mem_socle_op_iff x.unop

/-- `Ring.socle R_142ᵐᵒᵖ` as a set (`R_142_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_142_socle_op_eq :
    (Ring.socle R_142ᵐᵒᵖ : Set R_142ᵐᵒᵖ) =
      {x : R_142ᵐᵒᵖ | R_142.counit x.unop = 0 ∧ R_142.counit' x.unop = 0} :=
  Set.ext fun y => R_142_mem_socle_op_iff (x := y)

/-- `units R_142` as a set (`DartLean.R_142.mem_units_iff`). -/
@[dart_ring_fact]
theorem R_142_units_eq :
    (units R_142 : Set R_142) = {x : R_142 | Function.Bijective (R_142.toEndVV x)} :=
  Set.ext fun y => DartLean.R_142.mem_units_iff (x := y)

/-- `idempotents R_142` as a set (`DartLean.R_142.mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_142_idempotents_eq :
    (idempotents R_142 : Set R_142) =
      {x : R_142 | ∃ (p q : Submodule ℚ R_142.VV) (h : IsCompl p q), R_142.toEndVV x = p.projection
        q h} :=
  Set.ext fun y => DartLean.R_142.mem_idempotents_iff (x := y)

/-- `nilpotents R_142` as a set (`DartLean.R_142.mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_142_nilpotents_eq :
    (nilpotents R_142 : Set R_142) =
      {x : R_142 | R_142.counit x ∈ nilpotents R_93 ∧ R_142.counit' x ∈ nilpotents R_93 ∧ ∀ n : ℕ,
        R_142.counit (x ^ n) = 0 → R_142.counit' (x ^ n) = 0 → R_142.toEndVV (x ^ n) ^
        (Module.finrank ℚ (LinearMap.range (R_142.toEndVV (x ^ n))) + 1) = 0} :=
  Set.ext fun y => DartLean.R_142.mem_nilpotents_iff (x := y)

end DartLean
