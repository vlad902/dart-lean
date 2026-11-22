module

public import DartLean.Slop.Rings.R_147.Def
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Rings.R_145.Subsets

@[expose] public section

namespace DartLean

variable {prm : R_147.Param}

/-- **`SUBSET_000004` for `RING_000147`**: the idempotents of `R_145 × R_145` are the four
elements `(e, f)` with `e, f ∈ {0, 1}`. -/
@[dart_ring_fact]
theorem R_147_idempotents_eq :
    idempotents (R_147 prm) = ({((0 : R_145 prm), (0 : R_145 prm)), (0, 1), (1, 0), (1, 1)} : Set
        (R_147 prm)) := by
  refine Set.Subset.antisymm R_147_idempotents_subset fun z hz => ?_
  change (z : R_145 prm × (R_145 prm)) * z = z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  have h : ∀ e f : R_145 prm, IsIdempotentElem e → IsIdempotentElem f →
      ((e, f) : R_145 prm × (R_145 prm)) * (e, f) = (e, f) := fun e f he hf => Prod.ext he hf
  rcases hz with rfl | rfl | rfl | rfl
  · exact h _ _ .zero .zero
  · exact h _ _ .zero .one
  · exact h _ _ .one .zero
  · exact h _ _ .one .one

/-- **`SUBSET_000001` for `RING_000147`**: `J(R_145 × R_145) = J(R_145) × J(R_145)`, i.e. both
coordinates lie in `J(R_145) = {x | x.fst ∈ M144₁ ∩ M144₂}`. -/
@[dart_ring_fact]
theorem R_147_jacobson_eq :
    Ring.jacobson (R_147 prm) =
      Ideal.comap (RingHom.fst (R_145 prm) (R_145 prm)) (Ring.jacobson (R_145 prm)) ⊓
        Ideal.comap (RingHom.snd (R_145 prm) (R_145 prm)) (Ring.jacobson (R_145 prm)) := by
  ext z
  exact mem_jacobson_prod_iff (A := R_145 prm) (B := R_145 prm) (p := z)

/-- **Nilpotents** of `R_145 × R_145`: pairs of nilpotents, i.e. both base coordinates vanish. -/
@[dart_ring_fact]
theorem R_147_nilpotents_eq :
    nilpotents (R_147 prm) =
      {x | TrivSqZeroExt.fst (x : R_145 prm × (R_145 prm)).1 = 0 ∧ TrivSqZeroExt.fst (x : R_145 prm
          × (R_145 prm)).2 = 0} := by
  ext x
  have h1 : IsNilpotent (x : R_145 prm × (R_145 prm)).1 ↔ TrivSqZeroExt.fst (x : R_145 prm ×
      (R_145 prm)).1 = 0 :=
    Set.ext_iff.mp R_145_nilpotents_eq (x : R_145 prm × (R_145 prm)).1
  have h2 : IsNilpotent (x : R_145 prm × (R_145 prm)).2 ↔ TrivSqZeroExt.fst (x : R_145 prm ×
      (R_145 prm)).2 = 0 :=
    Set.ext_iff.mp R_145_nilpotents_eq (x : R_145 prm × (R_145 prm)).2
  change IsNilpotent x ↔ TrivSqZeroExt.fst (x : R_145 prm × (R_145 prm)).1 = 0 ∧
    TrivSqZeroExt.fst (x : R_145 prm × (R_145 prm)).2 = 0
  rw [← h1, ← h2]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, congrArg Prod.fst hn⟩, ⟨n, congrArg Prod.snd hn⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨max n m, Prod.ext ?_ ?_⟩
    · exact pow_eq_zero_of_le (le_max_left n m) hn
    · exact pow_eq_zero_of_le (le_max_right n m) hm

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
@[dart_ring_fact]
theorem R_147_primeRadical_eq :
    (primeRadical (R_147 prm) : Set (R_147 prm)) =
      {x | TrivSqZeroExt.fst (x : R_145 prm × (R_145 prm)).1 = 0 ∧ TrivSqZeroExt.fst (x : R_145 prm
          × (R_145 prm)).2 = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_147_nilpotents_eq]

/-- A unit of `R_145 × R_145` is a pair of units of `R_145`. -/
theorem R_147_mem_units_iff (x : R_147 prm) :
    x ∈ units (R_147 prm) ↔ (TrivSqZeroExt.fst x.1 ∉ M144₁ prm ∧ TrivSqZeroExt.fst x.1 ∉ M144₂ prm)
        ∧
      (TrivSqZeroExt.fst x.2 ∉ M144₁ prm ∧ TrivSqZeroExt.fst x.2 ∉ M144₂ prm) := by
  refine (Prod.isUnit_iff (x := (x : R_145 prm × (R_145 prm)))).trans ?_
  rw [← R_145_mem_units_iff, ← R_145_mem_units_iff]
  rfl

/-- `units (R_147 prm)` as a set (`R_147_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_147_units_eq :
    (units (R_147 prm) : Set (R_147 prm)) =
      {x : R_147 prm | (TrivSqZeroExt.fst x.1 ∉ M144₁ prm ∧ TrivSqZeroExt.fst x.1 ∉ M144₂ prm) ∧
        (TrivSqZeroExt.fst x.2 ∉ M144₁ prm ∧ TrivSqZeroExt.fst x.2 ∉ M144₂ prm)} :=
  Set.ext fun y => R_147_mem_units_iff (x := y)

/-- **Zero divisors** of `R_145 × R_145`: some coordinate has its `S`-component in `ℳ`. -/
theorem R_147_mem_zeroDivisors_iff (x : R_147 prm) :
    x ∈ zeroDivisors (R_147 prm) ↔
      TrivSqZeroExt.fst (show (R_145 prm) × (R_145 prm) from x).1 ∈ M144 prm ∨
        TrivSqZeroExt.fst (show (R_145 prm) × (R_145 prm) from x).2 ∈ M144 prm := by
  change x ∈ zeroDivisors (R_145 prm × (R_145 prm)) ↔ _
  rw [mem_zeroDivisors_prod_iff, R_145_mem_zeroDivisors_iff, R_145_mem_zeroDivisors_iff]

/-- `zeroDivisors (R_147 prm)` as a set (`R_147_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_147_zeroDivisors_eq :
    (zeroDivisors (R_147 prm) : Set (R_147 prm)) =
      {x : R_147 prm | TrivSqZeroExt.fst (show (R_145 prm) × (R_145 prm) from x).1 ∈ M144 prm ∨
        TrivSqZeroExt.fst (show (R_145 prm) × (R_145 prm) from x).2 ∈ M144 prm} :=
  Set.ext fun y => R_147_mem_zeroDivisors_iff (x := y)

/-- **`SUB_6` (singular ideal) for `RING_000147 = R_145 × R_145`**: the pairs whose two
`R_144`-entries lie in `ℳ` (`mem_singularIdeal_prod`, `R_145_mem_singularIdeal_iff`). -/
theorem R_147_mem_singularIdeal_iff (x : R_147 prm) :
    x ∈ singularIdeal (R_147 prm) ↔
      TrivSqZeroExt.fst x.1 ∈ M144 prm ∧ TrivSqZeroExt.fst x.2 ∈ M144 prm := by
  rw [← R_145_mem_singularIdeal_iff, ← R_145_mem_singularIdeal_iff]
  exact mem_singularIdeal_prod (R := R_145 prm) (S := R_145 prm) x.1 x.2

/-- `singularIdeal (R_147 prm)` as a set (`R_147_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_147_singularIdeal_eq :
    (singularIdeal (R_147 prm) : Set (R_147 prm)) =
      {x : R_147 prm | TrivSqZeroExt.fst x.1 ∈ M144 prm ∧ TrivSqZeroExt.fst x.2 ∈ M144 prm} :=
  Set.ext fun y => R_147_mem_singularIdeal_iff (x := y)

/-- The right singular ideal of the commutative ring `R_147`, read off the left one. -/
@[dart_ring_fact]
theorem R_147_singularIdeal_op_eq :
    (singularIdeal (R_147 prm)ᵐᵒᵖ : Set (R_147 prm)ᵐᵒᵖ) =
      MulOpposite.op '' {x : R_147 prm | TrivSqZeroExt.fst x.1 ∈ M144 prm ∧
        TrivSqZeroExt.fst x.2 ∈ M144 prm} :=
  coe_singularIdeal_op_eq _ R_147_singularIdeal_eq

end DartLean
