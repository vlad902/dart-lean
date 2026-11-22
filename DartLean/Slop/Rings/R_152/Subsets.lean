module

public import DartLean.Slop.Rings.R_152.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_152.Properties

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000001` for `RING_000152`**: the Jacobson radical is `{0}` — `R_152` is
semisimple, hence semiprimitive. -/
@[dart_ring_fact]
theorem R_152_jacobson_eq : Ring.jacobson R_152 = ⊥ :=
  IsSemisimpleModule.jacobson_eq_bot R_152 R_152

/-- **DART's `SUBSET_000008` for `RING_000152`**: the left socle is all of `R`. -/
@[dart_ring_fact]
theorem R_152_socle_eq : Ring.socle R_152 = ⊤ :=
  (socle_eq_top_iff_isSemisimpleRing R_152).mpr inferInstance

/-- **DART's `SUBSET_000007` for `RING_000152`**: the right socle is all of `R`. -/
@[dart_ring_fact]
theorem R_152_socle_op_eq : Ring.socle R_152ᵐᵒᵖ = ⊤ :=
  (socle_eq_top_iff_isSemisimpleRing R_152ᵐᵒᵖ).mpr inferInstance

/-- **DART's `SUBSET_000006` for `RING_000152`**: the left singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_152_singularIdeal_eq : singularIdeal R_152 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_152_isLeftNonsingular

/-- **DART's `SUBSET_000005` for `RING_000152`**: the right singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_152_singularIdeal_op_eq : singularIdeal R_152ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_152_isLeftNonsingular_mop

/-- `R_152` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_152_zeroDivisors_eq : zeroDivisors R_152 = (units R_152)ᶜ := by
  have : IsArtinianRing R_152 := P_63_left_R_152
  exact zeroDivisors_eq_compl_units_of_artinian

/-- A unit of `Cℓ_{2,1}(ℝ) ≅ M₂(ℝ) × M₂(ℝ)` is a pair of invertible matrices. -/
theorem R_152_mem_units_iff (x : R_152) :
    x ∈ units R_152 ↔ x.1.det ≠ 0 ∧ x.2.det ≠ 0 := by
  change IsUnit (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ↔ _
  rw [Prod.isUnit_iff, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- `units R_152` as a set (`R_152_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_152_units_eq :
    (units R_152 : Set R_152) = {x : R_152 | x.1.det ≠ 0 ∧ x.2.det ≠ 0} :=
  Set.ext fun y => R_152_mem_units_iff (x := y)

/-- **Nilpotents** of `Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`: the pairs `(A, B)` with `A² = 0 = B²`. -/
theorem R_152_mem_nilpotents_iff (x : R_152) :
    x ∈ nilpotents R_152 ↔
      (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).1 ^ 2 = 0 ∧
        (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).2 ^ 2 = 0 := by
  obtain ⟨a, b⟩ := (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x)
  have ha := matrix_isNilpotent_iff_pow_card_eq_zero a
  have hb := matrix_isNilpotent_iff_pow_card_eq_zero b
  rw [Fintype.card_fin] at ha hb
  change IsNilpotent ((a, b) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    rw [Prod.pow_mk, Prod.mk_eq_zero] at hk
    exact ⟨ha.mp ⟨k, hk.1⟩, hb.mp ⟨k, hk.2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨2, by rw [Prod.pow_mk, h1, h2]; rfl⟩

/-- `nilpotents R_152` as a set (`R_152_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_152_nilpotents_eq :
    (nilpotents R_152 : Set R_152) =
      {x : R_152 | (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).1 ^ 2 = 0 ∧
        (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).2 ^ 2 = 0} :=
  Set.ext fun y => R_152_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_2(ℝ) × M_2(ℝ)`: pairs of projections of `ℝ²` onto a subspace along a
complement. -/
theorem R_152_mem_idempotents_iff (x : R_152) :
    x ∈ idempotents R_152 ↔
      (∃ (p q : Submodule ℝ (Fin 2 → ℝ)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).1 =
          p.projection q h) ∧
      ∃ (p q : Submodule ℝ (Fin 2 → ℝ)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).2 =
          p.projection q h := by
  obtain ⟨a, b⟩ := (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x)
  rw [← matrix_isIdempotentElem_iff_exists_projection,
    ← matrix_isIdempotentElem_iff_exists_projection]
  change (a, b) * (a, b) = (a, b) ↔ a * a = a ∧ b * b = b
  rw [Prod.mk_mul_mk, Prod.mk.injEq]

/-- `idempotents R_152` as a set (`R_152_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_152_idempotents_eq :
    (idempotents R_152 : Set R_152) =
      {x : R_152 |
        (∃ (p q : Submodule ℝ (Fin 2 → ℝ)) (h : IsCompl p q), Matrix.toLin'
        (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).1 = p.projection q h) ∧ ∃
        (p q : Submodule ℝ (Fin 2 → ℝ)) (h : IsCompl p q), Matrix.toLin'
        (show Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ from x).2 = p.projection q h} :=
  Set.ext fun y => R_152_mem_idempotents_iff (x := y)

end DartLean
