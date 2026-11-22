module

public import DartLean.Slop.Rings.R_93.Properties
public import DartLean.Slop.Rings.R_93.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

/-- `SUBSET_000001`: the Jacobson radical of `R_93` is `{0}`.

`R_93` is left primitive — `V = ℕ →₀ ℚ` is a simple `R_93`-module (the socle already contains all
rank-one maps, so `R_93` moves any nonzero vector to any vector) and the action is faithful
(`R_93` *is* a ring of endomorphisms of `V`).  The radical annihilates every simple module, so it
is `0`. -/
@[dart_ring_fact]
theorem R_93_jacobson_eq : Ring.jacobson R_93 = ⊥ := by
  have hjac : Module.jacobson R_93 (ℕ →₀ ℚ) = ⊥ := IsSimpleModule.jacobson_eq_bot _ _
  refine eq_bot_iff.mpr fun x hx => ?_
  have hzero : ∀ m : ℕ →₀ ℚ, R_93.toEnd x m = 0 := by
    intro m
    have hmem : x • m ∈ Module.jacobson R_93 (ℕ →₀ ℚ) :=
      Ring.jacobson_smul_top_le _ _ (Submodule.smul_mem_smul hx Submodule.mem_top)
    rw [hjac] at hmem
    exact (Submodule.mem_bot _).mp hmem
  refine (Submodule.mem_bot _).mpr (R_93.toEnd_injective ?_)
  rw [map_zero]
  exact LinearMap.ext hzero

/-- `R_93` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_93_zeroDivisors_eq : zeroDivisors R_93 = (units R_93)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_93

/-- The units of `ℚ·1 + S ⊆ End(ℚ^(ℕ))` are exactly its bijective elements: the inverse of
`q + F` (`F` finite rank) is `q⁻¹ - q⁻¹ F x⁻¹`, again of this form (and `q ≠ 0`, as finite-rank
maps are not bijective). -/
theorem R_93_mem_units_iff (x : R_93) :
    x ∈ units R_93 ↔ Function.Bijective (R_93Sub.val x : Module.End ℚ (ℕ →₀ ℚ)) := by
  let x' : ↥R_93Sub := x
  change IsUnit x' ↔ _
  constructor
  · intro hx
    have hu : IsUnit (R_93Sub.val x' : Module.End ℚ (ℕ →₀ ℚ)) := hx.map R_93Sub.val
    exact (Module.End.isUnit_iff _).mp hu
  · intro hb
    set xe : Module.End ℚ (ℕ →₀ ℚ) := (x' : Module.End ℚ (ℕ →₀ ℚ)) with hxe
    obtain ⟨u, hu⟩ := (Module.End.isUnit_iff xe).mpr hb
    obtain ⟨q, hq⟩ := x'.property
    set Y : Module.End ℚ (ℕ →₀ ℚ) := ↑u⁻¹
    have hxY : xe * Y = 1 := by rw [← hu]; exact u.mul_inv
    have hYx : Y * xe = 1 := by rw [← hu]; exact u.inv_mul
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hq
      have h1 : (1 : R_15) ∈ R_58S := by
        have := TwoSidedIdeal.mul_mem_right R_58S xe Y hq
        rwa [hxY] at this
      exact R_58S_ne_top (eq_top_iff.mpr fun y _ => by
        simpa using TwoSidedIdeal.mul_mem_left R_58S y 1 h1)
    have hYmem : Y ∈ R_93Sub := by
      refine ⟨q⁻¹, ?_⟩
      have heq : Y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹ =
          Y * -((xe - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) *
            algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹) := by
        have hYxv : ∀ v, Y (xe v) = v := fun v => by simpa using LinearMap.congr_fun hYx v
        refine LinearMap.ext fun v => ?_
        simp [Module.algebraMap_end_apply, map_smul, hYxv, smul_smul, inv_mul_cancel₀ hq0,
          sub_eq_add_neg, add_comm]
      rw [heq]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.neg_mem _
        (TwoSidedIdeal.mul_mem_right _ _ _ hq))
    exact ⟨⟨x', ⟨Y, hYmem⟩, Subtype.ext hxY, Subtype.ext hYx⟩, rfl⟩

/-- `units R_93` as a set (`R_93_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_93_units_eq :
    (units R_93 : Set R_93) =
      {x : R_93 | Function.Bijective (R_93Sub.val x : Module.End ℚ (ℕ →₀ ℚ))} :=
  Set.ext fun y => R_93_mem_units_iff (x := y)

/-- **Idempotents**: the elements acting on `ℚ^(ℕ)` as the projection onto a subspace along a
complement. -/
theorem R_93_mem_idempotents_iff (x : R_93) :
    x ∈ idempotents R_93 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_93.toEnd x = p.projection q h :=
  isIdempotentElem_iff_exists_projection_of_injective R_93.toEnd_injective x

/-- `idempotents R_93` as a set (`R_93_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_93_idempotents_eq :
    (idempotents R_93 : Set R_93) =
      {x : R_93 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_93.toEnd x = p.projection q h}
        :=
  Set.ext fun y => R_93_mem_idempotents_iff (x := y)

/-- **Nilpotents** of `ℚ + (finite rank)`: the finite-rank operators `F` (scalar part `0`) with
`F ^ (rank F + 1) = 0`. -/
theorem R_93_mem_nilpotents_iff (x : R_93) :
    x ∈ nilpotents R_93 ↔ R_93.toQ x = 0 ∧
      R_93.toEnd x ^ (Module.finrank ℚ (LinearMap.range (R_93.toEnd x)) + 1) = 0 := by
  constructor
  · intro hx
    have hq : R_93.toQ x = 0 := (IsNilpotent.map hx R_93.toQ).eq_zero
    have hS : R_93.toEnd x ∈ R_58S := by
      have h := R_93.sub_scalarPart_mem x
      have h0 : R_93.scalarPart x = 0 := hq
      rwa [h0, map_zero, sub_zero] at h
    refine ⟨hq, (isNilpotent_iff_pow_finrank_range_succ _ (mem_R_58S.mp hS)).mp ?_⟩
    exact IsNilpotent.map hx R_93.toEnd
  · rintro ⟨-, h⟩
    exact ⟨_, R_93.toEnd_injective (by rw [map_pow, h, map_zero])⟩

/-- `nilpotents R_93` as a set (`R_93_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_93_nilpotents_eq :
    (nilpotents R_93 : Set R_93) =
      {x : R_93 | R_93.toQ x = 0 ∧ R_93.toEnd x ^
        (Module.finrank ℚ (LinearMap.range (R_93.toEnd x)) + 1) = 0} :=
  Set.ext fun y => R_93_mem_nilpotents_iff (x := y)

theorem R_93_not_isSemisimpleRing : ¬ IsSemisimpleRing R_93 :=
  fun h => not_P_39_R_93 (T_593 (T_189.mp h).1)

/-- `x` is invertible modulo the finite-rank operators on both sides as soon as `toQ x ≠ 0`. -/
theorem R_93.toQ_algebraMap_inv_mul_sub_one (x : R_93) :
    R_93.toQ (algebraMap ℚ R_93 (R_93.toQ x)⁻¹ * x - 1) = 0 ∨ R_93.toQ x = 0 := by
  by_cases hx : R_93.toQ x = 0
  · exact Or.inr hx
  left
  rw [map_sub, map_mul, AlgHom.commutes, map_one]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hx)

/-- **`SUB_8`**: the left socle of `R_93 = ℚ·1 + S` is `S`, the finite-rank operators, i.e. the
kernel of `R_93 ↠ ℚ`.  `S` lies in the socle (a finite-rank operator is a sum of rank-one maps,
each generating a minimal left ideal), and anything outside `S` is invertible modulo `S`, so a
larger socle would contain `1` and make `R_93` semisimple. -/
theorem R_93_mem_socle_iff (x : R_93) : x ∈ Ring.socle R_93 ↔ R_93.toQ x = 0 :=
  mem_socle_iff_of_exists_mul_sub_one
    (fun _ hy => EndFinsupp.mem_socle_of_fg_range R_93.toEnd R_93.toEnd_injective
      R_93.smulRight_mem_range (mem_R_58S.mp (R_93.toQ_eq_zero_iff.mp hy)))
    (fun y hy => ⟨_, (R_93.toQ_algebraMap_inv_mul_sub_one y).resolve_right hy⟩)
    R_93_not_isSemisimpleRing x

/-- `Ring.socle R_93` as a set (`R_93_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_93_socle_eq :
    (Ring.socle R_93 : Set R_93) = {x : R_93 | R_93.toQ x = 0} :=
  Set.ext fun y => R_93_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `R_93` is also `S = ker (R_93 ↠ ℚ)`. -/
theorem R_93_mem_socle_op_iff (x : R_93ᵐᵒᵖ) : x ∈ Ring.socle R_93ᵐᵒᵖ ↔ R_93.toQ x.unop = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine op_mem_socle_iff_of_exists_mul_sub_one (P := fun y => R_93.toQ y = 0)
    (fun y hy => EndFinsupp.op_mem_socle_of_fg_range R_93.toEnd R_93.toEnd_injective
      R_93.smulRight_mem_range (mem_R_58S.mp (R_93.toQ_eq_zero_iff.mp hy)))
    (fun y hy => ⟨algebraMap ℚ R_93 (R_93.toQ y)⁻¹, ?_⟩) R_93_not_isSemisimpleRing _
  rw [map_sub, map_mul, AlgHom.commutes, map_one]
  exact sub_eq_zero.mpr (mul_inv_cancel₀ hy)

/-- `Ring.socle R_93ᵐᵒᵖ` as a set (`R_93_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_93_socle_op_eq :
    (Ring.socle R_93ᵐᵒᵖ : Set R_93ᵐᵒᵖ) = {x : R_93ᵐᵒᵖ | R_93.toQ x.unop = 0} :=
  Set.ext fun y => R_93_mem_socle_op_iff (x := y)

end DartLean
