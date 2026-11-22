module

public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_15_jacobson_eq : Ring.jacobson R_15 = ⊥ := End_jacobson_eq

@[dart_ring_fact]
theorem R_15_units_eq : units R_15 = {f | Function.Bijective (show Module.End ℚ (ℕ →₀ ℚ) from f)} := by
  ext f
  exact Module.End.isUnit_iff (show Module.End ℚ (ℕ →₀ ℚ) from f)

/-- A non-zero-divisor of `End_ℚ(ℚ^(ℕ))` is bijective. -/
theorem R_15_bijective_of_mem_nonZeroDivisors {f : Module.End ℚ (ℕ →₀ ℚ)}
    (hreg : f ∈ nonZeroDivisors (Module.End ℚ (ℕ →₀ ℚ))) : Function.Bijective f := by
  have hreg' := mem_nonZeroDivisors_iff.mp hreg
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have h0 : f * (LinearMap.toSpanSingleton ℚ (ℕ →₀ ℚ) v ∘ₗ Finsupp.lapply 0) = 0 := by
      ext x
      simp [Module.End.mul_eq_comp, hv]
    have := hreg'.1 _ h0
    have h1 := LinearMap.congr_fun this (Finsupp.single 0 1)
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply, Finsupp.single_eq_same,
      LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply] at h1
    exact hv0 h1
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hle⟩ := (LinearMap.range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    have h0 : (LinearMap.toSpanSingleton ℚ (ℕ →₀ ℚ) (Finsupp.single 0 1) ∘ₗ φ) * f = 0 := by
      refine LinearMap.ext fun x => ?_
      have h1 : φ (f x) = 0 := hle (LinearMap.mem_range_self f x)
      simp [Module.End.mul_eq_comp, h1]
    have := hreg'.2 _ h0
    apply hφ0
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun this x
    simpa using h1
  exact ⟨hinj, hsurj⟩

@[dart_ring_fact]
theorem R_15_zeroDivisors_eq :
    zeroDivisors R_15 = {f | ¬ Function.Bijective (show Module.End ℚ (ℕ →₀ ℚ) from f)} := by
  ext f
  change f ∉ nonZeroDivisors (Module.End ℚ (ℕ →₀ ℚ)) ↔ _
  constructor
  · intro hf hbij
    exact hf ((Module.End.isUnit_iff _).mpr hbij).mem_nonZeroDivisors
  · intro hf hreg
    exact hf (R_15_bijective_of_mem_nonZeroDivisors hreg)

/-- **Idempotents** of `End_ℚ(ℚ^(ℕ))`: the projections onto a subspace along a complement. -/
theorem R_15_mem_idempotents_iff (x : R_15) :
    x ∈ idempotents R_15 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q),
        (show Module.End ℚ (ℕ →₀ ℚ) from x) = p.projection q h :=
  isIdempotentElem_iff_exists_projection (show Module.End ℚ (ℕ →₀ ℚ) from x)

/-- `idempotents R_15` as a set (`R_15_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_15_idempotents_eq :
    (idempotents R_15 : Set R_15) =
      {x : R_15 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q),
        (show Module.End ℚ (ℕ →₀ ℚ) from x) = p.projection q h} :=
  Set.ext fun y => R_15_mem_idempotents_iff (x := y)

/-- **`SUB_8`**: the left socle of `End_ℚ(ℚ^(ℕ))` is the ideal of finite-rank operators
(`EndFinsupp.End_mem_socle_iff`: a minimal left ideal consists of maps of rank `≤ 1`, and a
finite-rank map is a sum of rank-one maps, each generating a minimal left ideal). -/
theorem R_15_mem_socle_iff (x : R_15) :
    x ∈ Ring.socle R_15 ↔ (LinearMap.range (show Module.End ℚ (ℕ →₀ ℚ) from x)).FG :=
  EndFinsupp.End_mem_socle_iff (show Module.End ℚ (ℕ →₀ ℚ) from x)

/-- `Ring.socle R_15` as a set (`R_15_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_15_socle_eq :
    (Ring.socle R_15 : Set R_15) =
      {x : R_15 | (LinearMap.range (show Module.End ℚ (ℕ →₀ ℚ) from x)).FG} :=
  Set.ext fun y => R_15_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `End_ℚ(ℚ^(ℕ))` is also the ideal of finite-rank operators. -/
theorem R_15_mem_socle_op_iff (x : R_15ᵐᵒᵖ) :
    x ∈ Ring.socle R_15ᵐᵒᵖ ↔ (LinearMap.range (show Module.End ℚ (ℕ →₀ ℚ) from x.unop)).FG := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  exact EndFinsupp.End_op_mem_socle_iff (show Module.End ℚ (ℕ →₀ ℚ) from x)

/-- `Ring.socle R_15ᵐᵒᵖ` as a set (`R_15_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_15_socle_op_eq :
    (Ring.socle R_15ᵐᵒᵖ : Set R_15ᵐᵒᵖ) =
      {x : R_15ᵐᵒᵖ | (LinearMap.range (show Module.End ℚ (ℕ →₀ ℚ) from x.unop)).FG} :=
  Set.ext fun y => R_15_mem_socle_op_iff (x := y)

end DartLean
