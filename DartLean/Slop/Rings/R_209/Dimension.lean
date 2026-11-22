module

public import DartLean.Slop.Rings.R_209.Def
public import DartLean.Slop.Rings.R_209.Properties
public import DartLean.Slop.Rings.R_209.Subsets
public import DartLean.Slop.RingTheorems.T_479
public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.Slop.Socle.LoewyEvConst
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_209_krullDim_eq : ringClassicalKrullDim R_209 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp R_209_krullDimLE_zero)

instance R_209_countable : Countable R_209 := P_149_R_209

/-- The constant sequences embed `ℚ` in `R_209`. -/
instance R_209_infinite : Infinite R_209 :=
  Infinite.of_injective (fun q : ℚ => (⟨fun _ => q, EvConstQ.const q⟩ : R_209)) fun _ _ h =>
    congrFun (congrArg Subtype.val h) 0

/-- DART's `DIM_000003` (cardinality) for `RING_000209`: `ℵ₀`. -/
@[dart_ring_fact]
theorem R_209_card_eq : Cardinal.mk R_209 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_209

/-- `R_209` is not semisimple: its socle `⊕ ℚ` does not contain `1`. -/
theorem R_209_not_isSemisimpleRing : ¬ IsSemisimpleRing R_209 := by
  intro h
  have h1 : (1 : R_209) ∈ Ring.socle R_209 := by
    rw [(socle_eq_top_iff_isSemisimpleRing R_209).mpr h]
    exact Submodule.mem_top
  rw [R_209_socle_eq, SubringPiSocle.mem_finsupp] at h1
  exact Set.infinite_univ (α := ℕ) (h1.subset fun j _ => by simp)

/-- DART's `DIM_000004` (global dimension) for `RING_000209`, **left**: `1`.  A countable von
Neumann regular ring is hereditary (`LOG_000574`), and `R_209` is not semisimple, so
`LOG_000479` gives global dimension `1`. -/
@[dart_ring_fact]
theorem R_209_globalDimension_eq : globalDimension.{0} R_209 = 1 :=
  T_479.mp ⟨fun I => projective_of_countable_of_vonNeumannRegular R_209_isVonNeumannRegular I,
    R_209_not_isSemisimpleRing⟩

/-- DART's `DIM_000004` (global dimension) for `RING_000209`, **right**: `1`.  `R_209ᵐᵒᵖ` is again
countable, von Neumann regular and not semisimple. -/
@[dart_ring_fact]
theorem R_209_globalDimension_op_eq : globalDimension.{0} R_209ᵐᵒᵖ = 1 := by
  have : Countable R_209ᵐᵒᵖ := Countable.of_equiv _ MulOpposite.opEquiv
  refine T_479.mp ⟨fun I => projective_of_countable_of_vonNeumannRegular
    (isVonNeumannRegular_op R_209_isVonNeumannRegular) I, fun h => ?_⟩
  have : IsSemisimpleRing R_209ᵐᵒᵖ := h
  exact R_209_not_isSemisimpleRing
    (RingEquiv.isSemisimpleRing (RingEquiv.toOpposite R_209).symm)

/-- **DART's `DIM_000007` for `RING_000209`**, left: Loewy length `2`.  The socle `⊕ ℚ` is a maximal
ideal (`R_209 / ⊕ ℚ ≅ ℚ`) and `R_209` is not semisimple.  The ring is commutative, so this is also
the right cell. -/
@[dart_ring_fact]
theorem R_209_loewyLength_eq : loewyLengthLeft R_209 = 2 :=
  loewyLengthLeft_eq_two_of_evConst (K := ℚ) evConstSubring
    (fun i c => ⟨0, i + 1, fun j (hj : i + 1 ≤ j) => by simp [show j ≠ i by omega]⟩)
    (fun x hx => hx)
    (fun x hx => ⟨fun n => (x n)⁻¹, hx.inv, fun n _ => rfl⟩)

end DartLean
