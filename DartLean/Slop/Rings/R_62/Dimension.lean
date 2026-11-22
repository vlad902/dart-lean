module

public import DartLean.Slop.Rings.R_62.Def
public import DartLean.Slop.Rings.R_62.Subsets
public import DartLean.Slop.Rings.R_62.Properties
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

namespace DartLean

universe u

/-- **`#R_62 = ℵ₀`** (DART `DIM_000003`).  `R_62 = T(ℚ, V)` is `ℚ × V` as a set, and `V` is
countable (`dim V = ℵ₀` over the countable field `ℚ`) and infinite (it is not finite
dimensional). -/
@[dart_ring_fact]
theorem R_62_card_eq (prm : R_62.Param.{u}) : Cardinal.mk (R_62 prm) = Cardinal.aleph0 := by
  have hinf : Infinite prm.V := not_finite_iff_infinite.mp fun hf =>
    prm.not_finiteDimensional (Module.Finite.of_finite)
  have : Infinite (R_62 prm) := inferInstanceAs (Infinite (ℚ × prm.V))
  have : Countable (R_62 prm) := inferInstanceAs (Countable (ℚ × prm.V))
  exact Cardinal.mk_eq_aleph0 _

/-- **`RING_000062` has Loewy length `2`** (`DIM_000007`, left; the ring is commutative so this is
also the right cell): it is local with `J = {x | x.fst = 0}`, `J² = 0` and `J ≠ 0`. -/
@[dart_ring_fact]
theorem R_62_loewyLength_eq (prm : R_62.Param.{u}) : loewyLengthLeft (R_62 prm) = 2 := by
  have : IsLocalRing (R_62 prm) := P_23_R_62 prm
  have hJ : ∀ x : R_62 prm, x ∈ Ring.jacobson (R_62 prm) ↔ TrivSqZeroExt.fst x = 0 := fun x =>
    Set.ext_iff.mp (R_62_jacobson_eq prm) x
  refine loewyLengthLeft_eq_two_of_isLocalRing ?_ ?_
  · rw [jacobson_sq_eq_mul, eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    exact R_62_mul_eq_zero_of_fst prm ((hJ a).mp ha) ((hJ b).mp hb)
  · intro h
    obtain ⟨w, hw⟩ := R_62_exists_ne_zero prm
    have hmem : (TrivSqZeroExt.inr w : R_62 prm) ∈ Ring.jacobson (R_62 prm) := by
      rw [hJ]; simp
    rw [h, Ideal.mem_bot] at hmem
    exact hw (by simpa using congrArg TrivSqZeroExt.snd hmem)

/-- **`DIM_000005` for `RING_000062`: weak global dimension `∞`.**  `ℚ` is a direct summand of the
`ℚ`-space `V`, so `(0, m)` is a loop at the square-zero ideal `0 ⊕ V`
(`GlobalDimNonReduced.weakGlobalDim_tsze_eq_top`). -/
@[dart_ring_fact]
theorem R_62_weakGlobalDim_eq (prm : R_62.Param.{u}) : weakGlobalDim (R_62 prm) = ⊤ := by
  have : Nontrivial prm.V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact prm.not_finiteDimensional inferInstance
  obtain ⟨f, m, hm⟩ := GlobalDimNonReduced.exists_linearMap_eq_one ℚ (V := prm.V)
  exact GlobalDimNonReduced.weakGlobalDim_tsze_eq_top f hm

/-- **`DIM_000004` for `RING_000062`: global dimension `∞`** (`R_62` is commutative, so this is
both sides). -/
@[dart_ring_fact]
theorem R_62_globalDimension_eq (prm : R_62.Param.{u}) : globalDimension.{u} (R_62 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_62_weakGlobalDim_eq prm)

end DartLean
