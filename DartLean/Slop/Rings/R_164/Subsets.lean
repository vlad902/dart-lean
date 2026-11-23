module

public import DartLean.Slop.Rings.R_164.Def
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000008` for `RING_000164`**: the left socle of `ℤ[X]/(X², 4X, 8)` is
`(4, 2X)`, the four-element ideal `{a + bX : a ∈ {0,4}, b ∈ {0,2}}`. -/
@[dart_ring_fact]
theorem R_164_socle_eq : Ring.socle R_164 = Ideal.span {v_164, u_164} := by
  apply le_antisymm
  · intro s hs
    have hJ : ∀ j : R_164, ¬ IsUnit j → j * s = 0 := fun j hj =>
      jacobson_mul_socle_eq_zero (by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact hj) hs
    have h1 := hJ (show R_164 from TrivSqZeroExt.inl (2 : ZMod 8)) (by
      rw [R_164_isUnit_iff]; decide)
    have h2 := hJ (show R_164 from TrivSqZeroExt.inr (1 : ZMod 4)) (by
      rw [R_164_isUnit_iff]; decide)
    have key : ∀ t : R_164, (show R_164 from TrivSqZeroExt.inl (2 : ZMod 8)) * t = 0 →
        (show R_164 from TrivSqZeroExt.inr (1 : ZMod 4)) * t = 0 →
        t = 0 ∨ t = v_164 ∨ t = u_164 ∨ t = v_164 + u_164 := by
      decide
    have hv : v_164 ∈ Ideal.span {v_164, u_164} := Ideal.subset_span (by simp)
    have hu : u_164 ∈ Ideal.span {v_164, u_164} := Ideal.subset_span (by simp)
    rcases key s h1 h2 with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · exact hv
    · exact hu
    · exact add_mem hv hu
  · rw [Ideal.span_le]
    intro x hx
    rw [socle_eq_sSup_atoms]
    rcases hx with rfl | rfl
    · exact (le_sSup (show Ideal.span {v_164} ∈ {p : Ideal R_164 | IsAtom p} from isAtom_span_v_164)) (Ideal.mem_span_singleton_self _)
    · exact (le_sSup (show Ideal.span {u_164} ∈ {p : Ideal R_164 | IsAtom p} from isAtom_span_u_164)) (Ideal.mem_span_singleton_self _)

/-! ### Elementwise subsets of `ℤ[X]/(X², 4X, 8)`

An element is `a + bX` with `a, b ∈ ℤ/8`.  `R_164` is local with residue field `𝔽₂`, so
everything is governed by the parity of the constant term `a = TrivSqZeroExt.fst`. -/

/-- **Units** of `ℤ[X]/(X², 4X, 8)`: the elements with odd constant term. -/
@[dart_ring_fact]
theorem R_164_units_eq : units R_164 = {x | (TrivSqZeroExt.fst x).val % 2 = 1} := by
  ext x
  exact (R_164_isUnit_iff x).trans (DartLean.ZMod8_isUnit_iff _)

/-- **Jacobson radical** (`R_164` is local): the elements with even constant term. -/
@[dart_ring_fact]
theorem R_164_jacobson_eq :
    (Ring.jacobson R_164 : Set R_164) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  ext x
  rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  have := Set.ext_iff.mp R_164_units_eq x
  simp only [units, Set.mem_ofPred_eq] at this ⊢
  rw [this]
  omega

theorem R_164_mem_jacobson_iff (x : R_164) :
    x ∈ Ring.jacobson R_164 ↔ (TrivSqZeroExt.fst x).val % 2 = 0 := by
  simpa using Set.ext_iff.mp R_164_jacobson_eq x

/-- **The maximal ideal** (`SUBSET_000010`): the elements with even constant term. -/
@[dart_ring_fact]
theorem R_164_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_164 : Set R_164) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_164_jacobson_eq

/-- **The singular ideal** (`SUBSET_000006`): the elements with even constant term, i.e. `J`. -/
@[dart_ring_fact]
theorem R_164_singularIdeal_eq :
    (singularIdeal R_164 : Set R_164) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  ext x
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, Set.mem_ofPred_eq]
  revert x
  decide +kernel

end DartLean
