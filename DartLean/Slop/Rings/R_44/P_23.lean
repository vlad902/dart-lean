module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_44.Def

@[expose] public section

namespace DartLean

/-- `1 ∉ S`: the identity matrix is not strictly upper triangular. -/
theorem R_44_one_notMem_J : (1 : R_44) ∉ R_44.J := by
  intro h
  have hone : ((1 : R_44) : Module.End ℚ V_44) = (1 : ℚ) • 1 + 0 := by simp
  exact one_ne_zero ((R_44.mem_J_iff_coeff_eq_zero (Submodule.zero_mem _) hone).mp h)

/-- `S` is closed under addition inside `R_44`. -/
theorem R_44_J_add_mem {x y : R_44} (hx : x ∈ R_44.J) (hy : y ∈ R_44.J) : x + y ∈ R_44.J := by
  rw [R_44.mem_J_iff]
  have h : ((x + y : R_44) : Module.End ℚ V_44)
      = (x : Module.End ℚ V_44) + (y : Module.End ℚ V_44) := rfl
  rw [h]
  exact Submodule.add_mem _ hx hy

/-- DART records `PROP_000023` (local) as **true** for `RING_000044`: `R = ℚ·1 + S` with `S` the
unique maximal ideal (Lam, *A First Course in Noncommutative Rings*, Example (23.22)). -/
@[dart_ring_property]
theorem P_23_R_44 : P_23 R_44 := by
  dsimp [P_23]
  refine ⟨fun {a b} hab => ?_⟩
  by_cases ha : a ∈ R_44.J
  · right
    refine R_44.isUnit_iff.mpr fun hb => ?_
    exact R_44_one_notMem_J (hab ▸ R_44_J_add_mem ha hb)
  · exact Or.inl (R_44.isUnit_iff.mpr ha)

end DartLean
