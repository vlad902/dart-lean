module

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import DartLean.Attributes

@[expose] public section

namespace DartLean

-- `RING_000015` is the full linear ring (endomorphism ring of the countable-dimensional free
-- `ℚ`-module, "column-finite matrices"): `R_15 := Module.End ℚ (ℕ →₀ ℚ)` — exact type, no
-- representative choice.
@[implicit_reducible]
def R_15 := Module.End ℚ (ℕ →₀ ℚ)

noncomputable instance : Ring R_15 := by unfold R_15; exact Module.End.instRing

instance : Nontrivial R_15 := inferInstanceAs (Nontrivial (Module.End ℚ (ℕ →₀ ℚ)))

/-- The endomorphism ring of a vector space is (left) primitive: `ℕ →₀ ℚ` is a faithful simple
module over it (Mathlib knows `IsSimpleModule (Module.End ℚ V) V`), so its Jacobson radical
vanishes — the radical annihilates every simple module, and only the zero endomorphism annihilates
all of `ℕ →₀ ℚ`. -/
theorem End_jacobson_eq : Ring.jacobson (Module.End ℚ (ℕ →₀ ℚ)) = ⊥ := by
  have hjac : Module.jacobson (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) = ⊥ :=
    IsSimpleModule.jacobson_eq_bot _ _
  refine eq_bot_iff.mpr fun x hx => ?_
  have hzero (m : ℕ →₀ ℚ) : x m = 0 := by
    have hmem : x • m ∈ Module.jacobson (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) :=
      Ring.jacobson_smul_top_le _ _ (Submodule.smul_mem_smul hx Submodule.mem_top)
    rw [hjac] at hmem
    exact (Submodule.mem_bot _).mp hmem
  exact (Submodule.mem_bot _).mpr (LinearMap.ext hzero)

attribute [dart_ring] R_15

end DartLean
