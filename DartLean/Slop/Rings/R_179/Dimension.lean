module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_179.Def
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

namespace DartLean

/-- **`#R_179 = 𝔠`** (DART `DIM_000003`): a countably infinite product of nontrivial finite
rings. -/
@[dart_ring_fact]
theorem R_179_card_eq : Cardinal.mk R_179 = Cardinal.continuum := by
  have hn : ∀ i : ℕ, NeZero (2 ^ (i + 1)) := fun i => ⟨by positivity⟩
  have hf : ∀ i : ℕ, Fact (1 < 2 ^ (i + 1)) := fun i =>
    ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
  exact mk_pi_eq_continuum (fun i : ℕ => ZMod (2 ^ (i + 1))) (fun i => by
    have := hn i
    exact (Cardinal.mk_le_aleph0).trans Cardinal.aleph0_le_continuum)

end DartLean
