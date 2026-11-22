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

instance R_209_countable : Countable R_209 := P_149_R_209

/-- The constant sequences embed `ℚ` in `R_209`. -/
instance R_209_infinite : Infinite R_209 :=
  Infinite.of_injective (fun q : ℚ => (⟨fun _ => q, EvConstQ.const q⟩ : R_209)) fun _ _ h =>
    congrFun (congrArg Subtype.val h) 0

/-- `R_209` is not semisimple: its socle `⊕ ℚ` does not contain `1`. -/
theorem R_209_not_isSemisimpleRing : ¬ IsSemisimpleRing R_209 := by
  intro h
  have h1 : (1 : R_209) ∈ Ring.socle R_209 := by
    rw [(socle_eq_top_iff_isSemisimpleRing R_209).mpr h]
    exact Submodule.mem_top
  rw [R_209_socle_eq, SubringPiSocle.mem_finsupp] at h1
  exact Set.infinite_univ (α := ℕ) (h1.subset fun j _ => by simp)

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
