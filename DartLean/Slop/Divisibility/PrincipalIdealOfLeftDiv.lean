module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

namespace DartLean

/-! # Principal ideal rings from a left division algorithm

A degree-style division algorithm on an arbitrary ring gives principality of every left ideal,
with no polynomial structure assumed.  Split out of `DartLean/Slop/OreExtension/SkewPolynomialPID.lean` so
that Ore extensions (`DartLean/Slop/OreExtension/OrePolyDivision.lean`) can use it without importing the
`Polynomial`-specific development.
-/

/-- A (possibly noncommutative) ring admitting *left* division with remainder for a
`ℕ`-valued "degree" is a left principal ideal ring: `Ideal A = Submodule A A` is the lattice of
left ideals, and an element of a nonzero ideal of minimal degree generates it. -/
theorem isPrincipalIdealRing_of_leftDiv {A : Type*} [Ring A] (deg : A → ℕ)
    (hdiv : ∀ g : A, g ≠ 0 → ∀ p : A, ∃ d r : A, p = d * g + r ∧ (r = 0 ∨ deg r < deg g)) :
    IsPrincipalIdealRing A := by
  classical
  constructor
  intro I
  by_cases hI : ∀ x ∈ I, x = 0
  · refine ⟨0, ?_⟩
    ext x
    simp only [Submodule.mem_span_singleton, smul_eq_mul, mul_zero, exists_const]
    exact ⟨fun h => (hI x h).symm, fun h => h ▸ I.zero_mem⟩
  · push Not at hI
    obtain ⟨x, hxI, hx0⟩ := hI
    have hex : ∃ n, ∃ y ∈ I, y ≠ 0 ∧ deg y = n := ⟨deg x, x, hxI, hx0, rfl⟩
    obtain ⟨g, hgI, hg0, hgd⟩ := Nat.find_spec hex
    refine ⟨g, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem g I).2 hgI)⟩
    intro p hp
    obtain ⟨d, r, hpr, hr⟩ := hdiv g hg0 p
    have hrI : r ∈ I := by
      have hre : r = p - d * g := by rw [hpr]; abel
      rw [hre]; exact I.sub_mem hp (I.mul_mem_left d hgI)
    by_cases hr0 : r = 0
    · exact Submodule.mem_span_singleton.2 ⟨d, by rw [hpr, hr0, add_zero]; rfl⟩
    · exfalso
      have h1 : Nat.find hex ≤ deg r := Nat.find_le ⟨r, hrI, hr0, rfl⟩
      have h2 : deg r < deg g := hr.resolve_left hr0
      omega

end DartLean
