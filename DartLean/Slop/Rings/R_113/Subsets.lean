module

public import DartLean.Slop.Rings.R_113.Properties
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Endomorphism.OperatorRingSubsets

@[expose] public section

namespace DartLean

open R_113 R_113.Coord

/-- In coordinates, `x ∈ R_113` is a unit iff `Q(x) = f₀ + x(f₁ + f₂) = 1`. -/
theorem R_113_mem_units_iff (x : R_113) : x ∈ units R_113 ↔ qq (coordEquiv x) = 1 := by
  change IsUnit x ↔ _
  rw [← MulEquiv.isUnit_map coordEquiv.toMulEquiv]
  change IsUnit (coordEquiv x) ↔ _
  constructor
  · intro h
    have h0 : (coordEquiv x).f0 = 1 := by
      have hu : IsUnit (f0Hom (coordEquiv x)) := h.map f0Hom
      have key : ∀ a : ZMod 2, IsUnit a → a = 1 := by decide
      exact key _ hu
    exact qq_eq_one_of_isUnit (h.map qqHom) h0
  · exact isUnit_of_qq_eq_one

/-- `units R_113` as a set (`R_113_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_113_units_eq :
    (units R_113 : Set R_113) = {x : R_113 | qq (coordEquiv x) = 1} :=
  Set.ext fun y => R_113_mem_units_iff (x := y)

namespace R_113

open Polynomial Coord MulOpposite

/-- The right socle of `Coord` is exactly `W'`. -/
theorem op_mem_socle_op_iff_isW (w : Coord) : op w ∈ Ring.socle Coordᵐᵒᵖ ↔ IsW w := by
  refine ⟨fun h => socle_op_le_WIdeal h, fun hw => ?_⟩
  by_cases h0 : w = 0
  · rw [h0, op_zero]; exact zero_mem _
  · exact mem_socle_op hw h0

/-- `x` kills `W'` from the left iff `x ∈ W'`. -/
theorem forall_isW_mul_eq_zero_iff (x : Coord) : (∀ w, IsW w → x * w = 0) ↔ IsW x := by
  refine ⟨fun h => ?_, fun hx w hw => by rw [hx.mul, hw.1, zero_smul]⟩
  have h1 := h ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 := h ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h3 := h ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hq : qq x = 0 := by simpa [r0] using congrArg Coord.n1 h1
  have hf0 : x.f0 = 0 := f0_eq_zero_of_qq hq
  have hg : x.g = 0 := by simpa [r0] using congrArg Coord.n1 h2
  have hf2 : x.f2 = 0 := by simpa [r0] using congrArg Coord.n3 h2
  have hf1 : x.f1 = 0 := by simpa [hq, tau, r0] using congrArg Coord.n0 h3
  have hh : x.h = 0 := by simpa [r0] using congrArg Coord.n3 h3
  exact ⟨hf0, hg, hf1, hf2, hh⟩

/-- The right singular ideal of `Coord` is `W'` (it is the right annihilator of the essential
right socle `W'`). -/
theorem op_mem_singularIdeal_op_iff_isW (x : Coord) :
    op x ∈ singularIdeal Coordᵐᵒᵖ ↔ IsW x := by
  rw [mem_singularIdeal_iff_of_isEssential_socle coord_op_essential_socle,
    ← forall_isW_mul_eq_zero_iff]
  constructor
  · intro h w hw
    have := h (op w) ((op_mem_socle_op_iff_isW w).mpr hw)
    simpa using congrArg unop this
  · intro h s hs
    have hw := (op_mem_socle_op_iff_isW (unop s)).mp (by simpa using hs)
    have := h _ hw
    apply unop_injective
    simpa using this

/-- An element `a` with `a (s a) (t a) = 0` for all `s, t` (e.g. one generating a cube-zero
ideal) lies in every prime two-sided ideal. -/
theorem mem_of_isPrimeIdeal_of_cube {R : Type*} [Ring R] {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) {a : R} (hzero : ∀ s t : R, a * (s * a) * (t * a) = 0) : a ∈ P := by
  have key : ∀ r, a ∈ P ∨ a * r * a ∈ P := fun r =>
    hP.2 a (a * r * a) fun s => by
      have : a * s * (a * r * a) = a * (s * a) * (r * a) := by noncomm_ring
      rw [this, hzero]; exact zero_mem _
  refine (hP.2 a a fun r => ?_).elim id id
  rcases key r with h | h
  · simpa using P.mul_mem_right _ _ (P.mul_mem_right _ _ h)
  · exact h

end R_113

/-- **`SUB_1` for `RING_000113`**: `J(R_113) = ker Q`, `Q = f₀ + x(f₁ + f₂) : R_113 ↠ F₂[x]`. -/
theorem R_113_mem_jacobson_iff (x : R_113) :
    x ∈ Ring.jacobson R_113 ↔ qq (coordEquiv x) = 0 := by
  rw [← coord_mem_jacobson_iff, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have := (h (coordEquiv.symm y)).map coordEquiv.toRingEquiv.toRingHom
    simpa using this
  · intro h y
    have := (h (coordEquiv y)).map coordEquiv.symm.toRingEquiv.toRingHom
    simpa using this

/-- `Ring.jacobson R_113` as a set (`R_113_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_113_jacobson_eq :
    (Ring.jacobson R_113 : Set R_113) = {x : R_113 | qq (coordEquiv x) = 0} :=
  Set.ext fun y => R_113_mem_jacobson_iff (x := y)

/-- **`SUB_3` for `RING_000113`**: the nilpotents are `ker Q` (each cubes to `0`). -/
theorem R_113_mem_nilpotents_iff (x : R_113) :
    x ∈ nilpotents R_113 ↔ qq (coordEquiv x) = 0 := by
  rw [mem_nilpotents_iff_of_ringEquiv coordEquiv.toRingEquiv]
  change IsNilpotent (coordEquiv x) ↔ _
  constructor
  · intro h
    have := h.map qqHom
    exact this.eq_zero
  · intro h
    have h0 := f0_eq_zero_of_qq h
    exact ⟨3, by rw [pow_succ, pow_two]; exact mul_mul_eq_zero h h0 h0⟩

/-- `nilpotents R_113` as a set (`R_113_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_113_nilpotents_eq :
    (nilpotents R_113 : Set R_113) = {x : R_113 | qq (coordEquiv x) = 0} :=
  Set.ext fun y => R_113_mem_nilpotents_iff (x := y)

/-- **`SUB_11` for `RING_000113`**: the prime radical is `ker Q`, a nilpotent ideal whose quotient
`F₂[x]` is a domain. -/
theorem R_113_mem_primeRadical_iff (x : R_113) :
    x ∈ primeRadical R_113 ↔ qq (coordEquiv x) = 0 := by
  constructor
  · intro h
    have := primeRadical_le (isPrimeIdeal_ker (qqHom.comp coordEquiv.toRingEquiv.toRingHom)) h
    simpa [TwoSidedIdeal.mem_ker] using this
  · intro h
    have h0 := f0_eq_zero_of_qq h
    refine mem_primeRadical.mpr fun P hP => mem_of_isPrimeIdeal_of_cube hP fun s t => ?_
    apply coordEquiv.injective
    simp only [map_mul, map_zero]
    exact mul_mul_eq_zero h (by simp [h0]) (by simp [h0])

/-- `primeRadical R_113` as a set (`R_113_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_113_primeRadical_eq :
    (primeRadical R_113 : Set R_113) = {x : R_113 | qq (coordEquiv x) = 0} :=
  Set.ext fun y => R_113_mem_primeRadical_iff (x := y)

/-- **`SUB_9` for `RING_000113`**: the zero divisors are the elements with `f₀ = 0`. -/
theorem R_113_mem_zeroDivisors_iff (x : R_113) :
    x ∈ zeroDivisors R_113 ↔ (coordEquiv x).f0 = 0 := by
  rw [mem_zeroDivisors_iff_of_ringEquiv coordEquiv.toRingEquiv]
  change coordEquiv x ∉ nonZeroDivisors Coord ↔ _
  rw [coord_mem_nonZeroDivisors_iff]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (coordEquiv x).f0 with h | h <;> simp [h]

/-- `zeroDivisors R_113` as a set (`R_113_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_113_zeroDivisors_eq :
    (zeroDivisors R_113 : Set R_113) = {x : R_113 | (coordEquiv x).f0 = 0} :=
  Set.ext fun y => R_113_mem_zeroDivisors_iff (x := y)

/-- **`SUB_7` for `RING_000113`**: the right socle is
`W' = span{b₁, a₂ᵏb₀, a₂ᵏa₁b₀, a₂ᵏa₃b₀}`. -/
theorem R_113_mem_socle_op_iff (x : R_113ᵐᵒᵖ) :
    x ∈ Ring.socle R_113ᵐᵒᵖ ↔ IsW (coordEquiv x.unop) := by
  rw [mem_socle_congr (RingEquiv.op coordEquiv.toRingEquiv).symm, RingEquiv.symm_symm,
    ← op_mem_socle_op_iff_isW]
  rfl

/-- `Ring.socle R_113ᵐᵒᵖ` as a set (`R_113_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_113_socle_op_eq :
    (Ring.socle R_113ᵐᵒᵖ : Set R_113ᵐᵒᵖ) = {x : R_113ᵐᵒᵖ | IsW (coordEquiv x.unop)} :=
  Set.ext fun y => R_113_mem_socle_op_iff (x := y)

/-- **`SUB_5` for `RING_000113`**: the right singular ideal is also `W'`. -/
theorem R_113_mem_singularIdeal_op_iff (x : R_113ᵐᵒᵖ) :
    x ∈ singularIdeal R_113ᵐᵒᵖ ↔ IsW (coordEquiv x.unop) := by
  rw [mem_singularIdeal_congr (RingEquiv.op coordEquiv.toRingEquiv).symm, RingEquiv.symm_symm,
    ← op_mem_singularIdeal_op_iff_isW]
  rfl

/-- `singularIdeal R_113ᵐᵒᵖ` as a set (`R_113_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_113_singularIdeal_op_eq :
    (singularIdeal R_113ᵐᵒᵖ : Set R_113ᵐᵒᵖ) = {x : R_113ᵐᵒᵖ | IsW (coordEquiv x.unop)} :=
  Set.ext fun y => R_113_mem_singularIdeal_op_iff (x := y)

end DartLean
