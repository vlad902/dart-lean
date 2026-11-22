module

public import DartLean.Slop.Rings.R_130.Def
public import DartLean.Slop.Socle.SocleReduced
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

namespace DartLean

-- `Ring.jacobson` is `⊥`: for `f ≠ 0` there is `x` with `f x ≠ 0`, and evaluation at `x` is a
-- surjective ring hom onto the field `ℝ`, so its kernel is a maximal ideal `m` not containing
-- `f`; `Ring.jacobson ≤ m` forces `f ∉ Ring.jacobson`.
@[dart_ring_fact]
theorem R_130_jacobson_eq : Ring.jacobson R_130 = ⊥ := by
  dsimp [R_130]
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  obtain ⟨x, hx⟩ := not_forall.mp (fun h => hf0 (by ext y; simpa using h y))
  have hsurj : Function.Surjective (ContinuousMap.evalAlgHom ℝ ℝ x) :=
    fun r => ⟨ContinuousMap.const _ r, rfl⟩
  have hmax : (RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have hle := Ring.jacobson_le_of_isMaximal
    (RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom) hf
  rw [RingHom.mem_ker] at hle
  exact hx hle

-- Idempotents are pointwise idempotent in `ℝ`, i.e. `{0,1}`-valued; since `unitInterval` is
-- (pre)connected and `{0,1} ⊆ ℝ` is discrete (finite in a `T1Space`), such a function is
-- constant, hence `0` or `1`.
@[dart_ring_fact]
theorem R_130_idempotents_eq : idempotents R_130 = {0, 1} := by
  dsimp [R_130, idempotents]
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hf
    have hpt : ∀ x, f x = 0 ∨ f x = 1 := fun x => by
      have hx : IsIdempotentElem (f x) := congrFun (congrArg (DFunLike.coe) hf) x
      exact IsIdempotentElem.iff_eq_zero_or_one.mp hx
    have hmaps : Set.MapsTo f Set.univ ({0, 1} : Set ℝ) := fun x _ => hpt x
    have hdisc : IsDiscrete ({0, 1} : Set ℝ) := ((Set.finite_singleton 1).insert 0).isDiscrete
    have hconn : IsPreconnected (Set.univ : Set unitInterval) := isPreconnected_univ
    rcases hpt ⟨0, unitInterval.zero_mem⟩ with h0 | h1
    · left
      ext y
      have hy := hconn.constant_of_mapsTo hdisc f.continuous.continuousOn hmaps
        (Set.mem_univ y) (Set.mem_univ ⟨0, unitInterval.zero_mem⟩)
      rw [ContinuousMap.zero_apply, hy, h0]
    · right
      ext y
      have hy := hconn.constant_of_mapsTo hdisc f.continuous.continuousOn hmaps
        (Set.mem_univ y) (Set.mem_univ ⟨0, unitInterval.zero_mem⟩)
      rw [ContinuousMap.one_apply, hy, h1]
  · rintro (rfl | rfl) <;> [exact IsIdempotentElem.zero; exact IsIdempotentElem.one]

@[dart_ring_fact]
theorem R_130_nilpotents_eq : nilpotents R_130 = {0} := by
  dsimp [R_130, nilpotents]
  ext f
  constructor
  · intro hf
    rw [Set.mem_singleton_iff]
    ext x
    have hx : IsNilpotent (f x) := by
      obtain ⟨n, hn⟩ := hf
      exact ⟨n, by have := congrFun (congrArg (DFunLike.coe) hn) x; simpa using this⟩
    simpa using isNilpotent_iff_eq_zero.mp hx
  · rintro rfl; exact IsNilpotent.zero

/-! # The socle of `RING_000130`, `C([0,1], ℝ)`

DART: *"you can show `(x)² ⊊ (x)`, so there are no minimal ideals"*.  The mechanism is exactly
`socle_eq_bot_of_isReduced` (`DartLean/Slop/Socle/SocleReduced.lean`): `C([0,1], ℝ)` is a **reduced**
commutative ring (a continuous function with `fⁿ = 0` is pointwise nilpotent in `ℝ`, hence `0` —
`R_130_nilpotents_eq`), it is **connected** (`R_130_idempotents_eq : idempotents = {0, 1}`, because
`[0,1]` is connected), and it is **not a field** (the coordinate function vanishes at `0`).  Under
those three hypotheses the ideal lattice has no atoms at all. -/

instance : IsReduced R_130 := by
  refine ⟨fun x hx => ?_⟩
  have hmem : x ∈ nilpotents R_130 := hx
  rw [R_130_nilpotents_eq] at hmem
  simpa using hmem

/-- The coordinate function `t ↦ t` on `[0,1]`, a nonzero non-unit of `C([0,1], ℝ)`. -/
def R_130_coord : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

theorem R_130_not_isField : ¬ IsField R_130 := by
  intro hf
  have hne : (R_130_coord : R_130) ≠ 0 := by
    intro h
    have h1 : R_130_coord = (0 : C(unitInterval, ℝ)) := h
    have := congrArg (fun g : C(unitInterval, ℝ) => g ⟨1, unitInterval.one_mem⟩) h1
    simp [R_130_coord] at this
  obtain ⟨g, hg⟩ := hf.mul_inv_cancel hne
  have hg' : R_130_coord * (show C(unitInterval, ℝ) from g) = 1 := hg
  have := congrArg (fun f : C(unitInterval, ℝ) => f ⟨0, unitInterval.zero_mem⟩) hg'
  simp [R_130_coord] at this

/-- **`soc(C([0,1], ℝ)) = 0`.** -/
@[dart_ring_fact]
theorem R_130_socle_eq : Ring.socle R_130 = ⊥ := by
  refine socle_eq_bot_of_isReduced (R := R_130) (fun e he => ?_) R_130_not_isField
  have hmem : e ∈ idempotents R_130 := he
  rw [R_130_idempotents_eq] at hmem
  simpa using hmem

@[dart_ring_fact]
theorem R_130_units_eq : units R_130 = {f : R_130 | ∀ x, (show C(unitInterval, ℝ) from f) x ≠ 0} := by
  ext f
  exact ContinuousMap.isUnit_iff_forall_ne_zero (show C(unitInterval, ℝ) from f)

theorem R_130_mem_zeroDivisors_aux (f : C(unitInterval, ℝ)) :
    f ∈ zeroDivisors C(unitInterval, ℝ) ↔ (interior ((f : unitInterval → ℝ) ⁻¹' {0})).Nonempty := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨x0, hx0⟩ : ∃ x0, g x0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (ContinuousMap.ext hcon)
    refine ⟨x0, ?_⟩
    have hopen : IsOpen {x | g x ≠ 0} := isOpen_ne_fun g.continuous continuous_const
    refine (interior_maximal ?_ hopen) hx0
    intro y hy
    have := congrArg (fun h : C(unitInterval, ℝ) => h y) hgf
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hy
  · rintro ⟨x0, hx0⟩
    obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_interior (s := (f : unitInterval → ℝ) ⁻¹' {0})).isClosed_compl
      (isClosed_singleton (x := x0)) (by
        rw [Set.disjoint_singleton_right]; simpa using hx0)
    refine ⟨g, fun h => ?_, ?_⟩
    · have := hg1 (Set.mem_singleton x0)
      have h2 := congrArg (fun k : C(unitInterval, ℝ) => k x0) h
      simp at h2
      simp [h2] at this
    · refine ContinuousMap.ext fun y => ?_
      by_cases hy : y ∈ interior ((f : unitInterval → ℝ) ⁻¹' {0})
      · have : f y = 0 := by
          have h0 : y ∈ (f : unitInterval → ℝ) ⁻¹' {0} := interior_subset hy
          simpa using h0
        simp [this]
      · simp [hg0 hy]

/-- The zero divisors of `C([0,1])` are the functions vanishing on a nonempty open set. -/
@[dart_ring_fact]
theorem R_130_zeroDivisors_eq :
    zeroDivisors R_130 = {f : R_130 |
      (interior (((show C(unitInterval, ℝ) from f) : unitInterval → ℝ) ⁻¹' {0})).Nonempty} := by
  ext f
  exact R_130_mem_zeroDivisors_aux (show C(unitInterval, ℝ) from f)

end DartLean
