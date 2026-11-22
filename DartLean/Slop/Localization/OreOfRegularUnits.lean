module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.RingProperties.P_84.Def
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public section

/-! # Ore rings from invertible regular elements, and from duo rings

Shared lemmas for `T_100369`–`T_100374` .

* `isUnit_of_mul_eq_one_of_mem_nonZeroDivisors` / `isUnit_of_mul_eq_one_of_mem_nonZeroDivisors'`:
  a regular element with a one-sided inverse is a unit.
* `linearEquivSpanSingleton`: `r ↦ r s` is an isomorphism `R ≅ R s` when `s` has zero left
  annihilator.
* `nonempty_oreSet_of_forall_isUnit`, `P_94_left_right_of_forall_isUnit`: if every regular element of `R`
  is a unit, then `R` is left and right Ore (`r·1 = s·(s⁻¹r)` and `1·r = (rs⁻¹)·s`).
* `P_94_left_of_forall_mul_mem` (`s r ∈ R s` for every regular `s`, i.e. `sR ⊆ Rs`) and
  `P_94_left_of_P_84_left`: a left duo ring is left Ore.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- A regular element with a left inverse is a unit. -/
theorem isUnit_of_mul_eq_one_of_mem_nonZeroDivisors {s u : R} (hs : s ∈ nonZeroDivisors R)
    (hu : u * s = 1) : IsUnit s := by
  have h0 : (s * u - 1) * s = 0 := by
    rw [sub_mul, mul_assoc, hu, mul_one, one_mul, sub_self]
  have hsu : s * u = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).2 _ h0)
  exact ⟨⟨s, u, hsu, hu⟩, rfl⟩

/-- A regular element with a right inverse is a unit. -/
theorem isUnit_of_mul_eq_one_of_mem_nonZeroDivisors' {s c : R} (hs : s ∈ nonZeroDivisors R)
    (hc : s * c = 1) : IsUnit s := by
  have h0 : s * (c * s - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, hc, mul_one, one_mul, sub_self]
  have hcs : c * s = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ h0)
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors hs hcs

/-- For `s` with zero left annihilator (e.g. `s` regular), `r ↦ r * s` is an isomorphism of left
`R`-modules `R ≃ₗ[R] R s`. -/
noncomputable def linearEquivSpanSingleton {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) :
    R ≃ₗ[R] Ideal.span ({s} : Set R) :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton R R s) fun x y hxy => by
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        smul_eq_mul, ← sub_eq_zero, ← sub_mul] at hxy
      exact sub_eq_zero.mp (hs _ hxy)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R R s).symm)

@[simp] theorem linearEquivSpanSingleton_apply {s : R} (hs : ∀ x : R, x * s = 0 → x = 0)
    (r : R) : (linearEquivSpanSingleton hs r : R) = r * s := rfl

/-- If every regular element of `R` is a unit, the regular elements form a (left) Ore set:
`oreDenom r s := 1`, `oreNum r s := r * s⁻¹`. -/
theorem nonempty_oreSet_of_forall_isUnit (h : ∀ s ∈ nonZeroDivisors R, IsUnit s) :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors R)) := by
  have key : ∀ s : nonZeroDivisors R, ∃ t : R, t * (s : R) = 1 ∧ (s : R) * t = 1 := by
    intro s
    obtain ⟨u, hu⟩ := h (s : R) s.property
    exact ⟨((u⁻¹ : Rˣ) : R), by rw [← hu]; simp, by rw [← hu]; simp⟩
  choose inv hli hri using key
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have : r₁ * (s : R) * inv s = r₂ * (s : R) * inv s := by rw [hs]
      rw [mul_assoc, hri, mul_one, mul_assoc, hri, mul_one] at this
      simpa using this⟩
    oreNum := fun r s ↦ r * inv s
    oreDenom := fun _ _ ↦ 1
    ore_eq := fun r s ↦ by
      change (1 : R) * r = r * inv s * (s : R)
      rw [one_mul, mul_assoc, hli, mul_one] }⟩

/-- Every regular element of `R` is a unit iff the same holds in `Rᵐᵒᵖ`. -/
theorem forall_isUnit_op_of_forall_isUnit (h : ∀ s ∈ nonZeroDivisors R, IsUnit s) :
    ∀ s ∈ nonZeroDivisors Rᵐᵒᵖ, IsUnit s := by
  intro s hs
  have hs' : s.unop ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff] at hs ⊢
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact MulOpposite.op_injective (hs.2 _ (MulOpposite.unop_injective (by simpa using hx)))
    · exact MulOpposite.op_injective (hs.1 _ (MulOpposite.unop_injective (by simpa using hx)))
  simpa using (h _ hs').op

/-- **Shared lemma for T_100369–T_100373.** If every regular element of `R` is a unit, then `R` is a
left and right Ore ring. -/
theorem P_94_left_right_of_forall_isUnit (h : ∀ s ∈ nonZeroDivisors R, IsUnit s) :
    P_94.left R ∧ P_94.right R :=
  ⟨nonempty_oreSet_of_forall_isUnit h,
    nonempty_oreSet_of_forall_isUnit (forall_isUnit_op_of_forall_isUnit h)⟩

/-- If `s * r ∈ R s` for every regular `s` and every `r` (in particular if every principal left
ideal `R s` with `s` regular is two-sided), then `R` is left Ore with `oreDenom r s := s`. -/
theorem P_94_left_of_forall_mul_mem
    (h : ∀ s ∈ nonZeroDivisors R, ∀ r : R, ∃ r' : R, s * r = r' * s) : P_94.left R := by
  choose num hnum using fun (r : R) (s : nonZeroDivisors R) => h s s.property r
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ num r s
    oreDenom := fun _ s ↦ s
    ore_eq := fun r s ↦ hnum r s }⟩

/-- **T_100374, left-handed core.** A left duo ring (every left ideal two-sided) is left Ore. -/
theorem P_94_left_of_P_84_left (h : P_84.left R) : P_94.left R := by
  refine P_94_left_of_forall_mul_mem fun s _ r => ?_
  have := h (Ideal.span {s})
  have hmem : s * r ∈ Ideal.span ({s} : Set R) :=
    Ideal.mul_mem_right r _ (Ideal.subset_span rfl)
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨r', hr'.symm⟩

end DartLean
