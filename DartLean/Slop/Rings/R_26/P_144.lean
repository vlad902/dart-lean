module

public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.Rings.R_26.Iso
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

namespace DartLean

/-! # `RING_000026` (`≅ RING_000030`) is compressible

`P_144` asks `Z(eRe) = e Z(R) e` for every idempotent `e`.  We prove it for
`R_30 = [[ℤ, F₂], [0, F₂]]` and transport along `R_26_ringEquiv_R_30`.

The idempotents of `R_30` are `0`, `1`, `[[1, n], [0, 0]]` and `[[0, n], [0, 1]]`.  For `e = 1` both
sides are `Z(R)`.  For every other idempotent, each corner element `e r e` is already `e z e` for a
*central* `z = [[k, k̄], [0, k̄]]` (`k = r₁₁` resp. a lift of `r₂₂`), so `eRe = e Z(R) e` and the
inclusion `Z(eRe) ⊆ eRe` closes the argument.
-/

/-- If every corner element `e r e` is `e z e` for a central `z`, then `Z(eRe) = e Z(R) e`. -/
theorem cornerCenter_eq_centerCorner_of_forall_exists_center {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (h : ∀ r : R, ∃ z ∈ Set.center R, e * r * e = e * z * e) :
    cornerCenter e = centerCorner e := by
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro _ ⟨⟨r, rfl⟩, -⟩
  obtain ⟨z, hz, hzr⟩ := h r
  exact ⟨z, hz, hzr.symm⟩

namespace R_30

/-- The scalar matrices `[[k, 0], [0, k̄]]` are central in `R_30`. -/
theorem mk_scalar_mem_center (k : ℤ) : mk k (k : ZMod 2) 0 ∈ Set.center R_30 := by
  rw [Semigroup.mem_center_iff]
  intro g
  obtain ⟨a, b, n, rfl⟩ := exists_mk g
  rw [mk_mul_mk, mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  ring

end R_30

theorem P_144_R_30_aux : P_144 R_30 := by
  intro e he
  obtain ⟨a, b, n, rfl⟩ := R_30.exists_mk e
  have hidem : R_30.mk a b n * R_30.mk a b n = R_30.mk a b n := he.eq
  rw [R_30.mk_mul_mk, R_30.mk_eq_mk_iff] at hidem
  obtain ⟨ha, hb, hn⟩ := hidem
  have ha' : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hcases : ∀ (b n : ZMod 2) (c : ZMod 2), (c = 0 ∨ c = 1) → b * b = b → c * n + n * b = n →
      (c = 1 ∧ b = 1 ∧ n = 0) ∨ (c = 1 ∧ b = 0) ∨ (c = 0 ∧ b = 1) ∨ (c = 0 ∧ b = 0 ∧ n = 0) := by
    decide
  have hc : ((a : ℤ) : ZMod 2) = 0 ∨ ((a : ℤ) : ZMod 2) = 1 := by
    rcases ha' with rfl | rfl <;> simp
  rcases ha' with rfl | rfl
  · -- `a = 0`
    rcases hcases b n _ hc hb hn with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl, rfl⟩
    · simp at h1
    · simp at h1
    · -- `e = [[0, n], [0, 1]]`
      refine cornerCenter_eq_centerCorner_of_forall_exists_center he fun r => ?_
      obtain ⟨a', b', n', rfl⟩ := R_30.exists_mk r
      refine ⟨R_30.mk (b'.val : ℤ) ((b'.val : ℤ) : ZMod 2) 0, R_30.mk_scalar_mem_center _, ?_⟩
      simp only [R_30.mk_mul_mk, R_30.mk_eq_mk_iff]
      refine ⟨by ring, ?_, ?_⟩
      · simp
      · simp
    · -- `e = 0`
      refine cornerCenter_eq_centerCorner_of_forall_exists_center he fun r => ?_
      exact ⟨0, Set.zero_mem_center, by rw [R_30.mk_zero]; simp⟩
  · -- `a = 1`
    rcases hcases b n _ hc hb hn with ⟨-, rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · -- `e = 1`
      rw [R_30.mk_one]
      have hr : (Set.range fun r : R_30 => (1 : R_30) * r * 1) = Set.univ := by
        ext x; exact ⟨fun _ => trivial, fun _ => ⟨x, by simp⟩⟩
      ext x
      rw [cornerCenter, centerCorner, Set.mem_ofPred_eq, hr]
      constructor
      · rintro ⟨-, hcx⟩
        exact ⟨x, Semigroup.mem_center_iff.mpr fun g => (hcx g (Set.mem_univ g)).symm, by simp⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Set.mem_univ _, fun y _ => ?_⟩
        change (1 : R_30) * z * 1 * y = y * ((1 : R_30) * z * 1)
        rw [one_mul, mul_one]
        exact (Semigroup.mem_center_iff.mp hz y).symm
    · -- `e = [[1, n], [0, 0]]`
      refine cornerCenter_eq_centerCorner_of_forall_exists_center he fun r => ?_
      obtain ⟨a', b', n', rfl⟩ := R_30.exists_mk r
      refine ⟨R_30.mk a' (a' : ZMod 2) 0, R_30.mk_scalar_mem_center _, ?_⟩
      simp only [R_30.mk_mul_mk, R_30.mk_eq_mk_iff]
      refine ⟨?_, ?_, ?_⟩ <;> simp
    · simp at h1
    · simp at h1

/-- **`RING_000026` is compressible** (`PROP_000144`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem P_144_R_26 : P_144 R_26 :=
  P_144.well_defined R_26_ringEquiv_R_30.symm P_144_R_30_aux

end DartLean
