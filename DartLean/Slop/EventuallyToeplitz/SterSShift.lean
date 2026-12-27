module

public import DartLean.Slop.EventuallyToeplitz.SterS

@[expose] public section

namespace DartLean

namespace SterS

universe u v

variable {A : Type u} [Ring A]

/-! # The two shifts inside `S(A, F)`, and the matrix unit `c·E₀₀`

Two small additions to `DartLean/Slop/EventuallyToeplitz/SterS.lean`:

* **both shifts lie in Šter's ring `S(A, F)`** for *every* `A` and `F`, so `S(A, F)` is never
  Dedekind finite: `shiftDown * shiftUp = 1` while `shiftUp * shiftDown` sends `e₀ ↦ e₁`.
  (`DartLean/Slop/Rings/R_70/ShiftPair.lean` proves exactly this for `S(ℚ, ℚ)` in that file's own
  bespoke model; this is the `SterS` version, which `RING_000067` needs over a field of
  characteristic `2`.)
* **`mu00 c`**, the matrix with `c` in position `(0,0)` and zeros elsewhere, with the ring
  homomorphism laws `mu00 (c + c') = mu00 c + mu00 c'`, `mu00 c * mu00 c' = mu00 (c c')` and
  `FinEntries (mu00 c)`.  This is the "replace the `1,1` position of the identity matrix"
  gadget of DaRT's reason for `RING_000067 × PROP_000041`.
-/

/-! ### Entries of the two shifts -/

theorem entry_shiftUp (i j : ℕ) :
    entry (shiftUp : E A) i j = if j + 1 = i then 1 else 0 := by
  rw [entry_def, e, shiftUp_single, Finsupp.single_apply]
  by_cases h : j + 1 = i
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem entry_shiftDown (i j : ℕ) :
    entry (shiftDown : E A) i j = if j.pred = i then 1 else 0 := by
  rw [entry_def, e, shiftDown_single, Finsupp.single_apply]
  by_cases h : j.pred = i
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- `shiftUp` is Toeplitz from row `0` on: its `(i,j)` entry is `[j + 1 = i]`. -/
theorem isToeplitzTail_shiftUp : IsToeplitzTail (shiftUp : E A) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_shiftUp, entry_shiftUp]
  by_cases h : j + 1 = i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- `shiftDown` is Toeplitz from row `1` on: the `(0,0)` entry is the only break in the
superdiagonal pattern. -/
theorem isToeplitzTail_shiftDown : IsToeplitzTail (shiftDown : E A) := by
  refine ⟨1, fun i j hi => ?_⟩
  rw [entry_shiftDown, entry_shiftDown]
  match j with
  | 0 =>
      simp only [Nat.pred_zero, Nat.pred_succ]
      rw [ite_eq_right (by omega : ¬ (0 = i + 1)), ite_eq_right (by omega : ¬ (0 = i))]
  | (j + 1) =>
      simp only [Nat.pred_succ]
      by_cases h : j + 1 = i + 1
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

section FTail

variable (F : Type v) [CommRing F] [Algebra F A]

theorem isFTail_shiftUp : IsFTail F (shiftUp : E A) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_shiftUp]
  split
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem isFTail_shiftDown : IsFTail F (shiftDown : E A) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_shiftDown]
  split
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem shiftUp_mem_sub : (shiftUp : E A) ∈ sub A F :=
  ⟨isToeplitzTail_shiftUp, isFTail_shiftUp F⟩

theorem shiftDown_mem_sub : (shiftDown : E A) ∈ sub A F :=
  ⟨isToeplitzTail_shiftDown, isFTail_shiftDown F⟩

end FTail

/-! ### `S(A, F)` is not Dedekind finite -/

/-- `σ τ ≠ 1`: the `(1,0)` entry of `shiftUp * shiftDown` is `1`, not `0`. -/
theorem shiftUp_mul_shiftDown_ne_one [Nontrivial A] :
    (shiftUp : E A) * shiftDown ≠ 1 := by
  intro h
  have hone : entry ((shiftUp : E A) * shiftDown) 1 0 = (1 : A) := by
    change (shiftUp : E A) ((shiftDown : E A) (e 0)) 1 = 1
    rw [e, shiftDown_single, Nat.pred_zero, shiftUp_single, Finsupp.single_eq_same]
  rw [h, entry_one] at hone
  rw [ite_eq_right (by omega : ¬ ((0 : ℕ) = 1))] at hone
  exact zero_ne_one hone

section NotDedekindFinite

variable (F : Type v) [CommRing F] [Algebra F A]

/-- `shiftUp`, as an element of Šter's ring `S(A, F)`. -/
noncomputable def uShift : sub A F := ⟨shiftUp, shiftUp_mem_sub F⟩

/-- `shiftDown`, as an element of Šter's ring `S(A, F)`. -/
noncomputable def vShift : sub A F := ⟨shiftDown, shiftDown_mem_sub F⟩

theorem vShift_mul_uShift : vShift F * uShift F = (1 : sub A F) :=
  Subtype.ext shiftDown_mul_shiftUp

theorem uShift_mul_vShift_ne_one [Nontrivial A] :
    uShift F * vShift F ≠ (1 : sub A F) := fun h =>
  shiftUp_mul_shiftDown_ne_one (congrArg Subtype.val h)

end NotDedekindFinite

/-! ### The matrix unit `c·E₀₀` -/

/-- The matrix with `c` in position `(0,0)` and `0` everywhere else. -/
noncomputable def mu00 (c : A) : E A :=
  (Finsupp.lsingle 0 : A →ₗ[Aᵐᵒᵖ] W A) ∘ₗ diagLM c ∘ₗ (FunLike.evalLinearMap Aᵐᵒᵖ (W A) 0 : W A →ₗ[Aᵐᵒᵖ] A)

theorem mu00_apply (c : A) (v : W A) : mu00 c v = Finsupp.single 0 (c * v 0) := rfl

@[simp] theorem entry_mu00_zero_zero (c : A) : entry (mu00 c) 0 0 = c := by
  rw [entry_def, mu00_apply, e, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]

theorem mu00_add (c c' : A) : mu00 (c + c') = mu00 c + mu00 c' := by
  refine ext_of_single fun j b => ?_
  rw [LinearMap.add_apply, mu00_apply, mu00_apply, mu00_apply, add_mul, Finsupp.single_add]

theorem mu00_mul (c c' : A) : mu00 c * mu00 c' = mu00 (c * c') := by
  refine ext_of_single fun j b => ?_
  rw [mul_apply_eq_comp, mu00_apply, mu00_apply, Finsupp.single_eq_same, mu00_apply,
    mul_assoc]

theorem mu00_eq_zero_iff (c : A) : mu00 c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := entry_mu00_zero_zero c
    rw [h, entry_zero] at this
    exact this.symm
  · refine ext_of_single fun j b => ?_
    rw [mu00_apply, h, zero_mul, Finsupp.single_zero]
    rfl

theorem finEntries_mu00 (c : A) : FinEntries (mu00 c) := by
  classical
  refine ⟨{0}, fun j hj => ?_, fun j i hi => ?_⟩
  · rw [mu00_apply, e, Finsupp.single_apply,
      ite_eq_right (fun h : 0 = j => hj (Finset.mem_singleton.2 h.symm)), mul_zero,
      Finsupp.single_zero]
  · rw [mu00_apply, Finsupp.single_apply,
      ite_eq_right (fun h : i = 0 => hi (Finset.mem_singleton.2 h))]

end SterS

end DartLean
