module

public import DartLean.Slop.EventuallyToeplitz.ToeplitzCorner
public import DartLean.Slop.Rings.R_83.Fred

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 6: `S(A, F)` maps unitally onto its corner `fSf`

Stage **S6**.  Šter (p. 34) uses the "canonical isomorphism `fSf ≅ S`" to move the
scalar matrix `(f aᵢⱼ f)` back to `S`.  Only one direction is needed: the unital ring map
`x ↦ σ^h x (τ^h f)` (`σ = shiftUp`, `τ = shiftDown`, `f = fCut h`).  Note `σ^h τ^h ≠ f` (since
`τ e₀ = e₀`, `σ^h τ^h eⱼ = e_h` for `j < h`), so the right factor must be `τ^h f`, not `τ^h`:
with `a = σ^h`, `b = τ^h f` one has `b a = τ^h σ^h = 1` (as `f σ^h = σ^h`) and `a b = f`, and
`cornerHomOfPair` turns any such pair into a unital ring map into `fSf`.  On Toeplitz matrices,
`σ^h T(φ) τ^h f = f T(φ) f = cornerToep h φ` (entrywise: both have `(i, j)` entry `φ_{j−i}` for
`i, j ≥ h` and `0` otherwise).

Stated as an existence statement.  Estimate 120–200
lines.
-/

open SterS SterT54

/-! ### A unital ring map into a corner from a pair `b a = 1`, `a b = f` -/

section Generic

variable {R : Type*} [Ring R] {f : R} (hf : IsIdempotentElem f) (a b : R)

/-- If `b a = 1` and `a b = f`, then `x ↦ a x b` is a unital ring map `R → fRf`. -/
noncomputable def cornerHomOfPair (hba : b * a = 1) (hab : a * b = f) : R →+* hf.Corner where
  toFun x := ⟨a * x * b, a * x * b, by
    calc f * (a * x * b) * f = (a * b) * a * x * b * (a * b) := by rw [hab]; noncomm_ring
      _ = a * (b * a) * x * (b * a) * b := by noncomm_ring
      _ = a * x * b := by rw [hba]; noncomm_ring⟩
  map_one' := Subtype.ext (by change a * 1 * b = f; rw [mul_one, hab])
  map_mul' x y := Subtype.ext (by
    change a * (x * y) * b = a * x * b * (a * y * b)
    calc a * (x * y) * b = a * x * (b * a) * y * b := by rw [hba]; noncomm_ring
      _ = a * x * b * (a * y * b) := by noncomm_ring)
  map_zero' := Subtype.ext (by change a * 0 * b = 0; rw [mul_zero, zero_mul])
  map_add' x y := Subtype.ext (by
    change a * (x + y) * b = a * x * b + a * y * b
    noncomm_ring)

theorem one_sub_mul_mul_one_sub (P T : R) :
    (1 - P) * T * (1 - P) = T - (T * P + P * (T - T * P)) := by noncomm_ring

@[simp] theorem cornerHomOfPair_val (hba : b * a = 1) (hab : a * b = f) (x : R) :
    (cornerHomOfPair hf a b hba hab x).val = a * x * b := rfl

end Generic

/-! ### Powers of the shifts in `M_ℕ(A)` -/

section Shifts

variable {A : Type u} [Ring A]

theorem shiftUp_pow_eq (h : ℕ) :
    (SterS.shiftUp : E A) ^ h = Finsupp.lmapDomain A Aᵐᵒᵖ (· + h) := by
  refine ext_of_single fun j c => ?_
  induction h generalizing j with
  | zero => simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, SterS.shiftUp_single, ih]
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, add_assoc, add_comm 1 n]

theorem shiftUp_pow_apply_add (h : ℕ) (w : W A) (i : ℕ) :
    ((SterS.shiftUp : E A) ^ h) w (i + h) = w i := by
  rw [shiftUp_pow_eq]
  simpa [Finsupp.lmapDomain_apply] using
    Finsupp.mapDomain_apply_of_injective (f := fun j : ℕ => j + h) (add_left_injective h) w i

theorem shiftUp_pow_apply_of_lt (h : ℕ) (w : W A) {i : ℕ} (hi : i < h) :
    ((SterS.shiftUp : E A) ^ h) w i = 0 := by
  rw [shiftUp_pow_eq]
  refine Finsupp.mapDomain_of_notMem_range (f := fun j : ℕ => j + h) w i ?_
  rintro ⟨j, hj⟩
  simp only at hj
  omega

theorem shiftDown_pow_mul_shiftUp_pow (h : ℕ) :
    (SterS.shiftDown : E A) ^ h * SterS.shiftUp ^ h = 1 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, DartLean.R_83.shiftUp_pow_single, DartLean.R_83.shiftDown_pow_single, Nat.add_sub_cancel]
  rfl

theorem one_sub_block_mul_shiftUp_pow (h : ℕ) :
    (1 - block h (1 : Matrix (Fin h) (Fin h) A)) * (SterS.shiftUp : E A) ^ h = SterS.shiftUp ^ h := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, DartLean.R_83.shiftUp_pow_single, DartLean.R_83.one_sub_block_one_single, ite_eq_right (by omega)]

theorem shiftUp_pow_mul_shiftDown_pow_mul_one_sub_block (h : ℕ) :
    (SterS.shiftUp : E A) ^ h * SterS.shiftDown ^ h * (1 - block h (1 : Matrix (Fin h) (Fin h) A)) =
      1 - block h 1 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, DartLean.R_83.one_sub_block_one_single]
  split_ifs with hj
  · simp
  · rw [DartLean.R_83.shiftDown_pow_single, DartLean.R_83.shiftUp_pow_single, Nat.sub_add_cancel (by omega)]

end Shifts

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

theorem shiftUp_pow_mul_toepL_mul (h : ℕ) (φ : LaurentSeries F) :
    (SterS.shiftUp : E A) ^ h * toepL A φ * (SterS.shiftDown ^ h * (1 - block h 1)) =
      (1 - block h 1) * toepL A φ * (1 - block h 1) := by
  refine ext_entry fun i j => ?_
  have hR : entry ((1 - block h (1 : Matrix (Fin h) (Fin h) A)) * toepL A φ *
      (1 - block h 1)) i j =
      if j < h then 0 else if i < h then 0 else algebraMap F A (φ.coeff ((j : ℤ) - i)) := by
    rw [one_sub_mul_mul_one_sub (R := E A), entry_sub, entry_add, entry_mul_block_one, entry_block_one_mul, entry_sub,
      entry_mul_block_one, entry_toepL]
    split_ifs <;> simp
  rw [hR, entry_def, e, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    DartLean.R_83.one_sub_block_one_single]
  split_ifs with hj hi
  · simp
  · exact shiftUp_pow_apply_of_lt h _ hi
  · rw [DartLean.R_83.shiftDown_pow_single]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + h := ⟨i - h, by omega⟩
    rw [shiftUp_pow_apply_add, apply_single, mul_one, entry_toepL]
    congr 2
    push_cast [Nat.cast_sub (show h ≤ j by omega)]
    ring

/-- **A unital ring map `S(A, F) → fSf` extending `toepS φ ↦ cornerToep h φ`.** -/
theorem exists_shiftCornerHom (h : ℕ) :
    ∃ Φ : ↥(sub A F) →+* (fCut_idem (A := A) (F := F) h).Corner,
      ∀ φ : LaurentSeries F, Φ (toepS φ) = cornerToep h φ := by
  have hf : ((fCut A F h : ↥(sub A F)) : E A) = 1 - block h 1 := rfl
  have hba : vShift F ^ h * fCut A F h * uShift F ^ h = (1 : ↥(sub A F)) := by
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hf, Subring.coe_one]
    change (SterS.shiftDown : E A) ^ h * (1 - block h 1) * SterS.shiftUp ^ h = 1
    rw [mul_assoc, one_sub_block_mul_shiftUp_pow, shiftDown_pow_mul_shiftUp_pow]
  have hab : uShift F ^ h * (vShift F ^ h * fCut A F h) = fCut A F h := by
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hf]
    change (SterS.shiftUp : E A) ^ h * ((SterS.shiftDown : E A) ^ h * (1 - block h 1)) = 1 - block h 1
    rw [← mul_assoc, shiftUp_pow_mul_shiftDown_pow_mul_one_sub_block]
  refine ⟨cornerHomOfPair (fCut_idem h) (uShift F ^ h) (vShift F ^ h * fCut A F h)
    hba hab, fun φ => Subtype.ext ?_⟩
  rw [cornerHomOfPair_val, cornerToep_val]
  apply Subtype.ext
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hf]
  exact shiftUp_pow_mul_toepL_mul h φ

end Ster2014

end DartLean
