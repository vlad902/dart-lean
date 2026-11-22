module

public import DartLean.Slop.Excellence.ArtinianNotJ0
public import DartLean.Slop.Rings.R_50.Def
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

namespace DartLean

open MvPolynomial TrivSqZeroExt

/-! # `RING_000050 = ℝ[x,y,z]/(x², y², xz, yz, z² − xy)`: local, Artinian, non-reduced

Three structural facts that several `PROP` rows for this ring share.

* **Local.** `ev_50 : R_50 → ℝ` (evaluation at the origin) is onto a field with nil kernel
  (`R_50_isNilpotent_of_ev_eq_zero`, already in `Def.lean`), so `x` is a unit iff `ev_50 x ≠ 0`.
* **Artinian.** `R_50` is a Noetherian ring of Krull dimension `0` (`R_50_krullDim_eq`),
  hence Artinian by Hopkins–Levitzki.
* **Non-reduced, and `x ∉ (y)`, `y ∉ (x)`.**  Rather than computing `I_50` we exhibit two
  `ℝ`-algebra maps onto the **dual numbers** `ℝ[ε] = TrivSqZeroExt ℝ ℝ`:
  `δx : x ↦ ε, y ↦ 0, z ↦ 0` and `δy : y ↦ ε, x ↦ 0, z ↦ 0`.  Every generator of `I_50` is
  killed by both (each is a product of two of `x, y, z` at most one of which survives, and
  `ε² = 0`), so both descend to `R_50`.  `δx` separates `x` from the ideal `(y)` and `δy`
  separates `y` from `(x)` — that is DART's *"(x) and (y) cannot be arranged in a chain"* — and
  `δx` alone shows `x ≠ 0` while `x² = 0`, so `R_50` is not reduced.
-/

section

/-- Krull dimension `0`: every prime contains the nilradical, which is already the maximal ideal
`ker ev_50`, so every prime *is* `ker ev_50`. -/
theorem R_50_ringKrullDim_eq : ringKrullDim R_50 = 0 := by
  have h0 : Ring.KrullDimLE 0 R_50 := by
    refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
    have hle : RingHom.ker ev_50 ≤ P := by
      intro x hx
      obtain ⟨n, hn⟩ := R_50_isNilpotent_of_ev_eq_zero (RingHom.mem_ker.mp hx)
      have hxn : x ^ n ∈ P := hn ▸ P.zero_mem
      exact hP.mem_of_pow_mem n hxn
    exact (R_50_ker_ev_isMaximal.eq_of_le hP.ne_top hle) ▸ R_50_ker_ev_isMaximal
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]; exact h0
  · exact Order.krullDim_nonneg

end

namespace R_50

/-! ### Local -/

theorem isUnit_iff_ev_ne_zero {x : R_50} : IsUnit x ↔ ev_50 x ≠ 0 := by
  constructor
  · intro hx h0
    have hu : IsUnit (ev_50 x) := hx.map ev_50
    rw [h0] at hu
    exact not_isUnit_zero hu
  · intro h
    have hu : IsUnit (π_50 (C (ev_50 x))) := by
      refine ⟨⟨π_50 (C (ev_50 x)), π_50 (C (ev_50 x)⁻¹), ?_, ?_⟩, rfl⟩ <;>
        · rw [← map_mul, ← C_mul]
          first
            | rw [mul_inv_cancel₀ h]
            | rw [inv_mul_cancel₀ h]
          rw [C_1, map_one]
    have hnil : IsNilpotent (x - π_50 (C (ev_50 x))) := by
      refine R_50_isNilpotent_of_ev_eq_zero ?_
      rw [map_sub, ev_50_π]
      simp
    have := hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
    simpa using this

instance : IsLocalRing R_50 where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have h : ev_50 a + ev_50 b = 1 := by rw [← map_add, hab, map_one]
    rcases eq_or_ne (ev_50 a) 0 with h0 | h0
    · refine Or.inr (isUnit_iff_ev_ne_zero.mpr ?_)
      rw [h0, zero_add] at h
      rw [h]
      exact one_ne_zero
    · exact Or.inl (isUnit_iff_ev_ne_zero.mpr h0)

/-! ### Artinian -/

instance : IsNoetherianRing R_50 := by
  unfold R_50; infer_instance

instance : Ring.KrullDimLE 0 R_50 :=
  ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr R_50_ringKrullDim_eq

instance : IsArtinianRing R_50 :=
  IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-! ### The two dual-number specializations -/

/-- `ℝ[ε]`, the dual numbers. -/
abbrev Dual : Type := TrivSqZeroExt ℝ ℝ

/-- `x ↦ ε, y ↦ 0, z ↦ 0` on `ℝ[x,y,z]`. -/
noncomputable def δx' : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Dual :=
  MvPolynomial.aeval ![inr 1, 0, 0]

/-- `y ↦ ε, x ↦ 0, z ↦ 0` on `ℝ[x,y,z]`. -/
noncomputable def δy' : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Dual :=
  MvPolynomial.aeval ![0, inr 1, 0]

theorem I_50_le_ker_δx' : I_50 ≤ RingHom.ker (δx' : MvPolynomial (Fin 3) ℝ →+* Dual) := by
  rw [I_50, Ideal.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl) <;>
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      change δx' _ = 0
      simp [δx', Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]

theorem I_50_le_ker_δy' : I_50 ≤ RingHom.ker (δy' : MvPolynomial (Fin 3) ℝ →+* Dual) := by
  rw [I_50, Ideal.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl) <;>
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      change δy' _ = 0
      simp [δy', Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]

/-- `δx : R_50 → ℝ[ε]`, `x ↦ ε`, `y, z ↦ 0`. -/
noncomputable def δx : R_50 →+* Dual :=
  Ideal.Quotient.lift I_50 (δx' : MvPolynomial (Fin 3) ℝ →+* Dual) fun _ ha => I_50_le_ker_δx' ha

/-- `δy : R_50 → ℝ[ε]`, `y ↦ ε`, `x, z ↦ 0`. -/
noncomputable def δy : R_50 →+* Dual :=
  Ideal.Quotient.lift I_50 (δy' : MvPolynomial (Fin 3) ℝ →+* Dual) fun _ ha => I_50_le_ker_δy' ha

/-- The image of `x` in `R_50`. -/
noncomputable def xx : R_50 := π_50 (X 0)
/-- The image of `y` in `R_50`. -/
noncomputable def yy : R_50 := π_50 (X 1)

@[simp] theorem δx_xx : δx xx = inr 1 := by
  have h : δx xx = δx' (X 0) := rfl
  rw [h, δx']; simp
@[simp] theorem δx_yy : δx yy = 0 := by
  have h : δx yy = δx' (X 1) := rfl
  rw [h, δx']; simp
@[simp] theorem δy_xx : δy xx = 0 := by
  have h : δy xx = δy' (X 0) := rfl
  rw [h, δy']; simp
@[simp] theorem δy_yy : δy yy = inr 1 := by
  have h : δy yy = δy' (X 1) := rfl
  rw [h, δy']; simp

theorem inr_one_ne_zero : (inr 1 : Dual) ≠ 0 := by
  intro h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp at h2

theorem xx_ne_zero : xx ≠ 0 := by
  intro h
  have := congrArg δx h
  rw [δx_xx, map_zero] at this
  exact inr_one_ne_zero this

theorem xx_sq : xx * xx = 0 := by
  rw [xx, ← map_mul, ← pow_two]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))

/-- `R_50` is not reduced: the image of `x` is a nonzero square-zero element. -/
theorem not_isReduced : ¬ IsReduced R_50 := by
  intro h
  exact xx_ne_zero (h.eq_zero xx ⟨2, by rw [pow_two]; exact xx_sq⟩)

theorem not_isField : ¬ IsField R_50 := not_isField_of_not_isReduced R_50 not_isReduced

end R_50

end DartLean
