module

public import DartLean.Slop.Rings.R_149.Elements

@[expose] public section

/-! # `R_149 → k[[y]]`: killing `x`

`φ₀ : k[[x, y]]/(x², xy) → k[[y]]` is the ring map induced by `x ↦ 0`; its kernel is `k·x`
(`exists_eq_of_φ₀_eq_zero`), so `(x) = ker φ₀` is prime. -/

namespace DartLean

universe u

namespace R_149

open MvPowerSeries R_149

variable (prm : R_149.Param.{u})

/-- `() ↦ 1`, the embedding of the `y`-variable. -/
def eY : Unit ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => rfl⟩

/-- Killing `x`: `k[[x, y]] → k[[y]]`. -/
noncomputable def kill : R_149Series prm →+* PowerSeries prm.k :=
  (killCompl (R := prm.k) eY).toRingHom

theorem kill_X_zero : kill prm (X 0) = 0 :=
  killCompl_X_eq_zero fun ⟨_, h⟩ => by change (1 : Fin 2) = 0 at h; exact absurd h (by decide)

theorem I_149_le_ker_kill : I_149 prm ≤ RingHom.ker (kill prm) := by
  rw [I_149, Ideal.span_le]
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker, kill_X_zero]

/-- `φ₀ : R_149 → k[[y]]`. -/
noncomputable def φ₀ : R_149 prm →+* PowerSeries prm.k :=
  Ideal.Quotient.lift (I_149 prm) (kill prm) fun _ ha => I_149_le_ker_kill prm ha

theorem φ₀_π (f : R_149Series prm) : φ₀ prm (π_149 prm f) = kill prm f := rfl

theorem embDomain_eq {m : Fin 2 →₀ ℕ} (hm : m 0 = 0) :
    Finsupp.embDomain eY (Finsupp.single () (m 1)) = m := by
  ext i
  fin_cases i
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨_, h⟩ => by
      change (1 : Fin 2) = 0 at h; exact absurd h (by decide)]
    exact hm.symm
  · change (Finsupp.embDomain eY _) (eY ()) = m 1
    rw [Finsupp.embDomain_apply_self]
    simp

/-- **`ker φ₀ = k·x`.** -/
theorem exists_eq_of_φ₀_eq_zero {z : R_149 prm} (hz : φ₀ prm z = 0) :
    ∃ c : prm.k, z = π_149 prm (C c) * x_149 prm := by
  obtain ⟨f, rfl⟩ := π_149_surjective prm z
  have h0 : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → coeff m f = 0 := by
    intro m hm
    have := congrArg (MvPowerSeries.coeff (Finsupp.single () (m 1))) hz
    rw [φ₀_π, kill, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_killCompl,
      embDomain_eq hm] at this
    simpa using this
  refine ⟨coeff ex f, ?_⟩
  rw [x_149, ← map_mul, ← sub_eq_zero, ← map_sub, π_149_eq_zero_iff, C_mul_X_zero_eq,
    mem_I_149_iff]
  refine ⟨fun m hm => ?_, ?_⟩
  · have hne : m ≠ ex := by rintro rfl; simp at hm
    rw [map_sub, h0 m hm, coeff_monomial_ne hne, zero_sub, neg_zero]
  · rw [map_sub, coeff_monomial_same, sub_self]

/-- `ι : k → R_149`. -/
noncomputable def ι : prm.k →+* R_149 prm := (π_149 prm).comp C

theorem ι_apply (c : prm.k) : ι prm c = π_149 prm (C c) := rfl

theorem φ₀_x : φ₀ prm (x_149 prm) = 0 := kill_X_zero prm

theorem φ₀_y : φ₀ prm (y_149 prm) = PowerSeries.X := by
  rw [y_149, φ₀_π, kill, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact killCompl_X (R := prm.k) (e := eY) ()

/-- **`(x) = ker φ₀`.** -/
theorem ker_φ₀ : RingHom.ker (φ₀ prm) = Ideal.span {x_149 prm} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨c, rfl⟩ := exists_eq_of_φ₀_eq_zero prm hz
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact φ₀_x prm

end R_149

end DartLean
