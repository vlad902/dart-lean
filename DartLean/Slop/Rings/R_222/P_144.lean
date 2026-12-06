module

public import DartLean.Slop.Rings.R_222.Properties
public import DartLean.Slop.Matrix.Compressible

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222` is compressible (`PROP_000144`)

The rank-one argument of `ScalarFR.p144` (`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`)
needs every rank-one column map `y ⊗ e_k*`; an upper triangular ring only has those with `y`
supported in `{0, …, k}`.  That is still enough.

Let `e` be idempotent, `E = φ e`, and `C = φ (e r e)` central in `eRe`.  Commuting `C` with
`e (y ⊗ e_k*) e` gives, for `x, y ∈ im E` with `y` supported in `{0, …, k}`,

`x_k • C y = (C x)_k • y`.

For `0 ≠ x ∈ im E` let `k` be its top index (`x_k ≠ 0`, `x` supported in `{0, …, k}`): then `C`
acts on `S_k = im E ∩ F_k` as the scalar `(C x)_k / x_k`.  Fix one such `x₁` with top index
`k₁` and scalar `c`; for any other `x` with top index `k`, one of `x ∈ S_{k₁}` or `x₁ ∈ S_k`
holds, and either way `C x = c • x`.  So `C = c • E`, i.e. `e r e = e (c·1) e ∈ e Z(R) e`. -/

namespace R_222

variable {A : Type*} [Ring A] [Algebra ℚ A] (φ : A →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ))

/-- A nonzero finitely supported vector has a top index. -/
theorem exists_top {x : ℕ →₀ ℚ} (hx : x ≠ 0) : ∃ k, x k ≠ 0 ∧ ∀ m, k < m → x m = 0 := by
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
  refine ⟨x.support.max' hne, Finsupp.mem_support_iff.mp (x.support.max'_mem hne), fun m hm => ?_⟩
  by_contra h
  exact absurd (x.support.le_max' m (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hm)

/-- **Compressibility from upper triangular rank-one maps.** -/
theorem p144_of_upper (hinj : Function.Injective φ)
    (hrank : ∀ (i : ℕ) (w : ℕ →₀ ℚ), (∀ k, i < k → w k = 0) → ∃ a : A, φ a = rankOne i w) :
    P_144 A := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro c ⟨⟨r, rfl⟩, hc⟩
  set E := φ e with hE
  set C := φ (e * r * e) with hC
  have hEE : ∀ v, E (E v) = E v := fun v => by
    rw [← mul_apply_eq_comp, hE, ← map_mul, he.eq]
  have hCE : ∀ v, C (E v) = C v := fun v => by
    rw [← mul_apply_eq_comp, hC, hE, ← map_mul, mul_assoc, he.eq]
  have hEC : ∀ v, E (C v) = C v := fun v => by
    rw [← mul_apply_eq_comp, hC, hE, ← map_mul, ← mul_assoc, ← mul_assoc, he.eq]
  have key : ∀ (k : ℕ) (y x : ℕ →₀ ℚ), E y = y → (∀ m, k < m → y m = 0) → E x = x →
      x k • C y = (C x) k • y := by
    intro k y x hy hyk hx
    obtain ⟨a, ha⟩ := hrank k y hyk
    have h1 : φ (e * r * e * (e * a * e)) x = φ (e * a * e * (e * r * e)) x :=
      congrArg (fun t => φ t x) (hc _ ⟨a, rfl⟩)
    have hY : φ (e * a * e) = E * rankOne k y * E := by rw [map_mul, map_mul, ha]
    rw [map_mul φ (e * r * e) (e * a * e), map_mul φ (e * a * e) (e * r * e), hY, ← hC] at h1
    simpa only [mul_apply_eq_comp, rankOne_apply, hx, hEC, map_smul, hy] using h1
  -- on `S_k`, `C` is the scalar `(C x)_k / x_k`
  have hloc : ∀ (k : ℕ) (x : ℕ →₀ ℚ), E x = x → x k ≠ 0 → ∀ y, E y = y →
      (∀ m, k < m → y m = 0) → C y = ((x k)⁻¹ * (C x) k) • y := by
    intro k x hx hxk y hy hyk
    rw [mul_smul, ← key k y x hy hyk hx, smul_smul, inv_mul_cancel₀ hxk, one_smul]
  by_cases hE0 : E = 0
  · have he0 : e = 0 := hinj (by rw [← hE, hE0, map_zero])
    refine ⟨0, Set.zero_mem_center, ?_⟩
    simp [he0]
  obtain ⟨v, hv⟩ : ∃ v, E v ≠ 0 := by
    by_contra h
    push Not at h
    exact hE0 (LinearMap.ext h)
  set x₁ := E v
  have hx₁ : E x₁ = x₁ := hEE v
  obtain ⟨k₁, hk₁, hk₁top⟩ := exists_top hv
  set c : ℚ := (x₁ k₁)⁻¹ * (C x₁) k₁
  have hCx : ∀ x, E x = x → C x = c • x := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, smul_zero]
    obtain ⟨k, hk, hktop⟩ := exists_top hx0
    rcases le_total k k₁ with hkk | hkk
    · exact hloc k₁ x₁ hx₁ hk₁ x hx fun m hm => hktop m (by omega)
    · have h1 := hloc k x hx hk x₁ hx₁ fun m hm => hk₁top m (by omega)
      have h2 := hloc k₁ x₁ hx₁ hk₁ x₁ hx₁ hk₁top
      have hsc : (x k)⁻¹ * (C x) k = c := smul_left_injective ℚ hv (h1.symm.trans h2)
      rw [hloc k x hx hk x hx hktop, hsc]
  refine ⟨algebraMap ℚ A c, Set.algebraMap_mem_center c, hinj ?_⟩
  refine LinearMap.ext fun w => ?_
  change φ (e * algebraMap ℚ A c * e) w = C w
  rw [← hCE, hCx _ (hEE w), map_mul, map_mul, AlgHom.commutes, mul_apply_eq_comp,
    mul_apply_eq_comp, Module.algebraMap_end_apply, ← hE, map_smul, hEE]

end R_222

/-- `PROP_000144` for `RING_000222`: compressible, by the upper triangular rank-one argument. -/
@[dart_ring_property]
theorem P_144_R_222 : P_144 R_222 :=
  R_222.p144_of_upper (A := R_222) (R_222Sub.val : R_222Sub →ₐ[ℚ] _) R_222.toEnd_injective
    fun _ _ hw => ⟨⟨rankOne _ _, R_222.rankOne_mem hw⟩, rfl⟩

end DartLean
