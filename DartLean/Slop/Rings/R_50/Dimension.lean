module

public import DartLean.Slop.Rings.R_50.Subsets
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

open Cardinal MvPolynomial
open scoped Pointwise

namespace DartLean

/-- Krull dimension `0` (`R_50_ringKrullDim_eq`). -/
@[dart_ring_fact]
theorem R_50_krullDim_eq : ringClassicalKrullDim R_50 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact R_50_ringKrullDim_eq

@[dart_ring_fact]
theorem R_50_card_eq : Cardinal.mk R_50 = 𝔠 := by
  have hmv : Cardinal.mk (MvPolynomial (Fin 3) ℝ) = 𝔠 := by
    have e : MvPolynomial (Fin 3) ℝ ≃ ((Fin 3 →₀ ℕ) →₀ ℝ) := AddMonoidAlgebra.coeffEquiv
    rw [Cardinal.mk_congr e]
    have h1 : Cardinal.mk (Fin 3 →₀ ℕ) = ℵ₀ := by
      rw [Cardinal.mk_congr (Finsupp.equivFunOnFinite (α := Fin 3) (M := ℕ))]
      simp
    have : Infinite (Fin 3 →₀ ℕ) := by rw [Cardinal.infinite_iff, h1]
    rw [Cardinal.mk_finsupp_of_infinite, h1, Cardinal.mk_real]
    simp [Cardinal.aleph0_le_continuum]
  refine le_antisymm ?_ ?_
  · rw [← hmv]; exact Cardinal.mk_le_of_surjective π_50_surjective
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun r : ℝ ↦ π_50 (C r))
      fun a b h ↦ by simpa using congrArg ev_50 h

/-! # Composition length and Loewy length of `RING_000050`

`R_50 = ℝ[x,y,z]/(x², y², xz, yz, z² − xy)` has `ℝ`-basis `1, x, y, z, xy`
(`R_50.nf_all` gives spanning), `J = (x, y, z)`, `J² = ℝ·xy ≠ 0` and `J³ = 0`.  So its Loewy length
is `3`, and its composition length is `5`: the chain `0 ⊂ (xy) ⊂ (xy, z) ⊂ (xy, z, y) ⊂ J ⊂ R`
is strict, and `ℓ ≤ dim_ℝ R_50 ≤ 5`. -/

theorem R_50_mem_jacobson_iff {x : R_50} : x ∈ Ring.jacobson R_50 ↔ ev_50 x = 0 := by
  rw [R_50_jacobson_eq, RingHom.mem_ker]

theorem R_50_jacobson_pow_three : Ring.jacobson R_50 ^ 3 = ⊥ := by
  rw [pow_succ, pow_succ, pow_one, eq_bot_iff, Ideal.mul_le]
  intro a ha c hc
  rw [Ideal.mem_bot]
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun u v hu hv => ?_)
  · exact R_50_mul_mul_eq_zero (R_50_mem_jacobson_iff.mp hx) (R_50_mem_jacobson_iff.mp hy)
      (R_50_mem_jacobson_iff.mp hc)
  · rw [add_mul, hu, hv, add_zero]

theorem R_50_jacobson_sq_ne_bot : Ring.jacobson R_50 ^ 2 ≠ ⊥ := by
  intro h
  have : R_50.xx * R_50.yy ∈ Ring.jacobson R_50 ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (R_50_mem_jacobson_iff.mpr R_50_ev_xx)
      (R_50_mem_jacobson_iff.mpr R_50_ev_yy)
  rw [h, Ideal.mem_bot] at this
  exact R_50_xy_ne_zero this

/-- **`DIM_000007` for `RING_000050`: Loewy length `3`** (`J³ = 0 ≠ J²`). -/
@[dart_ring_fact]
theorem R_50_loewyLength_eq : loewyLengthLeft R_50 = 3 := by
  have : IsArtinianRing R_50 := P_63_left_R_50
  have := loewyLengthLeft_eq_succ_of_semisimple_quotient (R := R_50) (n := 2)
    R_50_jacobson_pow_three R_50_jacobson_sq_ne_bot
  simpa using this

namespace R_50

theorem zz_notMem_span : zz ∉ Ideal.span {xx * yy} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  apply R_50_xy_ne_zero
  rw [← zz_zz, ← hc, mul_mul_mul_comm, xy_xy, mul_zero]

theorem yy_notMem_span : yy ∉ Ideal.span {xx * yy, zz} := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  apply R_50_xy_ne_zero
  have := congrArg (xx * ·) hab
  simp only [mul_add] at this
  rw [← this, mul_left_comm, xx_xy, mul_zero, mul_left_comm, xx_zz, mul_zero, add_zero]

theorem xx_notMem_span : xx ∉ Ideal.span {xx * yy, zz, yy} := by
  intro h
  obtain ⟨a, w, hw, haw⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hw
  apply R_50_xy_ne_zero
  have := congrArg (· * yy) haw
  simp only [add_mul] at this
  rw [this, ← hbc, add_mul, mul_assoc, mul_comm (xx * yy) yy, yy_xy, mul_zero, zero_add,
    mul_assoc, mul_comm zz yy, yy_zz, mul_zero, zero_add, mul_assoc, yy_yy, mul_zero]

theorem span3_le_jacobson : Ideal.span {xx * yy, zz, yy} ≤ Ring.jacobson R_50 := by
  rw [Ideal.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, R_50_mem_jacobson_iff]
  · rw [map_mul, R_50_ev_xx, zero_mul]
  · simp [zz]
  · exact R_50_ev_yy

theorem chain_strictMono : StrictMono ![(⊥ : Ideal R_50), Ideal.span {xx * yy},
    Ideal.span {xx * yy, zz}, Ideal.span {xx * yy, zz, yy}, Ring.jacobson R_50, ⊤] := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · refine bot_lt_iff_ne_bot.mpr fun h => R_50_xy_ne_zero ?_
    have : xx * yy ∈ Ideal.span {xx * yy} := Ideal.subset_span rfl
    change Ideal.span {xx * yy} = ⊥ at h
    rwa [h, Ideal.mem_bot] at this
  · refine lt_of_le_of_ne (Ideal.span_mono (by simp)) fun h => zz_notMem_span ?_
    change Ideal.span {xx * yy} = Ideal.span {xx * yy, zz} at h
    rw [h]; exact Ideal.subset_span (by simp)
  · refine lt_of_le_of_ne (Ideal.span_mono (by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto))
      fun h => yy_notMem_span ?_
    change Ideal.span {xx * yy, zz} = Ideal.span {xx * yy, zz, yy} at h
    rw [h]; exact Ideal.subset_span (by simp)
  · refine lt_of_le_of_ne span3_le_jacobson fun h => xx_notMem_span ?_
    change Ideal.span {xx * yy, zz, yy} = Ring.jacobson R_50 at h
    rw [h, R_50_mem_jacobson_iff]; exact R_50_ev_xx
  · refine lt_top_iff_ne_top.mpr fun h => ?_
    change Ring.jacobson R_50 = ⊤ at h
    have : (1 : R_50) ∈ Ring.jacobson R_50 := h ▸ Submodule.mem_top
    rw [R_50_mem_jacobson_iff, map_one] at this
    exact one_ne_zero this

theorem span5_eq_top :
    Submodule.span ℝ ({1, xx, yy, zz, xx * yy} : Set R_50) = ⊤ := by
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨A, B, C, D, E, rfl⟩ := nf_all u
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end R_50

/-- **`DIM_000002` for `RING_000050`: composition length `5`.** -/
@[dart_ring_fact]
theorem R_50_length_eq : Module.length R_50 R_50 = 5 := by
  classical
  have hspan : Submodule.span ℝ ((({1, R_50.xx, R_50.yy, R_50.zz, R_50.xx * R_50.yy} : Finset R_50))
      : Set R_50) = ⊤ := by
    simpa using R_50.span5_eq_top
  have : Module.Finite ℝ R_50 := ⟨⟨_, hspan⟩⟩
  refine le_antisymm ?_ ?_
  · have h := Submodule.length_le_length_restrictScalars (R := R_50) (M := R_50) ℝ ⊤
    rw [Module.length_top, Submodule.restrictScalars_top, Module.length_top,
      Module.length_eq_finrank ℝ R_50] at h
    refine h.trans ?_
    have h5 : Module.finrank ℝ R_50 ≤ 5 := by
      rw [← finrank_top ℝ R_50, ← hspan]
      exact (finrank_span_finset_le_card _).trans Finset.card_le_five
    exact_mod_cast h5
  · have := le_length_of_strictMono (R := R_50) (M := R_50) (n := 5) _ R_50.chain_strictMono
    simpa using this

end DartLean
