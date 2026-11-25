module

public import DartLean.Slop.Injectivity.LocalINFullDual
public import DartLean.Slop.PI.KaplanskyFull
public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.Duo.DuoDualLayer
public import DartLean.Slop.PI.LayerBimoduleCount

@[expose] public section

/-! # Local semiprimary PI left IN rings: finite radical layers

Left-handed; `T_101324` applies it to `Rᵐᵒᵖ`.

* `CentralLayerCount.P_51_K`, `CentralLayerCount.finite_center` (**R2e**): the residue division
  ring of a PI ring is PI, hence finite-dimensional over its centre (Kaplansky).
* `CentralLayerCount.rho`: right multiplication makes each layer a right `K`-space
  (`LayerBimoduleCount`); `CentralLayerCount.theta_mul_left`: `θ (r m) = θ m ∘ ρ_r`.
* `CentralLayerCount.finite_layer` (**R2c–R2f**): every radical layer is finite-dimensional
  (`LayerBimoduleCount.false_of_dual` on a layer of maximal infinite rank).
* `CentralLayerCount.isArtinianRing_of_local`: a local left IN PI ring with nilpotent radical is
  left Artinian (from `finite_layer` and `SemiprimaryLayerDual.isArtinianRing_of_finite`).
-/

universe u

open Cardinal

namespace DartLean

namespace CentralLayerCount

open SemiprimaryLayerDual P51 DuoDualLayer

variable {R : Type u} [Ring R]

/-! ### Right multiplication on a layer as a right `K`-action -/

theorem mul_mem_Jp_succ_right {k : ℕ} {x j : R} (hx : x ∈ Jp R k) (hj : j ∈ Ring.jacobson R) :
    x * j ∈ Jp R (k + 1) := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, Jp, Submodule.pow_one]
    exact Ideal.mul_mem_left _ x hj
  | succ k ih =>
    rw [Jp, Ideal.IsTwoSided.pow_succ] at hx
    rw [Jp, Ideal.IsTwoSided.pow_succ]
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [mul_assoc]; exact Ideal.mul_mem_mul ha (ih hb)
    · rw [add_mul]; exact add_mem ha hb

theorem rmul_add (k : ℕ) (r s : R) : rmul k (r + s) = rmul k r + rmul k s := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [LinearMap.add_apply, rmul_mk, rmul_mk, rmul_mk, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (mul_add _ _ _)

theorem rmul_mul (k : ℕ) (r s : R) : rmul k (r * s) = rmul k s * rmul k r := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [mul_apply_eq_comp, rmul_mk, rmul_mk, rmul_mk]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _).symm

theorem rmul_one (k : ℕ) : rmul k (1 : R) = 1 := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [rmul_mk, one_apply_eq_self]
    congr 1
    exact Subtype.ext (mul_one _)

theorem rmul_eq_zero (k : ℕ) {j : R} (hj : j ∈ Ring.jacobson R) : rmul k j = 0 := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [rmul_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact mul_mem_Jp_succ_right x.property hj

/-- A quotient `R ⧸ J(R)` of a PI ring is PI. -/
theorem P_51_K (h51 : P_51 R) : P_51 (K R) := by
  obtain ⟨n, P, hc, hid⟩ := h51
  refine ⟨n, P, hc, fun r => ?_⟩
  choose r' hr' using fun i => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (r i)
  have key := evalPI_map (Ideal.Quotient.mk (Ring.jacobson R)) r' P
  simp only [hr'] at key
  rw [hid r', map_zero] at key
  exact key.symm

variable [IsLocalRing R]

variable (R) in
/-- Right multiplication on the `k`-th layer as a ring hom `R → End(L)ᵐᵒᵖ`. -/
noncomputable def rmulHom (k : ℕ) : R →+* (Module.End (K R) (Layer R k))ᵐᵒᵖ where
  toFun r := MulOpposite.op (rmul k r : Module.End (K R) (Layer R k))
  map_one' := by rw [rmul_one, MulOpposite.op_one]
  map_mul' r s := by rw [rmul_mul, MulOpposite.op_mul]
  map_zero' := by rw [rmul_eq_zero k (zero_mem _), MulOpposite.op_zero]
  map_add' r s := by rw [rmul_add, MulOpposite.op_add]

variable (R) in
/-- The right `K`-action on the `k`-th layer (right multiplication by lifts). -/
noncomputable def rho (k : ℕ) : K R →+* (Module.End (K R) (Layer R k))ᵐᵒᵖ :=
  Ideal.Quotient.lift (Ring.jacobson R) (rmulHom R k) fun _ hj => by
    change MulOpposite.op (rmul k _) = 0
    rw [rmul_eq_zero k hj, MulOpposite.op_zero]

theorem act_rho_mk (k : ℕ) (r : R) :
    LayerBimoduleCount.act (rho R k) (Ideal.Quotient.mk _ r) = rmul k r := rfl


/-- **R2e (Kaplansky).**  The residue division ring of a local PI ring is finite-dimensional
over its centre. -/
theorem finite_center (h51 : P_51 R) : Module.Finite (Subring.center (K R)) (K R) := by
  have := PICentralSimple.isCentral_center (K R)
  exact PICentralSimple.finiteDimensional_of_P_51 (Subring.center (K R)) (P_51_K h51)

/-- `θ (r m) = θ m ∘ ρ_r`. -/
theorem theta_mul_left (σ : Setting R) {k : ℕ} (m : C R k) (r : R) :
    σ.theta ⟨r * m.val, (C R k).mul_mem_left r m.property⟩ = σ.theta m ∘ₗ rmul k r := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    rw [LinearMap.comp_apply, rmul_mk, Setting.theta_apply, Setting.theta_apply, mul_assoc]

/-- The dual of a layer of rank `> 1` is generated by `θ b ∘ ρ_c` for `b` in a generating set
of `C k`. -/
theorem mem_closure_gens (σ : Setting R) (h106 : P_106.left R) (h91 : P_91.left R) {k : ℕ}
    (hk : 1 < Module.rank (K R) (Layer R k)) {B : Set R} (hBC : B ⊆ C R k)
    (hBspan : Ideal.span B = C R k) (φ : Layer R k →ₗ[K R] K R) :
    φ ∈ AddSubgroup.closure (LayerBimoduleCount.gens (rho R k)
      (Set.range fun b : B => σ.theta ⟨b.val, hBC b.property⟩)) := by
  set P := AddSubgroup.closure (LayerBimoduleCount.gens (rho R k)
      (Set.range fun b : B => σ.theta ⟨b.val, hBC b.property⟩))
  obtain ⟨⟨m, hm⟩, rfl⟩ := LocalINFullDual.Setting'.theta_surjective σ h106 h91 hk φ
  suffices ∀ c : K R, σ.theta ⟨m, hm⟩ ∘ₗ LayerBimoduleCount.act (rho R k) c ∈ P by
    simpa [Module.End.one_eq_id] using this 1
  have hm' : m ∈ Ideal.span B := hBspan ▸ hm
  induction hm' using Submodule.span_induction with
  | mem x hx =>
    intro c
    exact AddSubgroup.subset_closure ⟨_, ⟨⟨x, hx⟩, rfl⟩, c, rfl⟩
  | zero =>
    intro c
    rw [show (⟨0, hm⟩ : C R k) = 0 from rfl, σ.theta_zero, LinearMap.zero_comp]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    intro c
    have hxC : x ∈ C R k := hBspan ▸ hx
    have hyC : y ∈ C R k := hBspan ▸ hy
    rw [show (⟨x + y, hm⟩ : C R k) = ⟨x, hxC⟩ + ⟨y, hyC⟩ from rfl, σ.theta_add,
      LinearMap.add_comp]
    exact add_mem (ihx hxC c) (ihy hyC c)
  | smul r x hx ihx =>
    intro c
    have hxC : x ∈ C R k := hBspan ▸ hx
    have := theta_mul_left σ ⟨x, hxC⟩ r
    rw [show (⟨r • x, hm⟩ : C R k) = ⟨r * x, (C R k).mul_mem_left r hxC⟩ from rfl, this,
      ← act_rho_mk, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      ← LayerBimoduleCount.act_mul]
    exact ihx hxC _

/-- **R2c–R2f.**  In a local left IN PI ring with nilpotent radical every radical layer is
finite-dimensional over the residue division ring.  Otherwise take a layer of maximal rank
`κ ≥ ℵ₀`; its dual is generated by `θ b ∘ ρ_c` with `#B ≤ κ` (`exists_span_eq`, R2a),
`κ < #K` (R2b) and `K` is finite over its centre (R2e); `LayerBimoduleCount.false_of_dual`. -/
theorem finite_layer (hJ : IsNilpotent (Ring.jacobson R)) (h51 : P_51 R) (h106 : P_106.left R)
    (k : ℕ) : Module.Finite (K R) (Layer R k) := by
  classical
  have : IsSemiprimaryRing R := ⟨inferInstance, hJ⟩
  have h91 : P_91.left R := SemiprimaryINDual.P_91_left h106
  let σ := LocalINFullDual.setting hJ h106
  obtain ⟨n, hn⟩ : ∃ n, Jp R n = ⊥ := by
    obtain ⟨n, hn⟩ := hJ
    exact ⟨n, hn⟩
  by_contra hk
  have hkn : k < n := by
    by_contra h
    have : Subsingleton (Layer R k) :=
      subsingleton_Layer (le_bot_iff.mp (hn ▸ Jp_antitone (by omega)))
    exact hk inferInstance
  obtain ⟨k', -, hmax⟩ := (Finset.range n).exists_max_image
    (fun i => Module.rank (K R) (Layer R i)) ⟨k, Finset.mem_range.mpr hkn⟩
  set κ := Module.rank (K R) (Layer R k') with hκdef
  have hL : ∀ i, Module.rank (K R) (Layer R i) ≤ κ := by
    intro i
    by_cases hi : i < n
    · exact hmax i (Finset.mem_range.mpr hi)
    · rw [rank_Layer_eq_zero (le_bot_iff.mp (hn ▸ Jp_antitone (by omega)))]
      exact zero_le
  have hκ : ℵ₀ ≤ κ := by
    refine le_trans ?_ (hL k)
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    exact hk
  have hK := LocalINFullDual.Setting'.lt_mk_K σ h106 h91 hn hκ hL hκdef.symm
  obtain ⟨B, hBC, hBcard, hBspan⟩ := exists_span_eq hn hκ hL (C R k')
  have := finite_center h51
  exact LayerBimoduleCount.false_of_dual (rho R k')
    (mem_closure_gens σ h106 h91 ((one_lt_aleph0).trans_le hκ) hBC hBspan) hκ
    (mk_range_le.trans hBcard) hK

/-- A local left IN PI ring with nilpotent radical is left Artinian. -/
theorem isArtinianRing_of_local (hJ : IsNilpotent (Ring.jacobson R)) (h51 : P_51 R)
    (h106 : P_106.left R) : IsArtinianRing R := by
  obtain ⟨n, hn⟩ : ∃ n, Jp R n = ⊥ := by
    obtain ⟨n, hn⟩ := hJ
    exact ⟨n, hn⟩
  exact isArtinianRing_of_finite hn (finite_layer hJ h51 h106)

end CentralLayerCount

end DartLean
