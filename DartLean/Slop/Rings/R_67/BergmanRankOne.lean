module

public import DartLean.Slop.EventuallyToeplitz.SterSRegular
public import DartLean.Slop.EventuallyToeplitz.SterSSymbol

@[expose] public section

namespace DartLean

/-! # Bergman's ring `S(F, F)` over any field: rank-one generators and the symbol

For the ring `B = S(F, F)` (`= R_70sub F`, Šter's model `SterS.sub F F`) over an arbitrary field:

* `IsGen b` — `B b` is a minimal left ideal and `b B` a minimal right ideal, in elementwise form
  (`c b ≠ 0 → ∃ d, d (c b) = b` and `b c ≠ 0 → ∃ d, b c d = b`);
* every rank-one element `θ ⊗ w` is a generator (`isGen_rk`), and every element of the kernel
  `I_B` of Šter's symbol `ψ : B → F((X))` (the matrices with finitely many nonzero rows) is a
  finite sum of generators (`exists_sum_isGen`);
* elements outside `I_B` are left and right invertible modulo `I_B` (`ψ` maps onto a field).

All of it is ring-theoretic, so it is proved in the `F`-linear model `R_70sub F` and carried to
`SterS.sub F F` along `sterEquiv`. -/

universe u

namespace R_67

/-- `B b` and `b B` are minimal one-sided ideals, elementwise. -/
def IsGen {R : Type*} [Ring R] (b : R) : Prop :=
  (∀ c : R, c * b ≠ 0 → ∃ d, d * (c * b) = b) ∧ (∀ c : R, b * c ≠ 0 → ∃ d, b * c * d = b)

theorem IsGen.map {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {b : R} (hb : IsGen b) :
    IsGen (e b) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd⟩ := hb.1 (e.symm c) (fun h => hc (by
      rw [← e.apply_symm_apply c, ← map_mul, h, map_zero]))
    exact ⟨e d, by rw [← e.apply_symm_apply c, ← map_mul, ← map_mul, hd]⟩
  · obtain ⟨d, hd⟩ := hb.2 (e.symm c) (fun h => hc (by
      rw [← e.apply_symm_apply c, ← map_mul, h, map_zero]))
    exact ⟨e d, by rw [← e.apply_symm_apply c, ← map_mul, ← map_mul, hd]⟩

variable {F : Type u} [Field F]

/-- `R_70sub F` is Šter's `S(F, F)`. -/
noncomputable def sterEquiv (F : Type u) [Field F] : ↥(R_70sub F) ≃+* ↥(SterS.sub F F) where
  toFun x := ⟨SterS.endEquiv x.val, SterS.mem_sub_self_iff.2 (SterS.isToeplitzTail_endEquiv.2 x.property)⟩
  invFun x := ⟨SterS.toEnd x.val, (SterS.mem_sub_self_iff.1 x.property : SterS.IsToeplitzTail x.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem rowsVanish_smulRight (θ : V_70 F →ₗ[F] F) (w : V_70 F) :
    RowsVanish (w.support.sup id + 1) (LinearMap.smulRight θ w) := by
  classical
  intro v k hk
  have hk' : k ∉ w.support := fun hmem => by
    have hle : k ≤ w.support.sup id := Finset.le_sup (f := id) hmem
    omega
  change (θ v • w) k = 0
  rw [smul_apply, Finsupp.notMem_support_iff.mp hk', smul_zero]

/-- The rank-one element `θ ⊗ w` of `R_70sub F`. -/
noncomputable def rk (θ : V_70 F →ₗ[F] F) (w : V_70 F) : ↥(R_70sub F) :=
  ⟨LinearMap.smulRight θ w, toeplitz_70_of_rowsVanish (rowsVanish_smulRight θ w)⟩

@[simp] theorem rk_apply (θ : V_70 F →ₗ[F] F) (w v : V_70 F) :
    ((rk θ w : ↥(R_70sub F)) : E_70 F) v = θ v • w := rfl

theorem rk_val (θ : V_70 F →ₗ[F] F) (w : V_70 F) :
    ((rk θ w : ↥(R_70sub F)) : E_70 F) = LinearMap.smulRight θ w := rfl

theorem exists_coord_ne {v : V_70 F} (hv : v ≠ 0) : ∃ m, v m ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (Finsupp.ext h)

theorem isGen_rk (θ : V_70 F →ₗ[F] F) (w : V_70 F) : IsGen (rk θ w) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hcw : (c : E_70 F) w ≠ 0 := by
      intro h
      refine hc (Subtype.ext (LinearMap.ext fun v => ?_))
      change (c : E_70 F) (θ v • w) = 0
      rw [map_smul, h, smul_zero]
    obtain ⟨m, hm⟩ := exists_coord_ne hcw
    refine ⟨rk (((c : E_70 F) w m)⁻¹ • FunLike.evalLinearMap F (V_70 F) m) w, Subtype.ext (LinearMap.ext fun v => ?_)⟩
    change (rk (((c : E_70 F) w m)⁻¹ • FunLike.evalLinearMap F (V_70 F) m) w : E_70 F)
      ((c : E_70 F) (θ v • w)) = θ v • w
    rw [map_smul, rk_apply, map_smul]
    simp [FunLike.evalLinearMap_apply, inv_mul_cancel₀ hm]
  · obtain ⟨u, hu⟩ : ∃ u, θ ((c : E_70 F) u) ≠ 0 := by
      by_contra h
      push Not at h
      refine hc (Subtype.ext (LinearMap.ext fun v => ?_))
      change θ ((c : E_70 F) v) • w = 0
      rw [h v, zero_smul]
    refine ⟨rk θ ((θ ((c : E_70 F) u))⁻¹ • u), Subtype.ext (LinearMap.ext fun v => ?_)⟩
    change θ ((c : E_70 F) (θ v • (θ ((c : E_70 F) u))⁻¹ • u)) • w = θ v • w
    rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hu, mul_one]

/-- **A finite-rank matrix is the sum of its rows**, each a rank-one element. -/
theorem eq_sum_rk {x : ↥(R_70sub F)} {n : ℕ} (h : RowsVanish n (x : E_70 F)) :
    x = ∑ i ∈ Finset.range n,
      rk ((FunLike.evalLinearMap F (V_70 F) i).comp ((x : E_70 F) : V_70 F →ₗ[F] V_70 F)) (e_70 i) := by
  classical
  refine Subtype.ext ?_
  rw [show ((∑ i ∈ Finset.range n, rk ((FunLike.evalLinearMap F (V_70 F) i).comp ((x : E_70 F) :
      V_70 F →ₗ[F] V_70 F)) (e_70 i) : ↥(R_70sub F)) : E_70 F) =
      ∑ i ∈ Finset.range n, LinearMap.smulRight ((FunLike.evalLinearMap F (V_70 F) i).comp ((x : E_70 F) :
        V_70 F →ₗ[F] V_70 F)) (e_70 i) from map_sum (R_70sub F).subtype _ _]
  refine LinearMap.ext fun v => Finsupp.ext fun k => ?_
  rw [LinearMap.sum_apply, sum_apply]
  have hterm : ∀ i : ℕ,
      ((LinearMap.smulRight ((FunLike.evalLinearMap F (V_70 F) i).comp ((x : E_70 F) : V_70 F →ₗ[F] V_70 F))
        (e_70 i)) v) k = if i = k then (x : E_70 F) v k else 0 := by
    intro i
    change (((x : E_70 F) v i) • e_70 i) k = _
    rw [e_70, smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · rw [ite_eq_left hik.symm, ite_eq_left hik, hik, mul_one]
    · rw [ite_eq_right (Ne.symm hik), ite_eq_right hik, mul_zero]
  simp only [hterm, Finset.sum_ite_eq']
  by_cases hk : k < n
  · rw [ite_eq_left (Finset.mem_range.2 hk)]
  · rw [ite_eq_right (by rw [Finset.mem_range]; omega), h v k (by omega)]

/-! ### Transport to `SterS.sub F F` -/

/-- `ψ b = 0`, i.e. `b` has finitely many nonzero rows. -/
theorem symbol_eq_zero_iff' (x : ↥(SterS.sub F F)) :
    SterS.symbol F F x = 0 ↔ ∃ n, RowsVanish n ((sterEquiv F).symm x : E_70 F) :=
  SterS.symbol_eq_zero_iff x

/-- **Every element of `I_B = ker ψ` is a finite sum of generators.** -/
theorem exists_sum_isGen (x : ↥(SterS.sub F F)) (hx : SterS.symbol F F x = 0) :
    ∃ (s : Finset ℕ) (ρ : ℕ → ↥(SterS.sub F F)), (∀ i, IsGen (ρ i)) ∧ x = ∑ i ∈ s, ρ i := by
  obtain ⟨n, hn⟩ := (symbol_eq_zero_iff' x).mp hx
  set y := (sterEquiv F).symm x
  refine ⟨Finset.range n, fun i => sterEquiv F
    (rk ((FunLike.evalLinearMap F (V_70 F) i).comp ((y : E_70 F) : V_70 F →ₗ[F] V_70 F)) (e_70 i)),
    fun i => (isGen_rk _ _).map (sterEquiv F), ?_⟩
  have h := congrArg (sterEquiv F) (eq_sum_rk hn)
  rw [RingEquiv.apply_symm_apply] at h
  rw [h]
  exact map_sum (sterEquiv F).toRingHom _ _

theorem exists_left_inv (x : ↥(SterS.sub F F)) (hx : SterS.symbol F F x ≠ 0) :
    ∃ c, SterS.symbol F F (c * x - 1) = 0 := by
  obtain ⟨c, hc⟩ := SterS.symbol_surjective (A := F) (F := F) (SterS.symbol F F x)⁻¹
  exact ⟨c, by rw [map_sub, map_mul, hc, inv_mul_cancel₀ hx, map_one, sub_self]⟩

theorem exists_right_inv (x : ↥(SterS.sub F F)) (hx : SterS.symbol F F x ≠ 0) :
    ∃ c, SterS.symbol F F (x * c - 1) = 0 := by
  obtain ⟨c, hc⟩ := SterS.symbol_surjective (A := F) (F := F) (SterS.symbol F F x)⁻¹
  exact ⟨c, by rw [map_sub, map_mul, hc, mul_inv_cancel₀ hx, map_one, sub_self]⟩

end R_67

end DartLean
