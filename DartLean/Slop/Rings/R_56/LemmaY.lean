module

public import DartLean.Slop.Rings.R_56.SOpNoetherian
public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.RingTheory.LaurentSeries
public import DartLean.Slop.Rings.R_56.Basic

@[expose] public section

/-! # An element of `C_D(a)` outside `Δ₀`

For the Faith–Menal ring `R_56 = T(S, D)` with `S = D ⊗_F F(x)` and `γ : S → C_D(a)`:

`R_56.exists_lemmaY`. There is `y ∈ C_D(a)` with `γ(t) y ≠ γ(s)` for all
`s, t ∈ S`, `t ≠ 0`; i.e. `y ∉ Δ₀ = {γ(t)⁻¹ γ(s)}`.

Proof.
1. *Square root.* The HNN extension (`DartLean.exists_hnn`) of `D` along `F(a) → D`, `a ↦ a²`,
   has a stable letter `t` with `a t = t a²`, so `(t a t⁻¹)² = a`. By existential closure `D`
   itself contains `y` with `y² = a`; then `y` commutes with `a`.
2. *Parity.* `S` embeds (it is simple) in the Laurent series ring `D((x))` via
   `Φ = (d ↦ d) ⊗ (F(x) ↪ F((x)) → D((x)))`; `deg s = ord_x Φ(s)` is additive on nonzero
   elements, and `deg (1 ⊗ x) = 1`. If `γ(t) y = γ(s)`, the right Ore condition in the right
   Noetherian domain `S` (Goldie, `GoldieQuotient.exists_ore_of_isNoetherianRing` on `Sᵐᵒᵖ`)
   gives `y γ(u) = γ(v)`, then `v u' = u v'` and `v v' = x u u'`, whence
   `2 (deg v - deg u) = 1`, which is impossible.

-/

namespace DartLean

universe u

namespace R_56

open TensorProduct MulOpposite Polynomial
open scoped RatFunc

variable (prm : R_56.Param.{u})

/-! ### The right action commutes with left multiplication by `C_D(a)` -/

theorem op_smul_mul_of_mem_C (s : S prm) {x : prm.D} (hx : x ∈ C prm) (w : prm.D) :
    op s • (x * w) = x * (op s • w) := by
  induction s using TensorProduct.inductionOn with
  | tmul d p =>
    rw [op_tmul_smul, op_tmul_smul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      (Subalgebra.mem_centralizer_iff _).mp (β prm p).property x hx]
  | add s₁ s₂ h₁ h₂ => rw [op_add, add_smul, add_smul, h₁, h₂, mul_add]

theorem γ_mem_C (s : S prm) : γ prm s ∈ C prm := (γC prm s).property

/-! ### A square root of `a` -/

/-- `F[X] → K`, `X ↦ a²`. -/
noncomputable def polyK2 : prm.F[X] →ₐ[prm.F] K prm := aeval ((⟨prm.a, a_mem_K prm⟩ : K prm) ^ 2)

theorem coe_polyK2 (p : prm.F[X]) : (polyK2 prm p : prm.D) = aeval (prm.a ^ 2) p := by
  change (K prm).val (aeval _ p) = _
  rw [← Polynomial.aeval_algHom_apply]
  rfl

theorem isUnit_polyK2 (y : nonZeroDivisors prm.F[X]) : IsUnit (polyK2 prm y) := by
  apply isUnit_K
  rw [coe_polyK2]
  intro h
  exact nonZeroDivisors.coe_ne_zero y
    ((transcendental_iff.mp (prm.transcendental.pow two_pos)) _ h)

/-- `F(x) → K`, `x ↦ a²`. -/
noncomputable def β2 : RatFunc prm.F →ₐ[prm.F] K prm :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors prm.F[X]) (f := polyK2 prm) (isUnit_polyK2 prm)

theorem β2_X : (β2 prm RatFunc.X : prm.D) = prm.a ^ 2 := by
  rw [← RatFunc.algebraMap_X, β2, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change (polyK2 prm X : prm.D) = _
  rw [coe_polyK2, aeval_X]

/-- `a` has a square root in `D` (HNN extension + existential closure). -/
theorem exists_mul_self_eq_a : ∃ y : prm.D, y * y = prm.a := by
  obtain ⟨E, _, _, e, t, ht, hrel⟩ :=
    exists_hnn ((K prm).val.comp (β prm)) ((K prm).val.comp (β2 prm))
  have h : e prm.a * t = t * (e prm.a * e prm.a) := by
    have := hrel RatFunc.X
    simp only [AlgHom.comp_apply, Subalgebra.coe_val] at this
    rwa [β_X, β2_X, pow_two, map_mul] at this
  let p : FreeAlgebra prm.F (prm.D ⊕ Fin 1) :=
    FreeAlgebra.ι prm.F (Sum.inr 0) * FreeAlgebra.ι prm.F (Sum.inr 0) -
      FreeAlgebra.ι prm.F (Sum.inl prm.a)
  obtain ⟨y, hy⟩ := prm.existentiallyClosed 1 {p} ⟨E, inferInstance, inferInstance, e,
    fun _ => t * e prm.a * t⁻¹, by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      simp only [p, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
      rw [sub_eq_zero]
      calc t * e prm.a * t⁻¹ * (t * e prm.a * t⁻¹) = t * (e prm.a * e prm.a) * t⁻¹ := by
            simp only [mul_assoc, inv_mul_cancel_left₀ ht]
        _ = e prm.a := by rw [← h, mul_inv_cancel_right₀ ht]⟩
  refine ⟨y 0, ?_⟩
  have := hy p (Finset.mem_singleton_self _)
  simpa [p, sub_eq_zero] using this

/-! ### The `x`-adic order on `S` -/

/-- Coefficientwise `F → D` on Laurent series. -/
noncomputable def lmapD : LaurentSeries prm.F →+* HahnSeries ℤ prm.D where
  toFun x := x.map (algebraMap prm.F prm.D)
  map_one' := HahnSeries.map_one (algebraMap prm.F prm.D : prm.F →*₀ prm.D)
  map_mul' x y := HahnSeries.map_mul (algebraMap prm.F prm.D).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := HahnSeries.map_add (algebraMap prm.F prm.D).toAddMonoidHom

/-- `D → D((x))`, constants. -/
noncomputable def ΦD : prm.D →ₐ[prm.F] HahnSeries ℤ prm.D :=
  { (HahnSeries.C : prm.D →+* HahnSeries ℤ prm.D) with commutes' := fun _ => rfl }

/-- `F(x) → F((x)) → D((x))`. -/
noncomputable def ΦR : RatFunc prm.F →ₐ[prm.F] HahnSeries ℤ prm.D :=
  { (lmapD prm).comp (algebraMap (RatFunc prm.F) (LaurentSeries prm.F)) with
    commutes' := fun r => by
      change lmapD prm (algebraMap (RatFunc prm.F) (LaurentSeries prm.F)
        (algebraMap prm.F (RatFunc prm.F) r)) = _
      rw [IsScalarTower.algebraMap_apply prm.F prm.F[X] (RatFunc prm.F),
        ← IsScalarTower.algebraMap_apply]
      simp only [lmapD, HahnSeries.algebraMap_apply, algebraMap_eq, algebraMap_hahnSeries_apply,
        coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      exact HahnSeries.map_single (algebraMap prm.F prm.D : ZeroHom prm.F prm.D) }

theorem ΦR_coeff (p : RatFunc prm.F) (g : ℤ) :
    ∃ c : prm.F, (ΦR prm p).coeff g = algebraMap prm.F prm.D c :=
  ⟨_, rfl⟩

/-- `Φ : S → D((x))`. -/
noncomputable def Φ : S prm →ₐ[prm.F] HahnSeries ℤ prm.D :=
  Algebra.TensorProduct.lift (ΦD prm) (ΦR prm) fun d p => by
    ext g
    obtain ⟨c, hc⟩ := ΦR_coeff prm p g
    change (HahnSeries.C d * ΦR prm p).coeff g = (ΦR prm p * HahnSeries.C d).coeff g
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
      HahnSeries.coeff_smul, hc, smul_eq_mul, Algebra.commutes]

theorem Φ_injective : Function.Injective (Φ prm) := (Φ prm).toRingHom.injective

/-- `x = 1 ⊗ X ∈ S`. -/
noncomputable def xS : S prm := (1 : prm.D) ⊗ₜ RatFunc.X

theorem γ_xS : γ prm (xS prm) = prm.a := by
  rw [xS, γ_tmul, map_one, OneMemClass.coe_one, one_mul, β_X]

theorem Φ_xS : Φ prm (xS prm) = HahnSeries.single 1 1 := by
  change ΦD prm 1 * ΦR prm RatFunc.X = _
  rw [map_one, one_mul]
  change lmapD prm (algebraMap (RatFunc prm.F) (LaurentSeries prm.F) RatFunc.X) = _
  rw [show algebraMap (RatFunc prm.F) (LaurentSeries prm.F) RatFunc.X = HahnSeries.single 1 1
    from RatFunc.coe_X]
  exact (HahnSeries.map_single (algebraMap prm.F prm.D : ZeroHom prm.F prm.D)).trans (by simp)

/-- The `x`-adic degree on `S`. -/
noncomputable def deg (s : S prm) : ℤ := (Φ prm s).order

theorem deg_mul {s t : S prm} (hs : s ≠ 0) (ht : t ≠ 0) :
    deg prm (s * t) = deg prm s + deg prm t := by
  have h0 : ∀ r : S prm, r ≠ 0 → Φ prm r ≠ 0 := fun r hr h =>
    hr (Φ_injective prm (h.trans (map_zero _).symm))
  rw [deg, map_mul, HahnSeries.order_mul (h0 s hs) (h0 t ht)]
  rfl

theorem deg_xS : deg prm (xS prm) = 1 := by
  rw [deg, Φ_xS, HahnSeries.order_single one_ne_zero]

/-! ### The right Ore condition -/

theorem exists_right_ore (s : S prm) {t : S prm} (ht : t ≠ 0) :
    ∃ u v : S prm, u ≠ 0 ∧ s * u = t * v := by
  have hsemi : ∀ c : (S prm)ᵐᵒᵖ, (∀ r : (S prm)ᵐᵒᵖ, c * r * c = 0) → c = 0 := fun c h =>
    mul_self_eq_zero.mp (by simpa using h 1)
  have htop : op t ∈ nonZeroDivisors (S prm)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => ht (op_injective (h.trans op_zero.symm)))
  obtain ⟨⟨u, hu⟩, v, huv⟩ :=
    GoldieQuotient.exists_ore_of_isNoetherianRing hsemi (op s) ⟨op t, htop⟩
  refine ⟨unop u, unop v, ?_, ?_⟩
  · exact fun h => nonZeroDivisors.ne_zero hu (unop_injective (h.trans unop_zero.symm))
  · simpa using congrArg unop huv

/-! ### An element outside `Δ₀` -/

/-- There is `y ∈ C_D(a)` outside `Δ₀ = {γ(t)⁻¹ γ(s) | t ≠ 0}`. -/
theorem exists_lemmaY : ∃ y : prm.D, y * prm.a = prm.a * y ∧
    ∀ s t : S prm, t ≠ 0 → γ prm t * y ≠ γ prm s := by
  obtain ⟨y, hy⟩ := exists_mul_self_eq_a prm
  refine ⟨y, by rw [← hy, mul_assoc], ?_⟩
  intro s t ht hts
  have hγ : ∀ r : S prm, r ≠ 0 → γ prm r ≠ 0 := fun r hr h =>
    hr (γ_injective prm (h.trans (map_zero _).symm))
  have ha0 : prm.a ≠ 0 := fun h => prm.transcendental (h ▸ isAlgebraic_zero)
  have hy0 : y ≠ 0 := by rintro rfl; exact ha0 (by rw [← hy, zero_mul])
  -- `y γ(u) = γ(v)`
  obtain ⟨u, v, hu, hsuv⟩ := exists_right_ore prm s ht
  have hyuv : y * γ prm u = γ prm v := by
    apply mul_left_cancel₀ (hγ t ht)
    rw [← mul_assoc, hts, ← map_mul, hsuv, map_mul]
  have hv : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hyuv
    exact mul_ne_zero hy0 (hγ u hu) hyuv
  -- `v u' = u v'`
  obtain ⟨u', v', hu', hvuv⟩ := exists_right_ore prm v hu
  have hkey : v * v' = xS prm * u * u' := by
    apply γ_injective prm
    rw [map_mul, map_mul, map_mul, γ_xS, ← hyuv, mul_assoc, ← map_mul, ← hvuv, map_mul,
      ← hyuv, ← mul_assoc, ← mul_assoc, hy]
  have hxS : xS prm ≠ 0 := fun h => ha0 (by rw [← γ_xS, h, map_zero])
  have hv' : v' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hkey
    exact mul_ne_zero (mul_ne_zero hxS hu) hu' hkey.symm
  have e1 := congrArg (deg prm) hkey
  have e2 := congrArg (deg prm) hvuv
  rw [deg_mul prm hv hv', deg_mul prm (mul_ne_zero hxS hu) hu', deg_mul prm hxS hu,
    deg_xS] at e1
  rw [deg_mul prm hv hu', deg_mul prm hu hv'] at e2
  omega

end R_56

end DartLean
