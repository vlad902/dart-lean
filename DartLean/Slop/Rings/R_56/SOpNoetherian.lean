module

public import DartLean.Slop.Polynomial.NoetherianPolynomial
public import DartLean.Slop.Rings.R_56.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-! # `RING_000056` is right Noetherian

DaRT: Nicholson–Yousif, *Quasi-Frobenius Rings*, Example 8.16, p. 212 (and Theorem 8.15 /
Faith–Menal Cor. 2.3): `R = T(S, D)` is right Noetherian.

Proof.  `isNoetherianRing_op_trivSqZeroExt` reduces this to: `S` is right Noetherian and `D` is a
simple right `S`-module (`R_56.isSimpleModule_op_D`).  For the first, `S = D ⊗_F F(x)` is a
central localization of `D[x]` (`x` central): every `s ∈ S` becomes, after multiplication by a
central unit `1 ⊗ q(x)` (`q ∈ F[x]` nonzero), the image of a polynomial in `D[x]`.  Read in
`Sᵐᵒᵖ`, this says `Sᵐᵒᵖ` is a central localization of `Dᵐᵒᵖ[x]`, which is left Noetherian by the
noncommutative Hilbert basis theorem (`isNoetherianRing_polynomial`); left Noetherianity passes
to such localizations (`isNoetherianRing_of_mul_central_unit_mem_range`).
-/

namespace DartLean

universe u

open Polynomial TensorProduct MulOpposite

/-- **Left Noetherianity passes to central localizations.**  If every `t ∈ T` becomes, after
multiplying by some central unit `u`, an element of the image of a ring hom `φ : A →+* T` from a
left Noetherian ring, then `T` is left Noetherian: `J = φ(φ⁻¹ J) T` for every left ideal `J`. -/
theorem isNoetherianRing_of_mul_central_unit_mem_range {A T : Type*} [Ring A] [Ring T]
    [IsNoetherianRing A] (φ : A →+* T)
    (h : ∀ t : T, ∃ u v : T, v * u = 1 ∧ (∀ z, u * z = z * u) ∧ t * u ∈ φ.range) :
    IsNoetherianRing T := by
  classical
  refine isNoetherianRing_iff.2 ⟨fun (J : Ideal T) => ?_⟩
  have hJ : J = Ideal.map φ (Ideal.comap φ J) := by
    refine le_antisymm (fun y hy => ?_) Ideal.map_comap_le
    obtain ⟨u, v, hvu, hu, a, ha⟩ := h y
    have haJ : a ∈ Ideal.comap φ J := by
      rw [Ideal.mem_comap, ha, ← hu]
      exact Ideal.mul_mem_left J u hy
    have hm : φ a ∈ Ideal.map φ (Ideal.comap φ J) := Ideal.mem_map_of_mem φ haJ
    have hy' : y = v * φ a := by rw [ha, ← hu, ← mul_assoc, hvu, one_mul]
    rw [hy']
    exact Ideal.mul_mem_left _ v hm
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (Ideal.comap φ J) : (Ideal.comap φ J).FG)
  rw [hJ, ← hG, Ideal.map_span]
  exact ⟨G.image φ, by rw [Finset.coe_image]⟩

namespace R_56

variable (prm : R_56.Param.{u})

/-- `d ↦ d ⊗ 1`, read in the opposite rings. -/
noncomputable def inclOp : prm.Dᵐᵒᵖ →+* (S prm)ᵐᵒᵖ :=
  RingHom.op Algebra.TensorProduct.includeLeftRingHom

/-- `1 ⊗ x ∈ Sᵐᵒᵖ`. -/
noncomputable def xOp : (S prm)ᵐᵒᵖ := op ((1 : prm.D) ⊗ₜ RatFunc.X)

theorem inclOp_commute (d : prm.Dᵐᵒᵖ) : Commute (inclOp prm d) (xOp prm) := by
  change inclOp prm d * xOp prm = xOp prm * inclOp prm d
  apply unop_injective
  simp [inclOp, xOp]

/-- `Dᵐᵒᵖ[x] → Sᵐᵒᵖ`, `x ↦ 1 ⊗ x`. -/
noncomputable def polyOp : prm.Dᵐᵒᵖ[X] →+* (S prm)ᵐᵒᵖ :=
  eval₂RingHom' (inclOp prm) (xOp prm) (inclOp_commute prm)

theorem polyOp_C (d : prm.D) : polyOp prm (Polynomial.C (op d)) = op (d ⊗ₜ (1 : RatFunc prm.F)) := by
  simp [polyOp, inclOp]

theorem polyOp_map (p : prm.F[X]) :
    polyOp prm (p.map (algebraMap prm.F prm.Dᵐᵒᵖ)) =
      op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq, tmul_add]
  | monomial n c =>
    have hX : polyOp prm X = op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) X) := by
      simp [polyOp, xOp, RatFunc.algebraMap_X]
    have hC : polyOp prm (Polynomial.C (algebraMap prm.F prm.Dᵐᵒᵖ c)) =
        op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) (Polynomial.C c)) := by
      rw [MulOpposite.algebraMap_apply, polyOp_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.algebraMap_apply']
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      map_mul, map_pow, hX, hC, map_mul, map_pow]
    apply unop_injective
    simp only [unop_mul, unop_pow, unop_op]
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_comm]

/-- `1 ⊗ r` is central in `S`. -/
theorem one_tmul_mul_comm (r : RatFunc prm.F) (z : S prm) :
    ((1 : prm.D) ⊗ₜ r) * z = z * ((1 : prm.D) ⊗ₜ r) := by
  induction z using TensorProduct.inductionOn with
  | tmul d p => simp [mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

theorem exists_mul_mem_range (s : S prm) : ∃ q : prm.F[X], q ≠ 0 ∧
    op s * op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q) ∈ (polyOp prm).range := by
  induction s using TensorProduct.inductionOn with
  | tmul d r =>
    refine ⟨r.denom, RatFunc.denom_ne_zero r,
      r.num.map (algebraMap prm.F prm.Dᵐᵒᵖ) * Polynomial.C (op d), ?_⟩
    have hr : algebraMap prm.F[X] (RatFunc prm.F) r.denom * r =
        algebraMap prm.F[X] (RatFunc prm.F) r.num := by
      have h := RatFunc.num_div_denom r
      rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))] at h
      rw [h, mul_comm]
    rw [map_mul, polyOp_map, polyOp_C, ← op_mul, ← op_mul]
    congr 1
    simp [hr]
  | add x y hx hy =>
    obtain ⟨q₁, hq₁, hx⟩ := hx
    obtain ⟨q₂, hq₂, hy⟩ := hy
    refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    have hmem : ∀ q : prm.F[X],
        op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q) ∈ (polyOp prm).range :=
      fun q => ⟨_, polyOp_map prm q⟩
    have heq : op (x + y) * op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) (q₁ * q₂)) =
        op x * op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q₁) *
          op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q₂) +
        op y * op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q₂) *
          op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q₁) := by
      apply unop_injective
      simp only [unop_mul, unop_op, unop_add, map_mul]
      rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (algebraMap _ _ q₂), mul_add]
    rw [heq]
    exact add_mem (mul_mem hx (hmem q₂)) (mul_mem hy (hmem q₁))

/-- `S = D ⊗_F F(x)` is right Noetherian. -/
instance isNoetherianRing_op_S : IsNoetherianRing (S prm)ᵐᵒᵖ := by
  have : IsNoetherianRing prm.Dᵐᵒᵖ[X] := isNoetherianRing_polynomial
  refine isNoetherianRing_of_mul_central_unit_mem_range (polyOp prm) fun t => ?_
  obtain ⟨q, hq, hmem⟩ := exists_mul_mem_range prm t.unop
  have hq' : algebraMap prm.F[X] (RatFunc prm.F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  refine ⟨op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q),
    op ((1 : prm.D) ⊗ₜ (algebraMap prm.F[X] (RatFunc prm.F) q)⁻¹), ?_, fun z => ?_, hmem⟩
  · apply unop_injective
    simp [mul_inv_cancel₀ hq', Algebra.TensorProduct.one_def]
  · apply unop_injective
    simp only [unop_mul, unop_op]
    exact (one_tmul_mul_comm prm _ _).symm

end R_56

end DartLean
