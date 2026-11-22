module

public import DartLean.Slop.Rings.R_58.AntiAutDiag
public import DartLean.Slop.Rings.R_58.AntiAutBasics
public import DartLean.Slop.Modules.SpeckerSlender
public import DartLean.Slop.Rings.R_58.IndexZeroTorsion

@[expose] public section

namespace DartLean

/-! # Index zero for units and idempotent corners commuting with `d` in `R_58`

Fix a ring isomorphism `σ : R_58 ≃+* R_58ᵐᵒᵖ`, `s = unop ∘ σ`, and `d := s d₀` where
`d₀ = mk diag(0,1,2,…)`.

* `indQ_eq_zero_of_commute`: every unit of `R_58` commuting with `d` has index `0`.
  `s⁻¹` of such a unit commutes with `d₀`, hence is `mk (diag a)` for some `a : ℕ → ℚˣ`
  (`hasFiniteRange_sub_diag`); `a ↦ indQ (s (mk (diag a)))` is an additive map
  `(ℕ → ℚˣ) → ℤ` killing finitely supported sequences, hence zero by Specker's lemma.
* `isFred_index_eq_zero`: for an idempotent `b` commuting with `d` and `p ≠ 0`,
  `p(d) b + (1 − b)` is a unit commuting with `d`, so every lift has index `0`.
* **Corner lemma** (`index_aeval_corner_eq_zero`): if `D` lifts `d`, `V = Z ⊕ Y` with `Y`
  exactly `D`-invariant, and the projection onto `Z` along `Y` commutes with `D` modulo finite
  rank, then `index p(BDB|_Z) = 0` for every `p ≠ 0`. -/

namespace R_58

open LinearMap Submodule Module R_58

attribute [local instance] algebraQ

local notation "V" => (ℕ →₀ ℚ)

/-! ### Diagonal units -/

/-- The unit `mk (diag a)` of `R_58`, for `a : ℕ → ℚˣ`. -/
noncomputable def unitDiag (a : ℕ → ℚˣ) : R_58ˣ where
  val := R_58.mk (diag fun i => (a i : ℚ))
  inv := R_58.mk (diag fun i => ((a i)⁻¹ : ℚˣ))
  val_inv := by
    rw [← map_mul, ← map_mul, ← map_one R_58.mk, ← map_one diag]
    congr 2
    funext i
    simp
  inv_val := by
    rw [← map_mul, ← map_mul, ← map_one R_58.mk, ← map_one diag]
    congr 2
    funext i
    simp

theorem val_unitDiag (a : ℕ → ℚˣ) :
    (unitDiag a : R_58) = R_58.mk (diag fun i => (a i : ℚ)) := rfl

theorem unitDiag_mul (a b : ℕ → ℚˣ) : unitDiag (a * b) = unitDiag a * unitDiag b := by
  refine Units.ext ?_
  rw [Units.val_mul, val_unitDiag, val_unitDiag, val_unitDiag, ← map_mul, ← map_mul]
  congr 2

theorem unitDiag_eq_one {a : ℕ → ℚˣ} (h : {i | a i ≠ 1}.Finite) : unitDiag a = 1 := by
  refine Units.ext ?_
  rw [val_unitDiag, Units.val_one, ← map_one R_58.mk, ← map_one diag]
  refine mk_diag_eq_mk_diag (h.subset fun i hi h1 => hi ?_)
  rw [h1, Units.val_one, Pi.one_apply]

/-! ### Units commuting with `d` -/

variable (σ : R_58 ≃+* R_58ᵐᵒᵖ)

/-- `d = s d₀`, the image of `diag(0,1,2,…)` under the anti-automorphism. -/
noncomputable def d : R_58 := s σ d₀

/-- `a ↦ ind (s (mk (diag a)))`, an additive map `(ℕ → ℚˣ) → ℤ`. -/
noncomputable def psi : (ℕ → Additive ℚˣ) →+ ℤ where
  toFun a := indQ (sU σ (unitDiag fun i => (a i).toMul))
  map_zero' := by
    rw [unitDiag_eq_one (by simp), sU_one, indQ_one]
  map_add' a b := by
    have : (fun i => ((a + b) i).toMul) = (fun i => (a i).toMul) * fun i => (b i).toMul :=
      rfl
    change indQ (sU σ (unitDiag fun i => ((a + b) i).toMul)) = _
    rw [this, unitDiag_mul, sU_mul, indQ_mul, add_comm]

theorem psi_apply (a : ℕ → Additive ℚˣ) :
    psi σ a = indQ (sU σ (unitDiag fun i => (a i).toMul)) := rfl

theorem psi_eq_zero : psi σ = 0 := by
  refine Specker.eq_zero _ fun n g => ?_
  rw [psi_apply, unitDiag_eq_one, sU_one, indQ_one]
  refine (Set.finite_singleton n).subset fun i hi => ?_
  by_contra hin
  exact hi (by rw [Pi.single_eq_of_ne hin]; rfl)

/-- Every unit of `R_58` commuting with `d = s d₀` has index `0`. -/
theorem indQ_eq_zero_of_commute (c : R_58ˣ) (hc : Commute (c : R_58) (d σ)) : indQ c = 0 := by
  have hu : IsUnit (sInv σ (c : R_58)) := isUnit_sInv σ c.isUnit
  have hcomm : Commute (sInv σ (c : R_58)) d₀ := by
    rw [← commute_s_iff σ, s_sInv]
    exact hc
  obtain ⟨a, ha⟩ := exists_diag_units_of_commute hu hcomm
  have hce : c = sU σ (unitDiag a) := by
    refine Units.ext ?_
    rw [val_sU, val_unitDiag, ← ha, s_sInv]
  have := congrArg (fun φ : (ℕ → Additive ℚˣ) →+ ℤ => φ fun i => Additive.ofMul (a i))
    (psi_eq_zero σ)
  simpa [psi, ← hce] using this

/-! ### Idempotent corners -/

theorem commute_aeval {R : Type*} [Ring R] [Algebra ℚ R] {b x : R} (h : Commute b x)
    (p : Polynomial ℚ) : Commute b (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right a b).mul_right (h.pow_right n)

/-- `(v b + (1 − b)) (w b + (1 − b)) = v w b + (1 − b)` for an idempotent `b` commuting with `w`. -/
theorem corner_mul {R : Type*} [Ring R] {b : R} (hb : IsIdempotentElem b) (v w : R)
    (hw : Commute w b) : (v * b + (1 - b)) * (w * b + (1 - b)) = v * w * b + (1 - b) := by
  have hb' : b * b = b := hb.eq
  have hb1 : b * (1 - b) = 0 := by rw [mul_sub, mul_one, hb', sub_self]
  have hb2 : (1 - b) * b = 0 := by rw [sub_mul, one_mul, hb', sub_self]
  have hb3 : (1 - b) * (1 - b) = 1 - b := by rw [sub_mul (1 : R), one_mul, hb1, sub_zero]
  have e1 : v * b * (w * b) = v * w * b := by
    rw [mul_assoc, ← mul_assoc b, ← hw.eq, mul_assoc, hb', ← mul_assoc]
  have e2 : v * b * (1 - b) = 0 := by rw [mul_assoc, hb1, mul_zero]
  have e3 : (1 - b) * (w * b) = 0 := by
    rw [← mul_assoc, ((Commute.one_right w).sub_right hw).symm.eq, mul_assoc, hb2, mul_zero]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, hb3, add_zero, zero_add]

/-- `p(d)` is a unit for every `p ≠ 0`. -/
theorem isUnit_aeval_d {p : Polynomial ℚ} (hp : p ≠ 0) : IsUnit (Polynomial.aeval (d σ) p) := by
  rw [d, ← s_aeval]
  obtain ⟨u, hu⟩ := isUnit_aeval_d₀ hp
  exact ⟨sU σ u, by rw [val_sU, hu]⟩

/-- For an idempotent `b` commuting with `d` and `p ≠ 0`, every lift `X` of
`p(d) b + (1 − b)` is Fredholm of index `0`. -/
theorem isFred_index_eq_zero {b : R_58} (hb : IsIdempotentElem b) (hbd : Commute b (d σ))
    {p : Polynomial ℚ} (hp : p ≠ 0) {X : Module.End ℚ V}
    (hX : R_58.mk X = Polynomial.aeval (d σ) p * b + (1 - b)) :
    IsFred X ∧ X.index = 0 := by
  obtain ⟨w, hw⟩ := isUnit_aeval_d σ hp
  have hwb : Commute (w : R_58) b := by rw [hw]; exact (commute_aeval hbd p).symm
  have hwb' : Commute (↑w⁻¹ : R_58) b := hwb.units_inv_left
  set c : R_58ˣ := ⟨w * b + (1 - b), ↑w⁻¹ * b + (1 - b),
    by rw [corner_mul hb _ _ hwb', Units.mul_inv, one_mul, add_sub_cancel],
    by rw [corner_mul hb _ _ hwb, Units.inv_mul, one_mul, add_sub_cancel]⟩ with hc
  have hcX : R_58.mk X = c := by rw [hX, ← hw]
  have hwd : Commute (w : R_58) (d σ) := by
    rw [hw]; exact (commute_aeval (Commute.refl (d σ)) p).symm
  have hcd : Commute (c : R_58) (d σ) := by
    change Commute ((w : R_58) * b + (1 - b)) (d σ)
    exact (hwd.mul_left hbd).add_left ((Commute.one_left _).sub_left hbd)
  refine ⟨isFred_of_isUnit (by rw [hcX]; exact c.isUnit), ?_⟩
  rw [← indQ_eq c hcX]
  exact indQ_eq_zero_of_commute σ c hcd

/-! ### The corner lemma -/

theorem mk_aeval (D : Module.End ℚ V) (p : Polynomial ℚ) :
    R_58.mk (Polynomial.aeval D p) = Polynomial.aeval (R_58.mk D) p := by
  rw [← mkₐ_apply, ← mkₐ_apply, Polynomial.aeval_algHom_apply]

/-- **Corner lemma.** Let `D` lift `d`, `V = Z ⊕ Y` with `Y` exactly `D`-invariant, and suppose the
projection onto `Z` along `Y` commutes with `D` modulo finite rank.  Then for every `p ≠ 0`, the
compression `p(BDB|_Z)` has index `0` (and is Fredholm). -/
theorem index_aeval_corner_eq_zero {D : Module.End ℚ V} (hD : R_58.mk D = d σ)
    {Y Z : Submodule ℚ V} (h : IsCompl Z Y) (hY : ∀ y ∈ Y, D y ∈ Y)
    (hB : Commute (R_58.mk (Z.projection Y h)) (d σ)) {p : Polynomial ℚ} (hp : p ≠ 0) :
    (Polynomial.aeval (R_58.corner h D) p).index = 0 := by
  rw [← R_58.index_corner h hY p]
  set B := Z.projection Y h
  have hBi : IsIdempotentElem (R_58.mk B) := by
    change R_58.mk B * R_58.mk B = R_58.mk B
    rw [← map_mul]
    exact congrArg R_58.mk (isIdempotentElem_projection h).eq
  refine (isFred_index_eq_zero σ hBi hB hp ?_).2
  have hcomm : Commute (R_58.mk B) (Polynomial.aeval (d σ) p) := commute_aeval hB p
  rw [map_add, map_mul, map_mul, map_sub, map_one, mk_aeval, hD]
  congr 1
  rw [hcomm.eq, mul_assoc, hBi.eq]

/-- **Any lift of `d = s d₀` satisfies the hypotheses of Steps A and B.** -/
theorem hyp_of_lift {D : Module.End ℚ V} (hD : R_58.mk D = d σ) : R_58.Hyp D := by
  have hX : ∀ p : Polynomial ℚ, p ≠ 0 → IsFred (Polynomial.aeval D p) ∧
      (Polynomial.aeval D p).index = 0 := fun p hp =>
    isFred_index_eq_zero σ (b := 1) IsIdempotentElem.one (Commute.one_left _) hp
      (by rw [mk_aeval, hD, mul_one, sub_self, add_zero])
  refine ⟨fun p hp => (hX p hp).1.ker, fun p hp => (hX p hp).1.coker, fun p hp => (hX p hp).2,
    fun Z Y h hY hc p hp => index_aeval_corner_eq_zero σ hD h hY ?_ hp⟩
  rw [← hD]
  change R_58.mk _ * R_58.mk _ = R_58.mk _ * R_58.mk _
  rw [← map_mul, ← map_mul]
  exact mk_eq_mk_iff.mpr hc

end R_58

end DartLean
