module

public import DartLean.Slop.Matrix.MatrixFinTwo
public import DartLean.Slop.Rings.R_118.WitnessAlpha
public import DartLean.Slop.OreExtension.OrePolynomial

@[expose] public section

namespace DartLean.R_118.Witness

open DartLean.FreeField

universe u

/-! # Cohn's witness for `R_118.Param`, part 2: extending `δ`

Extending `δ` (Step 0): the homomorphism
`Δ : k⟨X⟩ → M₂(K)`, `x_{ij} ↦ [[α x_{ij}, x_{i,j+1}], [0, x_{ij}]]`, inverts every full matrix
(block-triangular with invertible diagonal blocks `α(A)` and `A`), so extends to `K` by B1; its
`(0,1)` corner is an `α̃`-derivation `δ̃` extending Cohn's `δ`.  `α̃δ̃ = δ̃α̃` because the
set where they agree is a division subring containing `ι(k⟨X⟩)` (B4).

Stated for any `ι` satisfying B1 (`IsUniversalFieldOfFractions`), which is proved in
`DartLean/Slop/FreeField/UniversalField.lean`.
-/

variable {k : Type u} [Field k] {K : Type u} [DivisionRing K] {ι : FA k →+* K}
variable (hK : IsUniversalFieldOfFractions K ι)
include hK

/-! ### Auxiliary lemmas -/

omit [Field k] [DivisionRing K] hK in
/-- A `σ`-derivation of a division ring on an inverse. -/
theorem OreDerivation_map_inv {D : Type*} [DivisionRing D] {σ : D →+* D} (δ : OreDerivation D σ)
    (a : D) : δ a⁻¹ = -(σ a⁻¹ * δ a * a⁻¹) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := δ.leibniz a a⁻¹
  rw [mul_inv_cancel₀ ha, OreDerivation.map_one] at h
  have hσ : σ a⁻¹ * σ a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  calc δ a⁻¹ = σ a⁻¹ * (σ a * δ a⁻¹) := by rw [← mul_assoc, hσ, one_mul]
    _ = σ a⁻¹ * (-(δ a * a⁻¹)) := by rw [eq_neg_of_add_eq_zero_left h.symm]
    _ = _ := by noncomm_ring

/-! ### `K` as a `k`-algebra and the homomorphism `Δ` -/

/-- `K` is a `k`-algebra via `ι` (the image of a scalar is central in `K`).  Local, not an
instance. -/
noncomputable abbrev algK : Algebra k K :=
  RingHom.toAlgebra' (ι.comp (algebraMap k (FA k)))
    (fun c a => (hK.commute_of_forall_commute (fun s => Algebra.commutes c s) a).eq)

omit hK in
/-- The generator images of `Δ`. -/
noncomputable def DeltaGen (p : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) K :=
  !![ι (x k (p.1 + 1, p.2)), ι (x k (p.1, p.2 + 1)); 0, ι (x k p)]

/-- `Δ : k⟨X⟩ → M₂(K)`, `x_p ↦ [[α x_p, δ x_p], [0, x_p]]`. -/
noncomputable def DeltaMat : FA k →+* Matrix (Fin 2) (Fin 2) K :=
  letI := algK hK
  (FreeAlgebra.lift k (DeltaGen (ι := ι))).toRingHom

theorem DeltaMat_x (p : ℕ × ℕ) : DeltaMat hK (x k p) = DeltaGen (ι := ι) p := by
  let _ := algK hK
  simp [DeltaMat]

theorem DeltaMat_algebraMap (c : k) :
    DeltaMat hK (algebraMap k (FA k) c) = Matrix.diagonal fun _ => ι (algebraMap k (FA k) c) := by
  let _ := algK hK
  change (FreeAlgebra.lift k (DeltaGen (ι := ι))) (algebraMap k (FA k) c) = _
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  rfl

theorem DeltaMat_entries (r : FA k) :
    DeltaMat hK r 1 0 = 0 ∧ DeltaMat hK r 0 0 = ι (alpha k r) ∧ DeltaMat hK r 1 1 = ι r := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    rw [DeltaMat_algebraMap, AlgHom.commutes]
    simp
  | grade1 p =>
    rw [DeltaMat_x]
    change DeltaGen p 1 0 = 0 ∧ DeltaGen p 0 0 = ι (alpha k (x k p)) ∧ DeltaGen p 1 1 = ι (x k p)
    rw [alpha_x]
    simp [DeltaGen]
  | mul a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    rw [map_mul, map_mul, map_mul, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, map_mul,
      and_self]
  | add a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    simp only [map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3, add_zero, and_self]

/-- `Δ` inverts every full matrix. -/
theorem DeltaMat_fullInverting : IsFullInverting (DeltaMat hK) := by
  intro n A hA
  rw [← isUnit_map_iff (blockSwap K n)]
  apply isUnit_of_upper_triangular
  · ext a b
    exact (DeltaMat_entries hK (A a b)).1
  · have : blockSwap K n (A.map (DeltaMat hK)) 0 0 =
        A.map (ι.comp (alpha k : FA k →+* FA k)) := by
      ext a b
      exact (DeltaMat_entries hK (A a b)).2.1
    rw [this]
    exact hK.fullInverting.comp_of_isHonest (alpha_isHonest k) n A hA
  · have : blockSwap K n (A.map (DeltaMat hK)) 1 1 = A.map ι := by
      ext a b
      exact (DeltaMat_entries hK (A a b)).2.2
    rw [this]
    exact hK.fullInverting n A hA

/-- The extension `K → M₂(K)` of `Δ`. -/
noncomputable def DeltaK : K →+* Matrix (Fin 2) (Fin 2) K :=
  Classical.choose (hK.exists_lift _ (DeltaMat hK) (DeltaMat_fullInverting hK))

theorem DeltaK_ι (r : FA k) : DeltaK hK (ι r) = DeltaMat hK r :=
  RingHom.congr_fun (Classical.choose_spec
    (hK.exists_lift _ (DeltaMat hK) (DeltaMat_fullInverting hK))) r

/-- The set where `DeltaK` has the expected diagonal shape, as a division subring. -/
def DeltaKGood : Subfield K where
  carrier := {a | DeltaK hK a 1 0 = 0 ∧ DeltaK hK a 0 0 = alphaK hK a ∧ DeltaK hK a 1 1 = a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3,
      add_zero, and_self]
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, map_mul]
    rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, and_self]
  neg_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, map_neg, Matrix.neg_apply, ha1, ha2, ha3, neg_zero, and_self]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hαa : alphaK hK a ≠ 0 := map_ne_zero _ |>.mpr ha
    have e1 : DeltaK hK a⁻¹ * DeltaK hK a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    have e2 : DeltaK hK a * DeltaK hK a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have f10 := congr_fun (congr_fun e1 1) 0
    have f11 := congr_fun (congr_fun e2 1) 1
    have f00 := congr_fun (congr_fun e2 0) 0
    simp only [mul_apply_fin_two, ha1, ha2, ha3, mul_zero, add_zero, zero_mul, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at f10 f11 f00
    have h10 : DeltaK hK a⁻¹ 1 0 = 0 := (mul_eq_zero.mp f10).resolve_right hαa
    rw [h10, mul_zero, add_zero] at f00
    refine ⟨h10, ?_, ?_⟩
    · rw [map_inv₀ (alphaK hK)]
      exact (eq_inv_of_mul_eq_one_right f00)
    · exact (eq_inv_of_mul_eq_one_right f11)

theorem DeltaK_entries (a : K) :
    DeltaK hK a 1 0 = 0 ∧ DeltaK hK a 0 0 = alphaK hK a ∧ DeltaK hK a 1 1 = a := by
  have hmem : a ∈ DeltaKGood hK := by
    refine hK.mem_of_forall (fun r => ?_) a
    change DeltaK hK (ι r) 1 0 = 0 ∧ DeltaK hK (ι r) 0 0 = alphaK hK (ι r) ∧
      DeltaK hK (ι r) 1 1 = ι r
    rw [DeltaK_ι, alphaK_ι]
    exact DeltaMat_entries hK r
  exact hmem

/-- Cohn's `δ`, extended to an `α̃`-derivation of `K`. -/
noncomputable def deltaK : OreDerivation K (alphaK hK) where
  toFun a := DeltaK hK a 0 1
  map_add' a b := by simp
  leibniz' a b := by
    rw [map_mul, mul_apply_fin_two, (DeltaK_entries hK a).2.1, (DeltaK_entries hK b).2.2]

theorem deltaK_apply (a : K) : deltaK hK a = DeltaK hK a 0 1 := rfl

theorem deltaK_ι (r : FA k) : deltaK hK (ι r) = DeltaMat hK r 0 1 := by
  rw [deltaK_apply, DeltaK_ι]

theorem deltaK_ι_x (p : ℕ × ℕ) : deltaK hK (ι (x k p)) = ι (x k (p.1, p.2 + 1)) := by
  rw [deltaK_ι, DeltaMat_x]
  simp [DeltaGen]

theorem deltaK_ι_algebraMap (c : k) : deltaK hK (ι (algebraMap k (FA k) c)) = 0 := by
  rw [deltaK_ι, DeltaMat_algebraMap]
  simp

/-- The set where `α̃ δ̃ = δ̃ α̃`, as a division subring. -/
def commSet : Subfield K where
  carrier := {a | alphaK hK (deltaK hK a) = deltaK hK (alphaK hK a)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [OreDerivation.map_add, map_add, ha, hb, map_add, OreDerivation.map_add]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [OreDerivation.leibniz, map_add, map_mul, map_mul, ha, hb, map_mul,
      OreDerivation.leibniz]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [OreDerivation.map_neg, map_neg, ha, map_neg, OreDerivation.map_neg]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [OreDerivation_map_inv, map_neg, map_mul, map_mul, ha, map_inv₀, map_inv₀,
      OreDerivation_map_inv, map_inv₀ (alphaK hK) (alphaK hK a)]

/-- `α̃ δ̃ = δ̃ α̃` on all of `K`. -/
theorem alphaK_deltaK (a : K) : alphaK hK (deltaK hK a) = deltaK hK (alphaK hK a) := by
  have hmem : a ∈ commSet hK := by
    refine hK.mem_of_forall (fun r => ?_) a
    induction r using FreeAlgebra.induction with
    | grade0 c =>
      change alphaK hK (deltaK hK _) = deltaK hK (alphaK hK _)
      rw [alphaK_ι, AlgHom.commutes, deltaK_ι_algebraMap, map_zero]
    | grade1 p =>
      change alphaK hK (deltaK hK _) = deltaK hK (alphaK hK _)
      rw [deltaK_ι_x, alphaK_ι_x, alphaK_ι_x, deltaK_ι_x]
    | mul a b ha hb => rw [map_mul]; exact (commSet hK).mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact (commSet hK).add_mem ha hb
  exact hmem

end DartLean.R_118.Witness
