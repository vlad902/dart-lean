module

public import DartLean.Slop.Matrix.MatrixFinTwo
public import Mathlib.Algebra.Algebra.Rat
public import DartLean.Slop.Rings.R_118.WitnessAlpha

@[expose] public section

namespace DartLean.R_100229

open DartLean.FreeField DartLean.R_118.Witness

/-! # Kerr's power-series Ore counterexample, part 1: maps out of the free field

J. W. Kerr, *The power series ring over an Ore domain need not be Ore*, J. Algebra **75** (1982)
175–177, builds its ring inside a tower of division rings obtained from Cohn's embedding of free
products `Dᵢ *_F F(Xᵢ)`.  We replace the whole tower by **one** division ring: the universal field
of fractions `K` of `ℚ⟨x_{ij}⟩ = FA ℚ` (`FreeField.hasUniversalFieldOfFractions_freeAlgebra`).
Everything Kerr uses about free products is recovered from the universal property:

* `scaleSetK k` — the endomorphism of `K` doubling every generator `x_{kj}` and fixing the
  others (Kerr's grading, via eigenvalues);
* `derivK p₀ Φ : K → Module.End ℚ K` — the derivation with `x_{p₀} ↦ Φ` and every other generator
  `↦ 0`, into the `K`-bimodule `Module.End ℚ K` with `a • F • b = L_a ∘ F ∘ L_b` (Kerr's
  "`R x R ≅ R ⊗_F R`" step).  It is the `(0,1)` corner of a homomorphism `K → M₂(End_ℚ K)`
  obtained, exactly as `R_118.Witness.DeltaK`, by lifting an upper triangular
  homomorphism out of `ℚ⟨X⟩`.
-/

variable {K : Type} [DivisionRing K] {ι : FA ℚ →+* K}
variable (hK : IsUniversalFieldOfFractions K ι)

/-! ### Scaling a set of generators -/

/-- `x_p ↦ 2 x_p` for `p.1 = k` (the `k`-th row), fixing the other generators. -/
noncomputable def scaleSet (k : ℕ) : FA ℚ →ₐ[ℚ] FA ℚ :=
  FreeAlgebra.lift ℚ fun q => if q.1 = k then (2 : ℚ) • x ℚ q else x ℚ q

private noncomputable def scaleSetInv (k : ℕ) : FA ℚ →ₐ[ℚ] FA ℚ :=
  FreeAlgebra.lift ℚ fun q => if q.1 = k then (1 / 2 : ℚ) • x ℚ q else x ℚ q

theorem scaleSet_isHonest (k : ℕ) : IsHonest (scaleSet k : FA ℚ →+* FA ℚ) := by
  classical
  have h : (scaleSetInv k).comp (scaleSet k) = AlgHom.id ℚ (FA ℚ) := by
    ext q
    by_cases hq : q.1 = k
    · simp [scaleSet, scaleSetInv, hq, smul_smul]
    · simp [scaleSet, scaleSetInv, hq]
  exact isHonest_of_leftInverse _ (scaleSetInv k : FA ℚ →+* FA ℚ)
    (fun r => congrArg (fun f : FA ℚ →ₐ[ℚ] FA ℚ => f r) h)

include hK

/-- The extension of `scaleSet k` to `K`. -/
noncomputable def scaleSetK (k : ℕ) : K →+* K :=
  Classical.choose (hK.exists_extend_of_isHonest (scaleSet_isHonest k))

theorem scaleSetK_ι (k : ℕ) (r : FA ℚ) :
    scaleSetK hK k (ι r) = ι (scaleSet k r) :=
  Classical.choose_spec (hK.exists_extend_of_isHonest (scaleSet_isHonest k)) r

theorem scaleSetK_x_mem {k : ℕ} {p : ℕ × ℕ} (hp : p.1 = k) :
    scaleSetK hK k (ι (x ℚ p)) = 2 * ι (x ℚ p) := by
  rw [scaleSetK_ι]
  simp [scaleSet, hp, two_smul, two_mul]

theorem scaleSetK_x_not_mem {k : ℕ} {p : ℕ × ℕ} (hp : p.1 ≠ k) :
    scaleSetK hK k (ι (x ℚ p)) = ι (x ℚ p) := by
  rw [scaleSetK_ι]
  simp [scaleSet, hp]

/-! ### The derivation `x_{p₀} ↦ Φ` -/

variable [CharZero K]

omit [CharZero K] hK in
/-- Left multiplication `K → End_ℚ K`. -/
noncomputable abbrev lmulK : K →ₐ[ℚ] Module.End ℚ K := Algebra.lmul ℚ K

omit hK in
theorem ι_algebraMap (c : ℚ) : ι (algebraMap ℚ (FA ℚ) c) = algebraMap ℚ K c :=
  RingHom.congr_fun (RingHom.ext_rat (ι.comp (algebraMap ℚ (FA ℚ))) (algebraMap ℚ K)) c

omit hK in
/-- Generator images: `x_p ↦ [[L x_p, [p = p₀] Φ], [0, L x_p]]`. -/
noncomputable def DerivGen (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (p : ℕ × ℕ) :
    Matrix (Fin 2) (Fin 2) (Module.End ℚ K) := by
  classical
  exact !![lmulK (ι (x ℚ p)), if p = p₀ then Φ else 0; 0, lmulK (ι (x ℚ p))]

omit hK in
/-- `ℚ⟨X⟩ → M₂(End_ℚ K)`. -/
noncomputable def DerivMat (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) :
    FA ℚ →+* Matrix (Fin 2) (Fin 2) (Module.End ℚ K) :=
  (FreeAlgebra.lift ℚ (DerivGen (ι := ι) p₀ Φ)).toRingHom

omit hK in
theorem DerivMat_x (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (p : ℕ × ℕ) :
    DerivMat (ι := ι) p₀ Φ (x ℚ p) = DerivGen (ι := ι) p₀ Φ p := by
  simp [DerivMat]

omit hK in
theorem DerivMat_entries (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (r : FA ℚ) :
    DerivMat (ι := ι) p₀ Φ r 1 0 = 0 ∧ DerivMat (ι := ι) p₀ Φ r 0 0 = lmulK (ι r) ∧
      DerivMat (ι := ι) p₀ Φ r 1 1 = lmulK (ι r) := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    change (FreeAlgebra.lift ℚ (DerivGen (ι := ι) p₀ Φ)) (algebraMap ℚ (FA ℚ) c) 1 0 = 0 ∧
      (FreeAlgebra.lift ℚ (DerivGen (ι := ι) p₀ Φ)) (algebraMap ℚ (FA ℚ) c) 0 0 = _ ∧
      (FreeAlgebra.lift ℚ (DerivGen (ι := ι) p₀ Φ)) (algebraMap ℚ (FA ℚ) c) 1 1 = _
    rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, ι_algebraMap, AlgHom.commutes]
    simp
  | grade1 p =>
    rw [DerivMat_x]
    simp [DerivGen]
  | mul a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    rw [map_mul, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, map_mul,
      and_self]
  | add a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    simp only [map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3, add_zero, and_self]

theorem DerivMat_fullInverting (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) :
    IsFullInverting (DerivMat (ι := ι) p₀ Φ) := by
  intro n A hA
  rw [← isUnit_map_iff (blockSwap (Module.End ℚ K) n)]
  have hdiag : IsUnit (A.map ((lmulK (K := K) : K →+* Module.End ℚ K).comp ι)) := by
    rw [RingHom.coe_comp, ← Matrix.map_map]
    exact (hK.fullInverting n A hA).map
      ((lmulK (K := K) : K →+* Module.End ℚ K).mapMatrix)
  apply isUnit_of_upper_triangular
  · exact Matrix.ext fun a b => (DerivMat_entries p₀ Φ (A a b)).1
  · have : blockSwap (Module.End ℚ K) n (A.map (DerivMat (ι := ι) p₀ Φ)) 0 0 =
        A.map ((lmulK (K := K) : K →+* Module.End ℚ K).comp ι) := by
      exact Matrix.ext fun a b => (DerivMat_entries p₀ Φ (A a b)).2.1
    rw [this]; exact hdiag
  · have : blockSwap (Module.End ℚ K) n (A.map (DerivMat (ι := ι) p₀ Φ)) 1 1 =
        A.map ((lmulK (K := K) : K →+* Module.End ℚ K).comp ι) := by
      exact Matrix.ext fun a b => (DerivMat_entries p₀ Φ (A a b)).2.2
    rw [this]; exact hdiag

/-- The extension `K → M₂(End_ℚ K)`. -/
noncomputable def DerivK (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) :
    K →+* Matrix (Fin 2) (Fin 2) (Module.End ℚ K) :=
  Classical.choose (hK.exists_lift _ (DerivMat p₀ Φ) (DerivMat_fullInverting hK p₀ Φ))

theorem DerivK_ι (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (r : FA ℚ) :
    DerivK hK p₀ Φ (ι r) = DerivMat (ι := ι) p₀ Φ r :=
  RingHom.congr_fun (Classical.choose_spec
    (hK.exists_lift _ (DerivMat p₀ Φ) (DerivMat_fullInverting hK p₀ Φ))) r

omit hK in
theorem lmulK_inv_mul {a : K} (ha : a ≠ 0) : lmulK a⁻¹ * lmulK a = 1 := by
  rw [← map_mul, inv_mul_cancel₀ ha, map_one]

omit hK in
theorem lmulK_mul_inv {a : K} (ha : a ≠ 0) : lmulK a * lmulK a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ha, map_one]

/-- Where `DerivK` has the expected diagonal shape: a division subring. -/
def DerivKGood (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) : Subfield K where
  carrier := {a | DerivK hK p₀ Φ a 1 0 = 0 ∧ DerivK hK p₀ Φ a 0 0 = lmulK a ∧
    DerivK hK p₀ Φ a 1 1 = lmulK a}
  zero_mem' := by simp
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [map_one] <;> simp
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
    · simp only [inv_zero]; exact ⟨by simp, by simp, by simp⟩
    have e1 : DerivK hK p₀ Φ a⁻¹ * DerivK hK p₀ Φ a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    have e2 : DerivK hK p₀ Φ a * DerivK hK p₀ Φ a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have f10 := congr_fun (congr_fun e1 1) 0
    have f11 := congr_fun (congr_fun e2 1) 1
    have f00 := congr_fun (congr_fun e1 0) 0
    simp only [mul_apply_fin_two, ha1, ha2, ha3, mul_zero, add_zero, zero_mul, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at f10 f11 f00
    have h10 : DerivK hK p₀ Φ a⁻¹ 1 0 = 0 := by
      calc DerivK hK p₀ Φ a⁻¹ 1 0 = DerivK hK p₀ Φ a⁻¹ 1 0 * lmulK a * lmulK a⁻¹ := by
            rw [mul_assoc, lmulK_mul_inv ha, mul_one]
        _ = 0 := by rw [f10, zero_mul]
    refine ⟨h10, ?_, ?_⟩
    · calc DerivK hK p₀ Φ a⁻¹ 0 0 = DerivK hK p₀ Φ a⁻¹ 0 0 * lmulK a * lmulK a⁻¹ := by
            rw [mul_assoc, lmulK_mul_inv ha, mul_one]
        _ = lmulK a⁻¹ := by rw [f00, one_mul]
    · calc DerivK hK p₀ Φ a⁻¹ 1 1 = lmulK a⁻¹ * lmulK a * DerivK hK p₀ Φ a⁻¹ 1 1 := by
            rw [lmulK_inv_mul ha, one_mul]
        _ = lmulK a⁻¹ := by rw [mul_assoc, f11, mul_one]

theorem DerivK_entries (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (a : K) :
    DerivK hK p₀ Φ a 1 0 = 0 ∧ DerivK hK p₀ Φ a 0 0 = lmulK a ∧
      DerivK hK p₀ Φ a 1 1 = lmulK a := by
  have hmem : a ∈ DerivKGood hK p₀ Φ := by
    refine hK.mem_of_forall (fun r => ?_) a
    change DerivK hK p₀ Φ (ι r) 1 0 = 0 ∧ DerivK hK p₀ Φ (ι r) 0 0 = lmulK (ι r) ∧
      DerivK hK p₀ Φ (ι r) 1 1 = lmulK (ι r)
    rw [DerivK_ι]
    exact DerivMat_entries p₀ Φ r
  exact hmem

/-- The derivation `δ : K → End_ℚ K`, `δ(x_{p₀}) = Φ`, `δ(x_p) = 0` for `p ≠ p₀`. -/
noncomputable def derivK (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (a : K) : Module.End ℚ K :=
  DerivK hK p₀ Φ a 0 1

theorem derivK_add (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (a b : K) :
    derivK hK p₀ Φ (a + b) = derivK hK p₀ Φ a + derivK hK p₀ Φ b := by
  simp [derivK]

theorem derivK_neg (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (a : K) :
    derivK hK p₀ Φ (-a) = -derivK hK p₀ Φ a := by
  simp [derivK]

/-- Leibniz rule: `δ(ab) = L_a δ(b) + δ(a) L_b`. -/
theorem derivK_mul (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (a b : K) :
    derivK hK p₀ Φ (a * b) = lmulK a * derivK hK p₀ Φ b + derivK hK p₀ Φ a * lmulK b := by
  simp only [derivK, map_mul]
  rw [mul_apply_fin_two, (DerivK_entries hK p₀ Φ a).2.1, (DerivK_entries hK p₀ Φ b).2.2]

theorem derivK_x (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (p : ℕ × ℕ) :
    derivK hK p₀ Φ (ι (x ℚ p)) = if p = p₀ then Φ else 0 := by
  classical
  rw [derivK, DerivK_ι, DerivMat_x]
  simp [DerivGen]

theorem derivK_x_self (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) : derivK hK p₀ Φ (ι (x ℚ p₀)) = Φ := by
  rw [derivK_x]; simp

theorem derivK_x_of_ne {p₀ p : ℕ × ℕ} (Φ : Module.End ℚ K) (hp : p ≠ p₀) :
    derivK hK p₀ Φ (ι (x ℚ p)) = 0 := by
  rw [derivK_x]; simp [hp]

theorem derivK_one (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) : derivK hK p₀ Φ 1 = 0 := by
  simp [derivK]

theorem derivK_ratCast (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) (c : ℚ) :
    derivK hK p₀ Φ (c : K) = 0 := by
  have h : ((c : ℚ) : K) = ι (algebraMap ℚ (FA ℚ) c) := by
    rw [ι_algebraMap, eq_ratCast]
  rw [h, derivK, DerivK_ι, DerivMat]
  change (FreeAlgebra.lift ℚ (DerivGen (ι := ι) p₀ Φ)) (algebraMap ℚ (FA ℚ) c) 0 1 = 0
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  simp

/-- `δ` of an inverse. -/
theorem derivK_inv (p₀ : ℕ × ℕ) (Φ : Module.End ℚ K) {a : K} (ha : a ≠ 0) :
    derivK hK p₀ Φ a⁻¹ = -(lmulK a⁻¹ * derivK hK p₀ Φ a * lmulK a⁻¹) := by
  have h := derivK_mul hK p₀ Φ a⁻¹ a
  rw [inv_mul_cancel₀ ha, derivK_one] at h
  -- `0 = L a⁻¹ δ a + δ(a⁻¹) L a`
  have h' : derivK hK p₀ Φ a⁻¹ * lmulK a = -(lmulK a⁻¹ * derivK hK p₀ Φ a) :=
    eq_neg_of_add_eq_zero_right h.symm
  calc derivK hK p₀ Φ a⁻¹ = derivK hK p₀ Φ a⁻¹ * lmulK a * lmulK a⁻¹ := by
        rw [mul_assoc, lmulK_mul_inv ha, mul_one]
    _ = _ := by
      rw [h']; exact (neg_mul (α := Module.End ℚ K) _ _).trans (congrArg _ (mul_assoc _ _ _))

end DartLean.R_100229
