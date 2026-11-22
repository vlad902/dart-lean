module

public import DartLean.Slop.Rings.R_205.OreDecomp
public import DartLean.Slop.FreeField.Interface

@[expose] public section

/-! # `RING_000205`: Cohn's `α`, `δ` on the free field `E = 𝔘(F⟨x_{ij}⟩)`

Cohn, *Skew Fields* (1995) §5.9 (= *Skew Field Constructions* (1977) §5.6), with `|Λ| = 1`,
`n = 2`, `ω = −1`: on `C = F⟨x_{ij} : i, j ∈ ℕ⟩` (`OreDecomp.C`)

* `α : x_{ij} ↦ (−1)ⁱ x_{i,j+1}` — this is `OreDecomp.σ`;
* `δ : x_{ij} ↦ x_{i+1,j}`, an `α`-derivation **in Cohn's (right-operator) convention**
  `(ab)^δ = a^δ b^α + a b^δ` (`δC_mul`).  This is *not* `OreDecomp.δ`, which obeys the mirrored
  rule `δ(ab) = σ(a)δ(b) + δ(a)b` of the repo's left convention; here we stay with Cohn's rule so
  that `Field.lean` can build Cohn's own `E(t; α, δ)` with `ct = t c^α + c^δ`.

Both extend to the universal field of fractions `K` of `C` (any `ι` with
`IsUniversalFieldOfFractions K ι`; the free field `FullLoc C` is one):

* `α` because it is honest (it has the retraction `σRetract`), `αK`;
* `δ` by the `T₂` trick: `x ↦ [[x, δx], [0, αx]]` is a homomorphism `C → M₂(K)` inverting every
  full matrix, so extends to `K`; its `(0,1)` corner is `δK` (the same pattern as `R_118/WitnessDelta.lean`, with the diagonal transposed to match
  Cohn's Leibniz rule).

**Commutation.** Cohn: `δα = ωαδ`, operators written on the right and composed left to right, so
`c^{δα} = (c^δ)^α`.  With `ω = −1` this reads `α(δ c) = −δ(α c)` in function notation
(`αK_δK`); on generators both sides are `(−1)^{i+1} x_{i+1,j+1}`.  It holds on `C` (`σ_δC`) and
extends to `K` because the agreement set is a division subring (`commSet`).
-/

namespace DartLean.R_205

open DartLean.FreeField

universe u

variable (F : Type u) [Field F]

/-! ### `α` is honest -/

/-- A left inverse of `α = σ`: `x_{i,j+1} ↦ (−1)ⁱ x_{ij}`, `x_{i0} ↦ 0`. -/
noncomputable def σRetract : C F →ₐ[F] C F :=
  FreeAlgebra.lift F fun p => if p.2 = 0 then 0 else (-1 : C F) ^ p.1 * x F (p.1, p.2 - 1)

theorem σRetract_σ (r : C F) : σRetract F (σ F r) = r := by
  have h : (σRetract F).comp (σ F) = AlgHom.id F (C F) := by
    ext p
    change σRetract F (σ F (x F p)) = x F p
    rw [σ_x, map_mul, map_pow, map_neg, map_one]
    simp only [σRetract, FreeAlgebra.lift_ι_apply, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  exact congrArg (fun g : C F →ₐ[F] C F => g r) h

theorem σ_isHonest : IsHonest (σ F : C F →+* C F) :=
  isHonest_of_leftInverse _ (σRetract F : C F →+* C F) (σRetract_σ F)

/-! ### Cohn's `δ` on `C` -/

/-- Generator images of `x ↦ [[x, δx], [0, αx]]`. -/
noncomputable def cohnGen (p : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) (C F) :=
  !![x F p, x F (p.1 + 1, p.2); 0, σ F (x F p)]

/-- `C → M₂(C)`, `r ↦ [[r, δr], [0, αr]]`. -/
noncomputable def cohnMat : C F →ₐ[F] Matrix (Fin 2) (Fin 2) (C F) :=
  FreeAlgebra.lift F (cohnGen F)

theorem cohnMat_x (p : ℕ × ℕ) : cohnMat F (x F p) = cohnGen F p := by
  simp [cohnMat]

theorem cohnMat_algebraMap (c : F) :
    cohnMat F (algebraMap F (C F) c) = Matrix.diagonal fun _ => algebraMap F (C F) c := by
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  rfl

theorem cohnMat_entries (r : C F) :
    cohnMat F r 1 0 = 0 ∧ cohnMat F r 0 0 = r ∧ cohnMat F r 1 1 = σ F r := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    rw [cohnMat_algebraMap, AlgHom.commutes]
    simp
  | grade1 p =>
    rw [cohnMat_x]
    simp [cohnGen]
  | mul a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    rw [map_mul, map_mul, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, and_self]
  | add a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    simp only [map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3, add_zero, and_self]

/-- Cohn's `δ` on `C`. -/
noncomputable def δC (r : C F) : C F := cohnMat F r 0 1

theorem δC_add (r s : C F) : δC F (r + s) = δC F r + δC F s := by
  simp [δC]

/-- Cohn's twisted Leibniz rule `(rs)^δ = r^δ s^α + r s^δ`. -/
theorem δC_mul (r s : C F) : δC F (r * s) = δC F r * σ F s + r * δC F s := by
  simp only [δC, map_mul, mul_apply_fin_two, (cohnMat_entries F r).2.1,
    (cohnMat_entries F s).2.2]
  exact add_comm _ _

theorem δC_x (p : ℕ × ℕ) : δC F (x F p) = x F (p.1 + 1, p.2) := by
  simp [δC, cohnMat_x, cohnGen]

theorem δC_algebraMap (c : F) : δC F (algebraMap F (C F) c) = 0 := by
  simp only [δC, cohnMat_algebraMap]
  simp

theorem δC_neg_one_pow (n : ℕ) : δC F ((-1 : C F) ^ n) = 0 := by
  have : (-1 : C F) ^ n = algebraMap F (C F) ((-1) ^ n) := by simp
  rw [this, δC_algebraMap]

/-- **`δα = −αδ` on `C`** (Cohn's `δα = ωαδ`, `ω = −1`), in function notation. -/
theorem σ_δC (r : C F) : σ F (δC F r) = -δC F (σ F r) := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [δC_algebraMap, AlgHom.commutes, δC_algebraMap, map_zero, neg_zero]
  | grade1 p =>
    rw [δC_x, σ_x, σ_x, δC_mul, δC_neg_one_pow, δC_x, pow_succ]
    simp
  | mul r s hr hs =>
    rw [δC_mul, map_add, map_mul, map_mul, hr, hs, map_mul, δC_mul]
    noncomm_ring
  | add r s hr hs =>
    rw [δC_add, map_add, hr, hs, map_add, δC_add, neg_add]

/-! ### Two matrix lemmas -/

/-! ### Extension to a universal field of fractions -/

section Extension

variable {F} {K : Type u} [DivisionRing K]

/-- `C → M₂(K)`, `r ↦ [[r, δr], [0, αr]]`. -/
noncomputable def DeltaC (ι : C F →+* K) : C F →+* Matrix (Fin 2) (Fin 2) K :=
  ι.mapMatrix.comp (cohnMat F : C F →+* Matrix (Fin 2) (Fin 2) (C F))

theorem DeltaC_apply (ι : C F →+* K) (r : C F) (i j : Fin 2) :
    DeltaC ι r i j = ι (cohnMat F r i j) := rfl

variable {ι : C F →+* K}
variable (hK : IsUniversalFieldOfFractions K ι)
include hK

/-- Cohn's `α`, extended to `K`. -/
noncomputable def αK : K →+* K :=
  Classical.choose (hK.exists_extend_of_isHonest (σ_isHonest F))

theorem αK_ι (r : C F) : αK hK (ι r) = ι (σ F r) :=
  Classical.choose_spec (hK.exists_extend_of_isHonest (σ_isHonest F)) r

theorem DeltaC_fullInverting : IsFullInverting (DeltaC ι) := by
  intro n A hA
  rw [← isUnit_map_iff (blockSwap K n)]
  apply isUnit_of_upper_triangular
  · ext a b
    change ι (cohnMat F (A a b) 1 0) = 0
    rw [(cohnMat_entries F (A a b)).1, map_zero]
  · have : blockSwap K n (A.map (DeltaC ι)) 0 0 = A.map ι := by
      ext a b
      change ι (cohnMat F (A a b) 0 0) = ι (A a b)
      rw [(cohnMat_entries F (A a b)).2.1]
    rw [this]
    exact hK.fullInverting n A hA
  · have : blockSwap K n (A.map (DeltaC ι)) 1 1 = A.map (ι.comp (σ F : C F →+* C F)) := by
      ext a b
      change ι (cohnMat F (A a b) 1 1) = ι (σ F (A a b))
      rw [(cohnMat_entries F (A a b)).2.2]
    rw [this]
    exact hK.fullInverting.comp_of_isHonest (σ_isHonest F) n A hA

/-- The extension `K → M₂(K)` of `DeltaC`. -/
noncomputable def DeltaK : K →+* Matrix (Fin 2) (Fin 2) K :=
  Classical.choose (hK.exists_lift _ (DeltaC ι) (DeltaC_fullInverting hK))

theorem DeltaK_ι (r : C F) : DeltaK hK (ι r) = DeltaC ι r :=
  RingHom.congr_fun (Classical.choose_spec
    (hK.exists_lift _ (DeltaC ι) (DeltaC_fullInverting hK))) r

/-- Where `DeltaK` has the expected shape `[[a, *], [0, αa]]`: a division subring. -/
def DeltaKGood : Subfield K where
  carrier := {a | DeltaK hK a 1 0 = 0 ∧ DeltaK hK a 0 0 = a ∧ DeltaK hK a 1 1 = αK hK a}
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
    have e1 : DeltaK hK a⁻¹ * DeltaK hK a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    have e2 : DeltaK hK a * DeltaK hK a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have f10 := congr_fun (congr_fun e1 1) 0
    have f11 := congr_fun (congr_fun e2 1) 1
    have f00 := congr_fun (congr_fun e2 0) 0
    simp only [mul_apply_fin_two, ha1, ha2, ha3, mul_zero, add_zero, zero_mul, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at f10 f11 f00
    have h10 : DeltaK hK a⁻¹ 1 0 = 0 := (mul_eq_zero.mp f10).resolve_right ha
    rw [h10, mul_zero, add_zero] at f00
    refine ⟨h10, ?_, ?_⟩
    · exact eq_inv_of_mul_eq_one_right f00
    · rw [map_inv₀ (αK hK)]
      exact eq_inv_of_mul_eq_one_right f11

theorem DeltaK_entries (a : K) :
    DeltaK hK a 1 0 = 0 ∧ DeltaK hK a 0 0 = a ∧ DeltaK hK a 1 1 = αK hK a := by
  have hmem : a ∈ DeltaKGood hK := by
    refine hK.mem_of_forall (fun r => ?_) a
    change DeltaK hK (ι r) 1 0 = 0 ∧ DeltaK hK (ι r) 0 0 = ι r ∧
      DeltaK hK (ι r) 1 1 = αK hK (ι r)
    rw [DeltaK_ι, αK_ι, DeltaC_apply, DeltaC_apply, DeltaC_apply]
    obtain ⟨h1, h2, h3⟩ := cohnMat_entries F r
    rw [h1, h2, h3, map_zero]
    exact ⟨rfl, rfl, rfl⟩
  exact hmem

/-- Cohn's `δ`, extended to `K`. -/
noncomputable def δK (a : K) : K := DeltaK hK a 0 1

theorem δK_ι (r : C F) : δK hK (ι r) = ι (δC F r) := by
  rw [δK, DeltaK_ι, DeltaC_apply]
  rfl

theorem δK_add (a b : K) : δK hK (a + b) = δK hK a + δK hK b := by
  simp [δK]

/-- Cohn's twisted Leibniz rule on `K`: `(ab)^δ = a^δ b^α + a b^δ`. -/
theorem δK_mul (a b : K) : δK hK (a * b) = δK hK a * αK hK b + a * δK hK b := by
  simp only [δK, map_mul, mul_apply_fin_two, (DeltaK_entries hK a).2.1,
    (DeltaK_entries hK b).2.2]
  exact add_comm _ _

theorem δK_zero : δK hK 0 = 0 := by simp [δK]

theorem δK_one : δK hK 1 = 0 := by simp [δK]

theorem δK_neg (a : K) : δK hK (-a) = -δK hK a := by simp [δK]

/-- `δ(a⁻¹) = −a⁻¹ · δa · (αa)⁻¹`. -/
theorem δK_inv (a : K) : δK hK a⁻¹ = -(a⁻¹ * δK hK a * (αK hK a)⁻¹) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [δK_zero]
  have hαa : αK hK a ≠ 0 := (map_ne_zero _).2 ha
  have h := δK_mul hK a a⁻¹
  rw [mul_inv_cancel₀ ha, δK_one, map_inv₀] at h
  -- `0 = δa · (αa)⁻¹ + a · δ(a⁻¹)`
  have h' : a * δK hK a⁻¹ = -(δK hK a * (αK hK a)⁻¹) := eq_neg_of_add_eq_zero_right h.symm
  calc δK hK a⁻¹ = a⁻¹ * (a * δK hK a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = _ := by rw [h']; noncomm_ring

/-- The set where `α(δ a) = −δ(α a)`, as a division subring. -/
def commSet : Subfield K where
  carrier := {a | αK hK (δK hK a) = -δK hK (αK hK a)}
  zero_mem' := by simp [δK_zero]
  one_mem' := by simp [δK_one]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [δK_add, map_add, ha, hb, map_add, δK_add, neg_add]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [δK_mul, map_add, map_mul, map_mul, ha, hb, map_mul, δK_mul]
    noncomm_ring
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [δK_neg, map_neg, ha, map_neg, δK_neg]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [δK_inv, map_neg, map_mul, map_mul, ha, map_inv₀, map_inv₀, δK_inv]
    noncomm_ring

/-- **`δα = −αδ` on `K`** (Cohn's `δα = ωαδ` with `ω = −1`, operators on the right; in function
notation `α ∘ δ = −(δ ∘ α)`). -/
theorem αK_δK (a : K) : αK hK (δK hK a) = -δK hK (αK hK a) := by
  have hmem : a ∈ commSet hK := by
    refine hK.mem_of_forall (fun r => ?_) a
    change αK hK (δK hK (ι r)) = -δK hK (αK hK (ι r))
    rw [δK_ι, αK_ι, αK_ι, δK_ι, σ_δC, map_neg]
  exact hmem

end Extension

end DartLean.R_205
