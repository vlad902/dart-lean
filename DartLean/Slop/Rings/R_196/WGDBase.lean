module

public import DartLean.Slop.Rings.R_196.EmbeddingReduction
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # `R_196` weak global dimension: generic tools

Small generic facts used by the computation of `w.gl.dim R_196 = ∞`:

* `ratHom_commute`, `liftA8`, `ringHom_ext_A8` — ring homomorphisms out of
  `A8 = ℚ⟨x₀,…,x₇⟩` into an arbitrary ring receiving a ring map from `ℚ`;
* `isUnit_of_isUnit_map_fst` — a square matrix over a trivial extension `B ⋉ L` is invertible as
  soon as its image over `B` is;
* `dd` — the differential `d(t) = ∑ᵢ (ρᵢ ⊗ 1)(tᵢ) − (1 ⊗ σᵢ)(tᵢ)` on
  `(Fin 8 → A ⊗[ℚ] U)`, the rational form of `A ⊗_F (F ⊗ E ⊗ U) → A ⊗_F (F ⊗ U)` for
  `F = A8` (one coordinate per generator), together with its naturality.
-/

namespace DartLean.R_196.WGD

open FreeField R196 TensorProduct TrivSqZeroExt MulOpposite

/-! ### Ring maps out of `A8` -/

section Rat

variable {S : Type*} [Ring S]

/-- The image of a ring map out of `ℚ` is central. -/
theorem ratHom_commute (χ : ℚ →+* S) (q : ℚ) (s : S) : χ q * s = s * χ q := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  set c := χ (q.den : ℚ)
  set c' := χ ((q.den : ℚ)⁻¹)
  have hd : c * c' = 1 := by rw [← map_mul, mul_inv_cancel₀ hden, map_one]
  have hd' : c' * c = 1 := by rw [← map_mul, inv_mul_cancel₀ hden, map_one]
  have hc : ∀ t : S, c * t = t * c := fun t => by
    simp only [c, map_natCast]; exact (Nat.cast_commute _ _)
  have hinv : c' * s = s * c' := by
    calc c' * s = c' * s * (c * c') := by rw [hd, mul_one]
      _ = c' * (c * s) * c' := by rw [hc s]; simp only [mul_assoc]
      _ = s * c' := by rw [← mul_assoc, hd', one_mul]
  have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [hq, map_mul, map_intCast]
  change (q.num : S) * c' * s = s * ((q.num : S) * c')
  rw [mul_assoc, hinv, ← mul_assoc, (Int.cast_commute q.num s).eq, mul_assoc]

/-- The ring map `A8 → S` sending `xᵢ ↦ g i`, for a ring `S` receiving a map from `ℚ`. -/
noncomputable def liftA8 (χ : ℚ →+* S) (g : Fin 8 → S) : A8 →+* S :=
  letI : Algebra ℚ S := χ.toAlgebra' (ratHom_commute χ)
  (FreeAlgebra.lift ℚ g : A8 →ₐ[ℚ] S).toRingHom

theorem liftA8_ι (χ : ℚ →+* S) (g : Fin 8 → S) (i : Fin 8) :
    liftA8 χ g (FreeAlgebra.ι ℚ i) = g i := by
  let _ : Algebra ℚ S := χ.toAlgebra' (ratHom_commute χ)
  exact FreeAlgebra.lift_ι_apply g i

theorem liftA8_algebraMap (χ : ℚ →+* S) (g : Fin 8 → S) (q : ℚ) :
    liftA8 χ g (algebraMap ℚ A8 q) = χ q :=
  RingHom.congr_fun (RingHom.ext_rat ((liftA8 χ g).comp (algebraMap ℚ A8)) χ) q

/-- Ring maps out of `A8` agreeing on the generators are equal. -/
theorem ringHom_ext_A8 {f g : A8 →+* S} (h : ∀ i, f (FreeAlgebra.ι ℚ i) = g (FreeAlgebra.ι ℚ i)) :
    f = g := by
  refine RingHom.ext fun a => ?_
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ A8)) (g.comp _)) r
  | grade1 i => exact h i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Rat

/-! ### Invertible matrices over a trivial extension -/

section Tsze

variable {B L : Type*} [Ring B] [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L]
  [SMulCommClass B Bᵐᵒᵖ L]

/-- `fst : B ⋉ L → B` as a ring map. -/
def fstRH : TrivSqZeroExt B L →+* B where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

omit [SMulCommClass B Bᵐᵒᵖ L] in
@[simp] theorem fstRH_apply (x : TrivSqZeroExt B L) : fstRH x = x.fst := rfl

omit [SMulCommClass B Bᵐᵒᵖ L] in
theorem mul_eq_zero_of_map_fst {n : ℕ} {E E' : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L)}
    (hE : E.map fst = 0) (hE' : E'.map fst = 0) : E * E' = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : (E i k).fst = 0 := congrFun (congrFun hE i) k
  have h2 : (E' k j).fst = 0 := congrFun (congrFun hE' k) j
  ext
  · simp [h1]
  · simp [h1, h2]

/-- A square matrix over `B ⋉ L` whose image over `B` is invertible is invertible. -/
theorem isUnit_of_isUnit_map_fst {n : ℕ} (P : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L))
    (h : IsUnit (P.map fst)) : IsUnit P := by
  obtain ⟨u, hu⟩ := h
  set Q : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L) := (↑u⁻¹ : Matrix (Fin n) (Fin n) B).map inl
  have hQ : Q.map fst = ↑u⁻¹ := by ext i j; simp [Q]
  have hmap : ∀ X Y : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L),
      (X * Y).map fst = X.map fst * Y.map fst := fun X Y =>
    (RingHom.mapMatrix (fstRH (B := B) (L := L))).map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L),
      (X - Y).map fst = X.map fst - Y.map fst := fun X Y =>
    (RingHom.mapMatrix (fstRH (B := B) (L := L))).map_sub X Y
  have hone : (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt B L)).map fst = 1 :=
    (RingHom.mapMatrix (fstRH (B := B) (L := L))).map_one
  set E := P * Q - 1
  set E' := Q * P - 1
  have hE : E.map fst = 0 := by
    rw [hsub, hmap, hQ, ← hu, Units.mul_inv, hone, sub_self]
  have hE' : E'.map fst = 0 := by
    rw [hsub, hmap, hQ, ← hu, Units.inv_mul, hone, sub_self]
  have hr : P * (Q * (1 - E)) = 1 := by
    have h1 : P * Q = 1 + E := by simp [E]
    have h2 : (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
    rw [← mul_assoc, h1, h2, mul_eq_zero_of_map_fst hE hE, sub_zero]
  have hl : ((1 - E') * Q) * P = 1 := by
    have h1 : Q * P = 1 + E' := by simp [E']
    have h2 : (1 - E') * (1 + E') = 1 - E' * E' := by noncomm_ring
    rw [mul_assoc, h1, h2, mul_eq_zero_of_map_fst hE' hE', sub_zero]
  have heq : (1 - E') * Q = Q * (1 - E) := left_inv_eq_right_inv hl hr
  exact ⟨⟨P, Q * (1 - E), hr, heq ▸ hl⟩, rfl⟩

end Tsze

/-! ### The differential `dd` -/

section dd

variable {A A' U U' : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup A'] [Module ℚ A']
  [AddCommGroup U] [Module ℚ U] [AddCommGroup U'] [Module ℚ U']

/-- `d(t) = ∑ᵢ (ρᵢ ⊗ 1)(tᵢ) − (1 ⊗ σᵢ)(tᵢ)`. -/
noncomputable def dd (ρ : Fin 8 → A →ₗ[ℚ] A) (σ : Fin 8 → U →ₗ[ℚ] U) :
    (Fin 8 → A ⊗[ℚ] U) →ₗ[ℚ] A ⊗[ℚ] U :=
  ∑ i, (LinearMap.rTensor U (ρ i) - LinearMap.lTensor A (σ i)) ∘ₗ LinearMap.proj i

theorem dd_single (ρ : Fin 8 → A →ₗ[ℚ] A) (σ : Fin 8 → U →ₗ[ℚ] U) (i : Fin 8) (x : A ⊗[ℚ] U) :
    dd ρ σ (Pi.single i x) = LinearMap.rTensor U (ρ i) x - LinearMap.lTensor A (σ i) x := by
  simp only [dd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem dd_single_tmul (ρ : Fin 8 → A →ₗ[ℚ] A) (σ : Fin 8 → U →ₗ[ℚ] U) (i : Fin 8) (a : A)
    (u : U) : dd ρ σ (Pi.single i (a ⊗ₜ u)) = ρ i a ⊗ₜ u - a ⊗ₜ σ i u := by
  rw [dd_single]; rfl

theorem piMap_single {P Q : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
    (f : P →ₗ[ℚ] Q) (i : Fin 8) (x : P) :
    LinearMap.piMap (fun _ : Fin 8 => f) (Pi.single i x) = Pi.single i (f x) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Linear maps out of `Fin 8 → A ⊗ U` agreeing on `Pi.single i (a ⊗ u)` are equal. -/
theorem pi_tensor_ext {P : Type*} [AddCommGroup P] [Module ℚ P]
    {f g : (Fin 8 → A ⊗[ℚ] U) →ₗ[ℚ] P}
    (h : ∀ i a u, f (Pi.single i (a ⊗ₜ u)) = g (Pi.single i (a ⊗ₜ u))) : f = g :=
  LinearMap.pi_ext' fun i => TensorProduct.ext' fun a u => h i a u

/-- Naturality of `dd` in the left factor. -/
theorem rTensor_comp_dd (f : A →ₗ[ℚ] A') (ρ : Fin 8 → A →ₗ[ℚ] A) (ρ' : Fin 8 → A' →ₗ[ℚ] A')
    (σ : Fin 8 → U →ₗ[ℚ] U) (hf : ∀ i a, f (ρ i a) = ρ' i (f a)) :
    LinearMap.rTensor U f ∘ₗ dd ρ σ =
      dd ρ' σ ∘ₗ LinearMap.piMap (fun _ => LinearMap.rTensor U f) := by
  refine pi_tensor_ext fun i a u => ?_
  simp only [LinearMap.comp_apply, dd_single_tmul, map_sub, LinearMap.rTensor_tmul,
    LinearMap.coe_piMap]
  rw [← LinearMap.coe_piMap, piMap_single, LinearMap.rTensor_tmul, dd_single_tmul, hf]

/-- Naturality of `dd` in the right factor. -/
theorem lTensor_comp_dd (f : U →ₗ[ℚ] U') (ρ : Fin 8 → A →ₗ[ℚ] A) (σ : Fin 8 → U →ₗ[ℚ] U)
    (σ' : Fin 8 → U' →ₗ[ℚ] U') (hf : ∀ i u, f (σ i u) = σ' i (f u)) :
    LinearMap.lTensor A f ∘ₗ dd ρ σ =
      dd ρ σ' ∘ₗ LinearMap.piMap (fun _ => LinearMap.lTensor A f) := by
  refine pi_tensor_ext fun i a u => ?_
  simp only [LinearMap.comp_apply, dd_single_tmul, map_sub, LinearMap.lTensor_tmul,
    LinearMap.coe_piMap]
  rw [← LinearMap.coe_piMap, piMap_single, LinearMap.lTensor_tmul, dd_single_tmul, hf]

end dd

end DartLean.R_196.WGD
