module

public import DartLean.Slop.Matrix.MatrixFinTwo
public import DartLean.Slop.OreExtension.OrePolyInner
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # `RING_000205` prototype: the free algebra `F⟨a, b₀, b₁, …⟩` is an Ore extension

Cohn, *Quadratic extensions of skew fields* (1961) §6 starts from the free algebra
`A = F⟨a, b₀, b₁, …⟩` with the endomorphism `S : a ↦ −a, bᵢ ↦ bᵢ₊₁` and the inner `S`-derivation
`D` induced by `a`; Cohn, *Skew Fields* (1995) §5.9 starts from the free algebra `C = F⟨x_{ij}⟩`
with `α : x_{ij} ↦ ωⁱ x_{i,j+1}`, `δ : x_{ij} ↦ x_{i+1,j}` (`n = 2`, `ω = −1`) and forms the Ore
extension `C[t; α, δ]`.  The load-bearing observation is that these two rings
are **the same ring**:

  `F⟨a, bⱼ⟩ ≃+* F⟨x_{ij}⟩[t; σ, δ]`,  `a ↦ t`, `bⱼ ↦ x_{0j}`, and `x_{ij} ↦ bⱼ Dⁱ`.

This file proves that, for any commutative ring `F`, in the repo's *left* convention
`t * c = σ c * t + δ c` (`DartLean.OrePoly`).  Cohn writes his commutation rule on the other side
(`c a = a c^S + c^D`); the two presentations are exchanged by word reversal on the free algebra,
which fixes the generators, so nothing is lost for `RING_000205` (all of DaRT's cells for it are
side-symmetric).  Concretely, with `D' c := a * c − σ_A c * a` we have `bⱼ ↦ x_{0j}` and
`bⱼ D'ⁱ ↦ x_{ij}`.

Nothing here touches the completion `V` or the fields: it is the polynomial-level identity that
lets the two constructions be compared at all.  It is not wired into `DartLean.lean`.
-/

namespace DartLean.R_205

universe u

variable (F : Type u) [CommRing F]

/-- Cohn 1995's free algebra `C = F⟨x_{ij}⟩` (indices from `0`). -/
abbrev C := FreeAlgebra F (ℕ × ℕ)

/-- Cohn 1961's free algebra `A = F⟨a, b₀, b₁, …⟩`: `a = ι none`, `bⱼ = ι (some j)`. -/
abbrev A := FreeAlgebra F (Option ℕ)

/-- The generator `x_{ij}`. -/
noncomputable abbrev x (p : ℕ × ℕ) : C F := FreeAlgebra.ι F p

/-- Cohn's `a`. -/
noncomputable abbrev a : A F := FreeAlgebra.ι F none

/-- Cohn's `bⱼ`. -/
noncomputable abbrev b (j : ℕ) : A F := FreeAlgebra.ι F (some j)

/-! ### `σ` and `δ` on `C = F⟨x_{ij}⟩` -/

/-- `σ : x_{ij} ↦ (−1)ⁱ x_{i,j+1}` (Cohn 1995's `α` with `ω = −1`; in characteristic `2` this is
the `m = 1`, `ω = 1` case). -/
noncomputable def σ : C F →ₐ[F] C F :=
  FreeAlgebra.lift F fun p => (-1 : C F) ^ p.1 * x F (p.1, p.2 + 1)

theorem σ_x (p : ℕ × ℕ) : σ F (x F p) = (-1 : C F) ^ p.1 * x F (p.1, p.2 + 1) := by
  simp [σ]

/-- The generator images of the matrix homomorphism `M : x_p ↦ [[σ x_p, x_{i+1,j}], [0, x_p]]`
whose `(0,1)` entry is `δ`. -/
noncomputable def deltaGen (p : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) (C F) :=
  !![σ F (x F p), x F (p.1 + 1, p.2); 0, x F p]

/-- `M : C → M₂(C)`. -/
noncomputable def deltaMat : C F →ₐ[F] Matrix (Fin 2) (Fin 2) (C F) :=
  FreeAlgebra.lift F (deltaGen F)

theorem deltaMat_x (p : ℕ × ℕ) : deltaMat F (x F p) = deltaGen F p := by
  simp [deltaMat]

theorem deltaMat_entries (r : C F) :
    deltaMat F r 1 0 = 0 ∧ deltaMat F r 0 0 = σ F r ∧ deltaMat F r 1 1 = r := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    simp
  | grade1 p =>
    rw [deltaMat_x]
    simp [deltaGen]
  | mul a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    rw [map_mul, map_mul, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, mul_zero, zero_mul, add_zero, zero_add, and_self]
  | add a b ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    simp only [map_add, Matrix.add_apply, ha1, ha2, ha3, hb1, hb2, hb3, add_zero, and_self]

/-- `δ : x_{ij} ↦ x_{i+1,j}`, extended to a `σ`-derivation of `C` (the `(0,1)` entry of `M`). -/
noncomputable def δ : OreDerivation (C F) (σ F : C F →+* C F) where
  toFun r := deltaMat F r 0 1
  map_add' r s := by simp
  leibniz' r s := by
    rw [map_mul, mul_apply_fin_two, (deltaMat_entries F r).2.1, (deltaMat_entries F s).2.2]
    rfl

theorem δ_x (p : ℕ × ℕ) : δ F (x F p) = x F (p.1 + 1, p.2) := by
  change deltaMat F (x F p) 0 1 = _
  rw [deltaMat_x]
  simp [deltaGen]

theorem δ_algebraMap (c : F) : δ F (algebraMap F (C F) c) = 0 := by
  change deltaMat F (algebraMap F (C F) c) 0 1 = _
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  simp

/-! ### The Ore extension `R = C[t; σ, δ]` -/

/-- Cohn 1995's polynomial ring `R = F⟨x_{ij}⟩[t; α, δ]`, `|Λ| = 1`, `n = 2`, `ω = −1`. -/
abbrev R := OrePoly (δ F)

theorem X_mul_C_algebraMap (c : F) :
    OrePoly.X (δ F) * OrePoly.C (δ F) (algebraMap F (C F) c) =
      OrePoly.C (δ F) (algebraMap F (C F) c) * OrePoly.X (δ F) := by
  rw [OrePoly.X_mul_C, δ_algebraMap, map_zero, add_zero]
  congr 2
  exact AlgHom.commutes (σ F) c

/-- Scalars of `F` are central in `R`. -/
theorem C_algebraMap_comm (c : F) (p : R F) :
    OrePoly.C (δ F) (algebraMap F (C F) c) * p = p * OrePoly.C (δ F) (algebraMap F (C F) c) := by
  induction p using OrePoly.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | mono n r =>
    rw [OrePoly.monomial_eq, ← mul_assoc, ← map_mul, Algebra.commutes, map_mul, mul_assoc,
      mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← X_mul_C_algebraMap, mul_assoc]

/-- The `F`-algebra structure on `R` (local, so as not to leak an instance). -/
noncomputable abbrev algR : Algebra F (R F) :=
  RingHom.toAlgebra' ((OrePoly.C (δ F)).comp (algebraMap F (C F))) (C_algebraMap_comm F)

/-! ### `φ : A → R`, `a ↦ t`, `bⱼ ↦ x_{0j}` -/

/-- `φ : F⟨a, bⱼ⟩ → C[t; σ, δ]`. -/
noncomputable def φ : A F →+* R F :=
  letI := algR F
  (FreeAlgebra.lift F fun o : Option ℕ =>
    o.elim (OrePoly.X (δ F)) fun j => OrePoly.C (δ F) (x F (0, j))).toRingHom

theorem φ_a : φ F (a F) = OrePoly.X (δ F) := by
  let _ := algR F
  simp [φ]

theorem φ_b (j : ℕ) : φ F (b F j) = OrePoly.C (δ F) (x F (0, j)) := by
  let _ := algR F
  simp [φ]

theorem φ_algebraMap (c : F) :
    φ F (algebraMap F (A F) c) = OrePoly.C (δ F) (algebraMap F (C F) c) := by
  let _ := algR F
  change (FreeAlgebra.lift F _) (algebraMap F (A F) c) = _
  rw [AlgHom.commutes]
  rfl

/-! ### `ψ : R → A`, `t ↦ a`, `x_{ij} ↦ bⱼ D'ⁱ` -/

/-- Cohn's `S` on `A`: `a ↦ −a`, `bⱼ ↦ bⱼ₊₁`. -/
noncomputable def σA : A F →ₐ[F] A F :=
  FreeAlgebra.lift F fun o : Option ℕ => o.elim (-a F) fun j => b F (j + 1)

theorem σA_a : σA F (a F) = -a F := by simp [σA]

theorem σA_b (j : ℕ) : σA F (b F j) = b F (j + 1) := by simp [σA]

/-- `c i j = bⱼ D'ⁱ`, with `D' r = a r − σA r · a` (the left-handed mirror of Cohn's `D`). -/
noncomputable def c : ℕ → ℕ → A F
  | 0, j => b F j
  | i + 1, j => a F * c i j - (-1 : A F) ^ i * c i (j + 1) * a F

theorem σA_c (i j : ℕ) : σA F (c F i j) = (-1 : A F) ^ i * c F i (j + 1) := by
  induction i generalizing j with
  | zero => simp [c, σA_b]
  | succ i ih =>
    simp only [c, map_sub, map_mul, map_pow, map_neg, map_one, σA_a, ih, pow_succ]
    rcases neg_one_pow_eq_or (A F) i with h | h <;> rw [h] <;> noncomm_ring

/-- The coefficient map `f : C → A`, `x_{ij} ↦ c i j`. -/
noncomputable def f : C F →ₐ[F] A F :=
  FreeAlgebra.lift F fun p => c F p.1 p.2

theorem f_x (p : ℕ × ℕ) : f F (x F p) = c F p.1 p.2 := by simp [f]

theorem f_σ (r : C F) : f F (σ F r) = σA F (f F r) := by
  have h : (f F).comp (σ F) = (σA F).comp (f F) := by
    ext p
    simp [σ_x, f_x, σA_c]
  exact congrArg (fun g : C F →ₐ[F] A F => g r) h

/-- The Ore relation `a · f r = f (σ r) · a + f (δ r)` holds for every `r ∈ C`. -/
theorem a_mul_f (r : C F) : a F * f F r = f F (σ F r) * a F + f F (δ F r) := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    simp only [AlgHom.commutes, δ_algebraMap, map_zero, add_zero]
    exact (Algebra.commutes c (a F)).symm
  | grade1 p =>
    rw [f_x, σ_x, δ_x, f_x, map_mul, map_pow, map_neg, map_one, f_x]
    simp only [c]
    noncomm_ring
  | mul r s hr hs =>
    rw [map_mul, ← mul_assoc, hr, add_mul, mul_assoc, hs, OreDerivation.leibniz]
    simp only [map_mul, map_add, AlgHom.coe_toRingHom]
    noncomm_ring
  | add r s hr hs =>
    rw [map_add, mul_add, hr, hs, OreDerivation.map_add]
    simp only [map_add]
    noncomm_ring

/-- `ψ : C[t; σ, δ] → F⟨a, bⱼ⟩`. -/
noncomputable def ψ : R F →+* A F :=
  OrePoly.lift (δ F) (f F).toRingHom (a F) (a_mul_f F)

theorem ψ_X : ψ F (OrePoly.X (δ F)) = a F := OrePoly.lift_X _ _ _ _

theorem ψ_C (r : C F) : ψ F (OrePoly.C (δ F) r) = f F r := OrePoly.lift_C _ _ _ _ _

/-! ### The two composites are the identity -/

theorem ψ_φ (r : A F) : ψ F (φ F r) = r := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [φ_algebraMap, ψ_C, AlgHom.commutes]
  | grade1 o =>
    cases o with
    | none => rw [φ_a, ψ_X]
    | some j => rw [φ_b, ψ_C, f_x]; rfl
  | mul r s hr hs => rw [map_mul, map_mul, hr, hs]
  | add r s hr hs => rw [map_add, map_add, hr, hs]

theorem φ_c (i j : ℕ) : φ F (c F i j) = OrePoly.C (δ F) (x F (i, j)) := by
  induction i generalizing j with
  | zero => exact φ_b F j
  | succ i ih =>
    simp only [c, map_sub, map_mul, map_pow, map_neg, map_one, φ_a, ih]
    rw [OrePoly.X_mul_C]
    simp only [AlgHom.coe_toRingHom, σ_x, δ_x, map_mul, map_pow, map_neg, map_one]
    noncomm_ring

theorem φ_f (r : C F) : φ F (f F r) = OrePoly.C (δ F) r := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, φ_algebraMap]
  | grade1 p => rw [f_x, φ_c]
  | mul r s hr hs => rw [map_mul, map_mul, hr, hs, map_mul]
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add]

theorem φ_ψ : (φ F).comp (ψ F) = RingHom.id (R F) :=
  OrePoly.ringHom_ext (δ F) (fun r => by rw [RingHom.comp_apply, ψ_C, φ_f, RingHom.id_apply])
    (by rw [RingHom.comp_apply, ψ_X, φ_a, RingHom.id_apply])

/-- **`F⟨a, b₀, b₁, …⟩ ≅ F⟨x_{ij}⟩[t; σ, δ]`**, `a ↦ t`, `bⱼ ↦ x_{0j}`, `bⱼ D'ⁱ ↦ x_{ij}`. -/
noncomputable def equivOre : A F ≃+* R F where
  toFun := φ F
  invFun := ψ F
  left_inv := ψ_φ F
  right_inv r := RingHom.congr_fun (φ_ψ F) r
  map_mul' := map_mul _
  map_add' := map_add _

theorem equivOre_a : equivOre F (a F) = OrePoly.X (δ F) := φ_a F

theorem equivOre_b (j : ℕ) : equivOre F (b F j) = OrePoly.C (δ F) (x F (0, j)) := φ_b F j

theorem equivOre_symm_C (p : ℕ × ℕ) : (equivOre F).symm (OrePoly.C (δ F) (x F p)) = c F p.1 p.2 := by
  change ψ F _ = _
  rw [ψ_C, f_x]

end DartLean.R_205
