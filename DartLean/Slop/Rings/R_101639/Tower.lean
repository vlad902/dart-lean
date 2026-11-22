module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-! # R_101639: the finite-dimensional stages `B n`

Fix a field `K`.  For a finite-dimensional `K`-algebra `B` with an augmentation `ε : B → K`, let
`Slot K B ε = Hom_K(B, K)` with

* the left `B`-action through `ε`: `b • μ = ε b • μ`;
* the right `B`-action `(μ ⋆ b) c = μ (b c)` (the dual of the left regular module).

The next stage is the trivial extension `B ⋉ Slot K B ε`, i.e. the triangular algebra
`{[[ε b, μ], [0, b]]}`, augmented by `ε ∘ fst`.  Starting from `B 0 = K` this gives the tower
`B (n+1) = B n ⋉ Hom_K(B n, K)` with surjections `π n : B (n+1) → B n`.

This is the coalgebra construction `C ↦ C∨` of M. C. Iovanov, *The generating condition for
coalgebras*, arXiv:1110.1537, §4, dualised and with a single glued piece per step: the piece is
the injective cogenerator `Hom_K(B n, K)` of the finite-dimensional right `B n`-modules, attached
with the trivial left coaction (`A_M = K`), instead of one piece per indecomposable comodule. -/

namespace DartLean

namespace R_101639

variable (K : Type) [Field K]

section Slot

variable (B : Type) [Ring B] [Algebra K B]

/-- `Hom_K(B, K)`, as a `B`-bimodule with left action through the augmentation `ε` and right action
dual to left multiplication. -/
def Slot (_ε : B →ₐ[K] K) : Type := B →ₗ[K] K

variable (ε : B →ₐ[K] K)

instance : AddCommGroup (Slot K B ε) := inferInstanceAs (AddCommGroup (B →ₗ[K] K))

instance : Module K (Slot K B ε) := inferInstanceAs (Module K (B →ₗ[K] K))

instance : FunLike (Slot K B ε) B K := inferInstanceAs (FunLike (B →ₗ[K] K) B K)

instance [FiniteDimensional K B] : FiniteDimensional K (Slot K B ε) :=
  inferInstanceAs (FiniteDimensional K (B →ₗ[K] K))

variable {K B ε}

/-- View a functional as an element of `Slot`. -/
def Slot.of (f : B →ₗ[K] K) : Slot K B ε := f

/-- The underlying functional. -/
def Slot.toDual (μ : Slot K B ε) : B →ₗ[K] K := μ

@[simp] theorem Slot.toDual_apply (μ : Slot K B ε) (c : B) : μ.toDual c = μ c := rfl

@[simp] theorem Slot.of_apply (f : B →ₗ[K] K) (c : B) : (Slot.of f : Slot K B ε) c = f c := rfl

@[ext] theorem Slot.ext {μ ν : Slot K B ε} (h : ∀ c, μ c = ν c) : μ = ν :=
  LinearMap.ext (f := (μ : B →ₗ[K] K)) h

@[simp] theorem Slot.add_apply (μ ν : Slot K B ε) (c : B) : (μ + ν) c = μ c + ν c := rfl

@[simp] theorem Slot.zero_apply (c : B) : (0 : Slot K B ε) c = 0 := rfl

@[simp] theorem Slot.smul_apply (k : K) (μ : Slot K B ε) (c : B) : (k • μ) c = k * μ c := rfl

@[simp] theorem Slot.neg_apply (μ : Slot K B ε) (c : B) : (-μ) c = -μ c := rfl

@[simp] theorem Slot.sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Slot K B ε) (c : B) :
    (∑ i ∈ s, μ i) c = ∑ i ∈ s, μ i c :=
  LinearMap.sum_apply (f := (μ : ι → B →ₗ[K] K)) s c

theorem Slot.map_add (μ : Slot K B ε) (c d : B) : μ (c + d) = μ c + μ d :=
  LinearMap.map_add (μ : B →ₗ[K] K) c d

theorem Slot.map_smul (μ : Slot K B ε) (k : K) (c : B) : μ (k • c) = k * μ c :=
  LinearMap.map_smul (μ : B →ₗ[K] K) k c

theorem Slot.map_zero (μ : Slot K B ε) : μ 0 = 0 :=
  LinearMap.map_zero (μ : B →ₗ[K] K)

/-- Left action of `B` through the augmentation. -/
instance : Module B (Slot K B ε) := Module.compHom (Slot K B ε) (ε : B →+* K)

theorem Slot.lsmul_def (b : B) (μ : Slot K B ε) : b • μ = ε b • μ := rfl

/-- The right action: `(μ ⋆ b) c = μ (b c)`. -/
def Slot.rsmul (b : B) (μ : Slot K B ε) : Slot K B ε :=
  Slot.of (μ.toDual.comp (LinearMap.mulLeft K b))

@[simp] theorem Slot.rsmul_apply (b : B) (μ : Slot K B ε) (c : B) :
    Slot.rsmul b μ c = μ (b * c) := rfl

instance : Module Bᵐᵒᵖ (Slot K B ε) where
  smul b μ := Slot.rsmul b.unop μ
  one_smul μ := Slot.ext fun c => by
    change μ ((1 : Bᵐᵒᵖ).unop * c) = μ c
    rw [MulOpposite.unop_one, one_mul]
  mul_smul x y μ := Slot.ext fun c => by
    change μ ((x * y).unop * c) = μ (y.unop * (x.unop * c))
    rw [MulOpposite.unop_mul, mul_assoc]
  smul_zero b := Slot.ext fun c => rfl
  smul_add b μ ν := Slot.ext fun c => rfl
  add_smul x y μ := Slot.ext fun c => by
    change μ ((x + y).unop * c) = μ (x.unop * c) + μ (y.unop * c)
    rw [MulOpposite.unop_add, add_mul, Slot.map_add]
  zero_smul μ := Slot.ext fun c => by
    change μ ((0 : Bᵐᵒᵖ).unop * c) = 0
    rw [MulOpposite.unop_zero, zero_mul, Slot.map_zero]

theorem Slot.op_smul_def (b : B) (μ : Slot K B ε) : MulOpposite.op b • μ = Slot.rsmul b μ := rfl

instance : SMulCommClass B Bᵐᵒᵖ (Slot K B ε) where
  smul_comm _ _ _ := Slot.ext fun _ => rfl

instance : IsScalarTower K B (Slot K B ε) where
  smul_assoc k b μ := Slot.ext fun d => by
    change ε (k • b) * μ d = k * (ε b * μ d)
    rw [map_smul, smul_eq_mul, mul_assoc]

instance : IsScalarTower K Bᵐᵒᵖ (Slot K B ε) where
  smul_assoc k b μ := Slot.ext fun d => by
    change μ ((k • b).unop * d) = k * μ (b.unop * d)
    rw [MulOpposite.unop_smul, smul_mul_assoc, Slot.map_smul]

end Slot

/-- A finite-dimensional augmented `K`-algebra. -/
structure Stage where
  /-- The carrier. -/
  B : Type
  [ring : Ring B]
  [alg : Algebra K B]
  [fin : FiniteDimensional K B]
  /-- The augmentation. -/
  ε : B →ₐ[K] K

attribute [instance] Stage.ring Stage.alg Stage.fin

variable {K} in
/-- One gluing step: `B ↦ B ⋉ Hom_K(B, K)`. -/
noncomputable def Stage.next (S : Stage K) : Stage K where
  B := TrivSqZeroExt S.B (Slot K S.B S.ε)
  fin := inferInstanceAs (FiniteDimensional K (S.B × Slot K S.B S.ε))
  ε := S.ε.comp (TrivSqZeroExt.fstHom K S.B (Slot K S.B S.ε))

/-- The tower: `stage 0 = K`, `stage (n+1) = (stage n).next`. -/
noncomputable def stage : ℕ → Stage K
  | 0 => { B := K, ε := AlgHom.id K K }
  | n + 1 => (stage n).next

/-- The `n`-th stage `B n`. -/
abbrev B (n : ℕ) : Type := (stage K n).B

/-- The augmentation of `B n`. -/
noncomputable abbrev ε (n : ℕ) : B K n →ₐ[K] K := (stage K n).ε

/-- The slot space glued at step `n + 1`: `Hom_K(B n, K)`. -/
abbrev SlotN (n : ℕ) : Type := Slot K (B K n) (ε K n)

variable {K}

/-- `B (n+1)` as a pair `(b, μ)`. -/
noncomputable def mk (n : ℕ) (b : B K n) (μ : SlotN K n) : B K (n + 1) :=
  (show TrivSqZeroExt (B K n) (SlotN K n) from (b, μ))

/-- First component (`π n`). -/
def fst {n : ℕ} (x : B K (n + 1)) : B K n :=
  TrivSqZeroExt.fst (show TrivSqZeroExt (B K n) (SlotN K n) from x)

/-- Second component. -/
def snd {n : ℕ} (x : B K (n + 1)) : SlotN K n :=
  TrivSqZeroExt.snd (show TrivSqZeroExt (B K n) (SlotN K n) from x)

@[simp] theorem fst_mk (n : ℕ) (b : B K n) (μ : SlotN K n) : fst (mk n b μ) = b := rfl

@[simp] theorem snd_mk (n : ℕ) (b : B K n) (μ : SlotN K n) : snd (mk n b μ) = μ := rfl

theorem mk_fst_snd {n : ℕ} (x : B K (n + 1)) : mk n (fst x) (snd x) = x := rfl

theorem ext_iff' {n : ℕ} {x y : B K (n + 1)} : x = y ↔ fst x = fst y ∧ snd x = snd y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by rw [← mk_fst_snd x, ← mk_fst_snd y, h.1, h.2]⟩

@[simp] theorem fst_mul {n : ℕ} (x y : B K (n + 1)) : fst (x * y) = fst x * fst y := rfl

@[simp] theorem snd_mul {n : ℕ} (x y : B K (n + 1)) :
    snd (x * y) = ε K n (fst x) • snd y + Slot.rsmul (fst y) (snd x) := rfl

@[simp] theorem fst_add {n : ℕ} (x y : B K (n + 1)) : fst (x + y) = fst x + fst y := rfl

@[simp] theorem snd_add {n : ℕ} (x y : B K (n + 1)) : snd (x + y) = snd x + snd y := rfl

@[simp] theorem fst_smul {n : ℕ} (k : K) (x : B K (n + 1)) : fst (k • x) = k • fst x := rfl

@[simp] theorem snd_smul {n : ℕ} (k : K) (x : B K (n + 1)) : snd (k • x) = k • snd x := rfl

@[simp] theorem fst_zero {n : ℕ} : fst (0 : B K (n + 1)) = 0 := rfl

@[simp] theorem snd_zero {n : ℕ} : snd (0 : B K (n + 1)) = 0 := rfl

@[simp] theorem fst_one {n : ℕ} : fst (1 : B K (n + 1)) = 1 := rfl

@[simp] theorem snd_one {n : ℕ} : snd (1 : B K (n + 1)) = 0 := rfl

theorem ε_succ {n : ℕ} (x : B K (n + 1)) : ε K (n + 1) x = ε K n (fst x) := rfl

theorem ε_zero (x : B K 0) : ε K 0 x = (show K from x) := rfl

variable (K) in
/-- The projection `π n : B (n+1) → B n`. -/
noncomputable def π (n : ℕ) : B K (n + 1) →ₐ[K] B K n :=
  TrivSqZeroExt.fstHom K (B K n) (SlotN K n)

@[simp] theorem π_apply {n : ℕ} (x : B K (n + 1)) : π K n x = fst x := rfl

/-- An element of `B n` with nonzero augmentation is a unit. -/
theorem isUnit_of_ε_ne_zero : ∀ {n : ℕ} {x : B K n}, ε K n x ≠ 0 → IsUnit x
  | 0, x, h => by
    change IsUnit (show K from x)
    exact isUnit_iff_ne_zero.mpr h
  | n + 1, x, h => by
    have hf : IsUnit (fst x) := isUnit_of_ε_ne_zero (n := n) h
    exact (TrivSqZeroExt.isUnit_iff_isUnit_fst
      (x := (show TrivSqZeroExt (B K n) (SlotN K n) from x))).mpr hf

end R_101639

end DartLean
