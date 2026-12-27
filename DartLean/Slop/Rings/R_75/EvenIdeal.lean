module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Quaternion

namespace DartLean

namespace R_75

/-! # The ideal `P = (1 + i)·𝓗 ⊆ ℍ[ℤ]` and its duals

`L = ℍ[ℤ]` (Lipschitz) sits inside the Hurwitz order `𝓗 = L + Lw`, `w = (1 + i + j + k)/2`.
`P = (1 + i)𝓗 = {x ∈ L | re + i + j + k ≡ 0 (mod 2)}` (`evenIdeal`) is a left ideal of `L`
(index `2`) and a left `𝓗`-module.  Write `W = 2w = 1 + i + j + k ∈ L`.

* `W·y ∈ 2L ⟺ y ∈ P`, and for `a ∈ P`, `W a = 2 a'` with `a' ∈ P` (`a' = w a`).
* **Every `L`-linear `f : P → L` maps `P` into `P`** (`map_mem`): `W f(a) = f(W a) = 2 f(a')`.
* Products of two elements of `P` have all four coordinates of the same parity (`P² = 2𝓗`), and
  `1 + i ∈ P` does not.

Hence `P` is not projective (`not_projective`; a dual basis would put `P ⊆ P·P`), and `P` is not a
generator (every map `Pⁿ → L` lands in `P`).  Only `L`-linearity and integer arithmetic are used;
the parity identities are checked in `ZMod 2`. -/

/-- `2 ∣ n` as a statement in `ZMod 2`. -/
theorem two_dvd_iff_cast (n : ℤ) : 2 ∣ n ↔ ((n : ZMod 2) = 0) :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).symm

/-- The coordinate-sum parity condition. -/
def EvenSum (x : Quaternion ℤ) : Prop := 2 ∣ x.re + x.imI + x.imJ + x.imK

/-- All four coordinates have the same parity (the image of `2𝓗` in `L`). -/
def AllSame (x : Quaternion ℤ) : Prop :=
  2 ∣ x.re - x.imI ∧ 2 ∣ x.re - x.imJ ∧ 2 ∣ x.re - x.imK

theorem key_smul : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2, b0 + b1 + b2 + b3 = 0 →
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) + (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) + (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) = 0 := by
  decide

theorem key_mul : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2, a0 + a1 + a2 + a3 = 0 →
    b0 + b1 + b2 + b3 = 0 →
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) - (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) = 0 ∧
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) - (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) = 0 ∧
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) - (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) = 0 := by
  decide

theorem evenSum_mul {c x : Quaternion ℤ} (hx : EvenSum x) : EvenSum (c * x) := by
  unfold EvenSum at *
  rw [two_dvd_iff_cast] at hx ⊢
  simp only [re_mul, imI_mul, imJ_mul, imK_mul]
  push_cast at hx ⊢
  exact key_smul _ _ _ _ _ _ _ _ hx

theorem allSame_mul {x y : Quaternion ℤ} (hx : EvenSum x) (hy : EvenSum y) : AllSame (x * y) := by
  unfold EvenSum at hx hy
  unfold AllSame
  rw [two_dvd_iff_cast] at hx hy
  rw [two_dvd_iff_cast, two_dvd_iff_cast, two_dvd_iff_cast]
  simp only [re_mul, imI_mul, imJ_mul, imK_mul]
  push_cast at hx hy ⊢
  exact key_mul _ _ _ _ _ _ _ _ hx hy

theorem allSame_add {x y : Quaternion ℤ} (hx : AllSame x) (hy : AllSame y) : AllSame (x + y) := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  simp only [AllSame, re_add, imI_add, imJ_add, imK_add]
  omega

theorem allSame_zero : AllSame 0 := by simp [AllSame]

/-- **`P = (1 + i)𝓗`**, the left ideal `{x ∈ ℍ[ℤ] | re + i + j + k even}`. -/
def evenIdeal : Ideal (Quaternion ℤ) where
  carrier := {x | EvenSum x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, EvenSum, re_add, imI_add, imJ_add, imK_add] at *
    omega
  zero_mem' := by simp [EvenSum]
  smul_mem' c x hx := evenSum_mul hx

theorem mem_evenIdeal {x : Quaternion ℤ} : x ∈ evenIdeal ↔ EvenSum x := Iff.rfl

/-- `W = 1 + i + j + k`. -/
def W : Quaternion ℤ := ⟨1, 1, 1, 1⟩

theorem evenSum_of_W_mul {y : Quaternion ℤ} (h : 2 ∣ (W * y).re) : EvenSum y := by
  simp only [W, re_mul, one_mul] at h
  unfold EvenSum
  omega

theorem exists_half_W_mul {a : Quaternion ℤ} (ha : EvenSum a) :
    ∃ a' : Quaternion ℤ, EvenSum a' ∧ 2 * a' = W * a := by
  obtain ⟨t, ht⟩ := ha
  refine ⟨⟨t - a.imI - a.imJ - a.imK, t - a.imJ, t - a.imK, t - a.imI⟩, ?_, ?_⟩
  · exact ⟨2 * t - a.imI - a.imJ - a.imK, by ring⟩
  · ext <;> simp [W, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> omega

/-- **Every `L`-linear map `P → L` takes values in `P`.** -/
theorem map_mem (f : evenIdeal →ₗ[Quaternion ℤ] Quaternion ℤ) (a : evenIdeal) :
    EvenSum (f a) := by
  obtain ⟨a', ha', h2⟩ := exists_half_W_mul a.property
  have e1 : f (W • a) = W * f a := f.map_smul W a
  have e2 : f ((2 : Quaternion ℤ) • ⟨a', ha'⟩) = 2 * f ⟨a', ha'⟩ := f.map_smul 2 _
  have heq : W • a = (2 : Quaternion ℤ) • (⟨a', ha'⟩ : evenIdeal) :=
    Subtype.ext (by change W * a.val = 2 * a'; exact h2.symm)
  rw [heq, e2] at e1
  refine evenSum_of_W_mul ⟨(f ⟨a', ha'⟩).re, ?_⟩
  rw [← e1]
  simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat,
    QuaternionAlgebra.imK_ofNat]

theorem one_add_i_mem : EvenSum (⟨1, 1, 0, 0⟩ : Quaternion ℤ) := ⟨1, by norm_num⟩

theorem one_add_i_not_allSame : ¬ AllSame (⟨1, 1, 0, 0⟩ : Quaternion ℤ) := by
  rintro ⟨-, h, -⟩
  norm_num at h

theorem allSame_sum {ι : Type*} (s : Finset ι) (x : ι → Quaternion ℤ)
    (h : ∀ i ∈ s, AllSame (x i)) : AllSame (∑ i ∈ s, x i) :=
  Finset.sum_induction _ AllSame (fun _ _ => allSame_add) allSame_zero h

/-- **`P` is not a projective left `ℍ[ℤ]`-module.** -/
theorem not_projective : ¬ Module.Projective (Quaternion ℤ) evenIdeal := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  let a : evenIdeal := ⟨⟨1, 1, 0, 0⟩, one_add_i_mem⟩
  have h := congrArg Subtype.val (hs a)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h
  refine one_add_i_not_allSame ?_
  change AllSame a.val
  rw [← h]
  refine allSame_sum _ _ fun k _ => ?_
  rw [Submodule.coe_smul, smul_eq_mul]
  exact allSame_mul (map_mem ((FunLike.evalLinearMap (Quaternion ℤ) (evenIdeal →₀ Quaternion ℤ) k).comp s) a) k.property

/-- **`P` is not a generator**: no linear map `Pⁿ → ℍ[ℤ]` is surjective. -/
theorem not_surjective {n : ℕ} (f : (Fin n → evenIdeal) →ₗ[Quaternion ℤ] Quaternion ℤ) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf 1
  have hsum : f v = ∑ k : Fin n, (f ∘ₗ LinearMap.single (Quaternion ℤ) (fun _ => evenIdeal) k)
      (v k) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    rfl
  have h1 : EvenSum (f v) := by
    rw [hsum]
    exact Finset.sum_induction _ EvenSum
      (fun x y hx hy => (evenIdeal.add_mem (show x ∈ evenIdeal from hx) hy))
      (evenIdeal.zero_mem) fun k _ => map_mem _ _
  rw [hv] at h1
  obtain ⟨t, ht⟩ := h1
  simp at ht
  omega

end R_75

end DartLean
