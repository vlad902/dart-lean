module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_164.Def
public import DartLean.Slop.Distributive.PreValuationDistributive
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import DartLean.RingProperties.P_43.Def

@[expose] public section

/-! # `R_164`: ring-property facts

Proofs of `P_m` facts about `R_164` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_164 : P_1 R_164 := ⟨⟨mul_comm⟩⟩

end

section

/-- `ℤ[X]/(X², 4X, 8)` has 32 elements. -/
@[dart_ring_property]
theorem P_43_R_164 : P_43 R_164 := Finite.of_fintype R_164

end

section

/-! ### `RING_000164 = ℤ[X]/(X², 4X, 8)` is Armendariz (`PROP_000155`)

`R_164 = ℤ/8 ⊕ (ℤ/4)·X` embeds in the chain ring `A = (ℤ/8)[s]/(s² − 2) = ℤ[√2]/(8)` by
`a + bX ↦ a + 2b·s`: indeed `(2s)² = 8 = 0` and `4·2s = 0`, and `a + 2b·s = 0` forces `a = 0`,
`2b ≡ 0 (mod 8)`, i.e. `b = 0` in `ℤ/4`.  `A = ℤ_2[√2]/(√2)⁶` is a chain ring (every element is
`sᵏ·unit`: a nonunit `x + ys` has `x` even, so equals `s·(y + (x/2)s)`, and `s⁶ = 0`), hence
Armendariz (`P_155_of_preValuationRing`, via distributivity, `T_423`).  Armendariz passes to
subrings.

This replaces the planned reduction to `𝔽₂[e]/(e²)` by a
single embedding. -/

namespace R_164

/-- `A = (ℤ/8)[s]/(s² − 2)`. -/
abbrev A := QuadraticAlgebra (ZMod 8) 2 0

/-- The uniformizer `s = √2`. -/
def s : A := ⟨0, 1⟩

theorem s_pow_six : s ^ 6 = 0 := by decide

/-- Every element of `A` is a unit or a multiple of `s`. -/
theorem isUnit_or_dvd (z : A) : (∃ c : A, z * c = 1) ∨ ∃ c : A, z = s * c := by
  obtain ⟨x, y⟩ := z
  revert x y
  have key : ∀ x y : ZMod 8, (∃ c d : ZMod 8, (⟨x, y⟩ : A) * ⟨c, d⟩ = 1) ∨
      ∃ c d : ZMod 8, (⟨x, y⟩ : A) = s * ⟨c, d⟩ := by decide
  intro x y
  rcases key x y with ⟨c, d, h⟩ | ⟨c, d, h⟩
  · exact Or.inl ⟨⟨c, d⟩, h⟩
  · exact Or.inr ⟨⟨c, d⟩, h⟩

theorem exists_pow_mul (z : A) : ∃ (k : ℕ) (u : A), IsUnit u ∧ z = s ^ k * u := by
  have key : ∀ m : ℕ, ∀ z : A, (∃ (k : ℕ) (u : A), IsUnit u ∧ z = s ^ k * u) ∨
      ∃ w, z = s ^ m * w := by
    intro m
    induction m with
    | zero => exact fun z => Or.inr ⟨z, by simp⟩
    | succ m ih =>
      intro z
      rcases ih z with h | ⟨w, rfl⟩
      · exact Or.inl h
      rcases isUnit_or_dvd w with ⟨c, hc⟩ | ⟨c, rfl⟩
      · exact Or.inl ⟨m, w, IsUnit.of_mul_eq_one _ hc, rfl⟩
      · exact Or.inr ⟨c, by rw [pow_succ, mul_assoc]⟩
  rcases key 6 z with h | ⟨w, rfl⟩
  · exact h
  · exact ⟨6, 1, isUnit_one, by rw [s_pow_six, zero_mul, zero_mul]⟩

instance : PreValuationRing A := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨k, u, hu, rfl⟩ := exists_pow_mul a
  obtain ⟨l, v, hv, rfl⟩ := exists_pow_mul b
  rcases le_total k l with hkl | hlk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    refine ⟨↑hu.unit⁻¹ * s ^ d * v, Or.inl ?_⟩
    calc s ^ k * u * (↑hu.unit⁻¹ * s ^ d * v) = s ^ k * (u * ↑hu.unit⁻¹) * s ^ d * v := by ring
      _ = s ^ (k + d) * v := by rw [hu.mul_val_inv, mul_one, pow_add]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
    refine ⟨↑hv.unit⁻¹ * s ^ d * u, Or.inr ?_⟩
    calc s ^ l * v * (↑hv.unit⁻¹ * s ^ d * u) = s ^ l * (v * ↑hv.unit⁻¹) * s ^ d * u := by ring
      _ = s ^ (l + d) * u := by rw [hv.mul_val_inv, mul_one, pow_add]

theorem P_155_A : P_155 A := P_155_of_preValuationRing A

/-- The embedding `R_164 → A`, `a + bX ↦ a + 2b·s`. -/
def emb (z : R_164) : A := ⟨z.fst, 2 * ((z.snd.val : ℕ) : ZMod 8)⟩

theorem emb_one : emb 1 = 1 := by decide
theorem emb_mul : ∀ x y : R_164, emb (x * y) = emb x * emb y := by decide
theorem emb_zero : emb 0 = 0 := by decide
theorem emb_add : ∀ x y : R_164, emb (x + y) = emb x + emb y := by decide
theorem emb_injective : Function.Injective emb := by
  have : ∀ x y : R_164, emb x = emb y → x = y := by decide
  exact fun x y h => this x y h

/-- `emb` as a ring hom. -/
def embHom : R_164 →+* A where
  toFun := emb
  map_one' := emb_one
  map_mul' := emb_mul
  map_zero' := emb_zero
  map_add' := emb_add

end R_164

open R_164 Polynomial in
/-- **`RING_000164` is Armendariz** (`PROP_000155`): a subring of the chain ring `ℤ[√2]/(8)`. -/
@[dart_ring_property]
theorem P_155_R_164 : P_155 R_164 := by
  intro f g hfg i j
  apply emb_injective
  have h := P_155_A (f.map embHom) (g.map embHom)
    (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]) i j
  rw [coeff_map, coeff_map, ← map_mul] at h
  exact h.trans emb_zero.symm

end

end DartLean
