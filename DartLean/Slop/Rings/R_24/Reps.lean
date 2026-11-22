module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Slop.Rings.R_24.Rep

@[expose] public section

namespace DartLean

namespace R_24

/-! # Four small matrix representations of `RING_000024`

`R_24.exists_lift` turns any triple of matrices satisfying four finite identities into a
homomorphism out of `R_24`.  Four "path-algebra" triples of nilpotent matrix units suffice to
separate everything DART's `RING_000024` cells need:

| rep | `x, y, z` | separates |
|---|---|---|
| `repA` | `E₀₁, E₁₂, 0` | `xy ≠ 0`, `xy ≠ yz`, `x ≠ 0` |
| `repB` | `0, E₀₁, E₁₂` | `yz ≠ 0` |
| `repC` | `E₂₁, E₃₂, E₁₀` | `yxz ≠ 0` |
| `repD` | `E₀₁, 0, E₁₂` | `xz ∉ R·x`, since `(M · E₀₁)₀₂ = 0` for every `M` |

All four are strictly "graded" chains, so every threefold product of generators already vanishes
except `y·x·z ↦ E₃₀` in `repC`; the `exists_lift` hypotheses are then `decide`able. -/

open Matrix

/-- `E₀₁` in `M₃(𝔽₂)`. -/
def m3_01 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
/-- `E₁₂` in `M₃(𝔽₂)`. -/
def m3_12 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 0, 0, 1; 0, 0, 0]

/-- `E₂₁` in `M₄(𝔽₂)`. -/
def m4_21 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0,0,0,0; 0,0,0,0; 0,1,0,0; 0,0,0,0]
/-- `E₃₂` in `M₄(𝔽₂)`. -/
def m4_32 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,1,0]
/-- `E₁₀` in `M₄(𝔽₂)`. -/
def m4_10 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,0,0]

theorem exists_repA :
    ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2),
      ψ (gen 0) = m3_01 ∧ ψ (gen 1) = m3_12 ∧ ψ (gen 2) = 0 := by
  obtain ⟨ψ, hψ⟩ := DartLean.R_24.exists_lift (g := ![m3_01, m3_12, 0]) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨ψ, hψ 0, hψ 1, hψ 2⟩

theorem exists_repB :
    ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2),
      ψ (gen 0) = 0 ∧ ψ (gen 1) = m3_01 ∧ ψ (gen 2) = m3_12 := by
  obtain ⟨ψ, hψ⟩ := DartLean.R_24.exists_lift (g := ![0, m3_01, m3_12]) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨ψ, hψ 0, hψ 1, hψ 2⟩

theorem exists_repC :
    ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2),
      ψ (gen 0) = m4_21 ∧ ψ (gen 1) = m4_32 ∧ ψ (gen 2) = m4_10 := by
  obtain ⟨ψ, hψ⟩ := DartLean.R_24.exists_lift (g := ![m4_21, m4_32, m4_10]) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨ψ, hψ 0, hψ 1, hψ 2⟩

theorem exists_repD :
    ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2),
      ψ (gen 0) = m3_01 ∧ ψ (gen 1) = 0 ∧ ψ (gen 2) = m3_12 := by
  obtain ⟨ψ, hψ⟩ := DartLean.R_24.exists_lift (g := ![m3_01, 0, m3_12]) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨ψ, hψ 0, hψ 1, hψ 2⟩

/-! ### The separations -/

theorem gen_zero_ne_zero : gen 0 ≠ 0 := by
  obtain ⟨ψ, h0, -, -⟩ := exists_repA
  intro h
  have : m3_01 = 0 := by rw [← h0, h, map_zero]
  revert this; decide

theorem xy_ne_zero : gen 0 * gen 1 ≠ 0 := by
  obtain ⟨ψ, h0, h1, -⟩ := exists_repA
  intro h
  have : m3_01 * m3_12 = 0 := by rw [← h0, ← h1, ← map_mul, h, map_zero]
  revert this; decide

theorem yz_ne_zero : gen 1 * gen 2 ≠ 0 := by
  obtain ⟨ψ, -, h1, h2⟩ := exists_repB
  intro h
  have : m3_01 * m3_12 = 0 := by rw [← h1, ← h2, ← map_mul, h, map_zero]
  revert this; decide

theorem xy_add_yz_ne_zero : gen 0 * gen 1 + gen 1 * gen 2 ≠ 0 := by
  obtain ⟨ψ, h0, h1, h2⟩ := exists_repA
  intro h
  have hval : ψ (gen 0 * gen 1 + gen 1 * gen 2) = m3_01 * m3_12 := by
    rw [map_add, map_mul, map_mul, h0, h1, h2, mul_zero, add_zero]
  rw [h, map_zero] at hval
  exact absurd hval (by decide)

theorem yxz_ne_zero : gen 1 * gen 0 * gen 2 ≠ 0 := by
  obtain ⟨ψ, h0, h1, h2⟩ := exists_repC
  intro h
  have : m4_32 * m4_21 * m4_10 = 0 := by
    rw [← h0, ← h1, ← h2, ← map_mul, ← map_mul, h, map_zero]
  revert this; decide

/-- `x·z` is **not** in the left ideal `R·x`: for every `M`, `(M · E₀₁)₀₂ = 0`, but
`(E₀₁ · E₁₂)₀₂ = 1`. -/
theorem xz_ne_mul_gen_zero (r : R_24) : gen 0 * gen 2 ≠ r * gen 0 := by
  obtain ⟨ψ, h0, -, h2⟩ := exists_repD
  intro h
  have hmat : m3_01 * m3_12 = ψ r * m3_01 := by
    rw [← h0, ← h2, ← map_mul, h, map_mul, h0]
  have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 2) => M 0 2) hmat
  simp only [Matrix.mul_apply, Fin.sum_univ_three, m3_01, m3_12] at hentry
  revert hentry
  simp

end R_24

end DartLean
