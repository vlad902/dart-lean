module

public import DartLean.Slop.Rings.R_134.Coords
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-! # Uniform dimension of `R_134 = 𝔽₂⟨a,b,c⟩/(a², b², ab, ba, ac, bc, ca - b, cb - a)`

`R_134 = 𝔽₂[c] ⊕ N` with `N = 𝔽₂a ⊕ 𝔽₂b` square-zero; `c` swaps `a` and `b` from the left, and
the right action on `N` is through `c ↦ 0`.

* **Left: `2`.**  `R c = {f(c) : f(0) = 0}` is uniform (it sits in the domain `𝔽₂[c]`), `N` is
  uniform (every nonzero element generates `a + b`), they are independent, and `c · x ∈ Rc ⊕ N`
  for every `x`.
* **Right: `3`.**  `aR = 𝔽₂a` and `bR = 𝔽₂b` are simple, `(1 + c²)R = (1 + c²)𝔽₂[c]` (since
  `1 + c²` kills `N` from the left) is uniform, and `x · c(1 + c²) ∈ (1 + c²)R` for every `x`. -/

namespace R_134

open Polynomial MulOpposite

/-! ### Preliminaries -/

theorem mem_N_iff_toPoly {x : R_134} : x ∈ N ↔ toPoly x = 0 :=
  ⟨toPoly_eq_zero_of_mem_N, mem_N_of_toPoly_eq_zero⟩

theorem evalc_eq_zero_iff {p : Polynomial (ZMod 2)} : evalc p = 0 ↔ p = 0 :=
  ⟨fun h => by rw [← toPoly_evalc p, h, map_zero], fun h => by rw [h, map_zero]⟩

/-- `N · evalc q = 0` when `q(0) = 0`. -/
theorem N_mul_evalc_eq_zero {n : R_134} (hn : n ∈ N) {q : Polynomial (ZMod 2)}
    (hq : q.coeff 0 = 0) : n * evalc q = 0 := by
  rw [mem_N_mul_evalc hn, hq, map_zero, zero_mul]

/-- `1 + c²` kills `N` from the left. -/
theorem evalc_one_add_sq_mul {n : R_134} (hn : n ∈ N) : evalc (1 + X ^ 2) * n = 0 := by
  have ha : evalc (1 + X ^ 2) * a = 0 := by
    rw [map_add, map_one, map_pow, evalc_X, add_mul, one_mul, sq, mul_assoc, c_mul_a, c_mul_b,
      add_self]
  have hb : evalc (1 + X ^ 2) * b = 0 := by
    rw [map_add, map_one, map_pow, evalc_X, add_mul, one_mul, sq, mul_assoc, c_mul_b, c_mul_a,
      add_self]
  obtain ⟨α, β, rfl⟩ := hn
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes, ← Algebra.commutes, mul_assoc,
    mul_assoc, ha, hb, mul_zero, mul_zero, add_zero]

/-- Every nonzero element of `N` generates `z = a + b` from the left. -/
theorem exists_mul_eq_z {n : R_134} (hn : n ∈ N) (hn0 : n ≠ 0) : ∃ r : R_134, r * n = z := by
  rcases N_subset hn with h | h | h | h
  · exact absurd h hn0
  · exact ⟨1 + c, by rw [h, add_mul, one_mul, c_mul_a]; rfl⟩
  · exact ⟨1 + c, by rw [h, add_mul, one_mul, c_mul_b, add_comm]; rfl⟩
  · exact ⟨1, by rw [h, one_mul]; rfl⟩

theorem toPoly_ne_zero_of_not_mem_N {x : R_134} (hx : x ∉ N) : toPoly x ≠ 0 :=
  fun h => hx (mem_N_iff_toPoly.mpr h)

/-! ### Left -/

/-- `Rc = {f(c) : f(0) = 0}`. -/
def Lc : Submodule R_134 R_134 where
  carrier := {x | ∃ p : Polynomial (ZMod 2), x = evalc (X * p)}
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by rw [mul_add, map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r _ ⟨p, rfl⟩
    obtain ⟨m, hm, hr⟩ := eq_evalc_add_of_mem_N r
    refine ⟨toPoly r * p, ?_⟩
    rw [smul_eq_mul]
    conv_lhs => rw [hr]
    rw [add_mul, N_mul_evalc_eq_zero hm (by simp), add_zero, ← map_mul]
    congr 1; ring

theorem isUniform_Lc : IsUniformSubmodule Lc := by
  refine UDC.isUniformSubmodule_of_forall ?_ ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨evalc (X * 1), ⟨1, rfl⟩, ?_⟩
    rw [Ne, evalc_eq_zero_iff]; simp
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hp hq
    rw [Ne, evalc_eq_zero_iff] at hp hq
    refine ⟨evalc (X * q), evalc (X * p), ?_, ?_⟩
    · rw [smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, mul_comm]
    · rw [smul_eq_mul, ← map_mul, Ne, evalc_eq_zero_iff]
      exact mul_ne_zero hq hp

theorem isUniform_Nideal : IsUniformSubmodule (Nideal : Submodule R_134 R_134) := by
  refine UDC.isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · exact (Submodule.ne_bot_iff _).mpr ⟨z, z_mem_N, z_ne_zero⟩
  · obtain ⟨r, hr⟩ := exists_mul_eq_z hx hx0
    obtain ⟨s, hs⟩ := exists_mul_eq_z hy hy0
    exact ⟨r, s, by rw [smul_eq_mul, smul_eq_mul, hr, hs], by rw [smul_eq_mul, hr]; exact z_ne_zero⟩

theorem disjoint_Lc_Nideal : Disjoint Lc (Nideal : Submodule R_134 R_134) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨p, rfl⟩ hN
  have := mem_N_iff_toPoly.mp hN
  rw [toPoly_evalc] at this
  rw [this, map_zero]

end R_134

namespace R_134

open Polynomial MulOpposite

/-! ### Right -/

/-- `𝔽₂n` for `n ∈ {a, b}`, as a right ideal. -/
def lineR (n : R_134) (hn : n ∈ N) : Submodule R_134ᵐᵒᵖ R_134ᵐᵒᵖ where
  carrier := {w | ∃ α : ZMod 2, w.unop = algebraMap (ZMod 2) R_134 α * n}
  add_mem' := by
    rintro _ _ ⟨α, hα⟩ ⟨β, hβ⟩
    exact ⟨α + β, by rw [unop_add, hα, hβ, map_add, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r w ⟨α, hα⟩
    refine ⟨χ₀ r.unop * α, ?_⟩
    rw [smul_eq_mul, unop_mul, hα, mul_assoc, N_mul' hn, ← mul_assoc, ← Algebra.commutes, ← map_mul,
      mul_comm]

theorem isUniform_lineR {n : R_134} (hn : n ∈ N) (hn0 : n ≠ 0) :
    IsUniformSubmodule (lineR n hn) := by
  have hval : ∀ w ∈ lineR n hn, w ≠ 0 → w.unop = n := by
    rintro w ⟨α, hα⟩ hw
    rcases DartLean.SemiArtinianCompletion.zmod2_cases α with h | h
    · exact absurd (unop_injective (by rw [hα, h]; simp)) hw
    · rw [hα, h, map_one, one_mul]
  refine UDC.isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ⟨1, 1, ?_, ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨op n, ⟨1, by simp⟩, by simpa using hn0⟩
  · rw [one_smul, one_smul]; exact unop_injective ((hval x hx hx0).trans (hval y hy hy0).symm)
  · rwa [one_smul]

/-- `(1 + c²)R = (1 + c²)𝔽₂[c]`, as a right ideal. -/
def Wr : Submodule R_134ᵐᵒᵖ R_134ᵐᵒᵖ where
  carrier := {w | ∃ p : Polynomial (ZMod 2), w.unop = evalc ((1 + X ^ 2) * p)}
  add_mem' := by
    rintro _ _ ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [unop_add, hp, hq, mul_add, map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r w ⟨p, hp⟩
    obtain ⟨m, hm, hr⟩ := eq_evalc_add_of_mem_N r.unop
    refine ⟨p * toPoly r.unop, ?_⟩
    have hkill : evalc ((1 + X ^ 2) * p) * m = 0 := by
      rw [mul_comm (1 + X ^ 2) p, map_mul, mul_assoc, evalc_one_add_sq_mul hm, mul_zero]
    rw [smul_eq_mul, unop_mul, hp]
    conv_lhs => rw [hr]
    rw [mul_add, hkill, add_zero, ← map_mul]
    congr 1; ring

theorem isUniform_Wr : IsUniformSubmodule Wr := by
  have h1 : (1 + X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp at this
  refine UDC.isUniformSubmodule_of_forall ?_ ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (evalc ((1 + X ^ 2) * 1)), ⟨1, rfl⟩, ?_⟩
    rw [Ne, op_eq_zero_iff, evalc_eq_zero_iff]; simpa using h1
  · rintro x ⟨p, hp⟩ y ⟨q, hq⟩ hx hy
    have hp0 : evalc ((1 + X ^ 2) * p) ≠ 0 := by rw [← hp]; simpa using hx
    have hq0 : evalc ((1 + X ^ 2) * q) ≠ 0 := by rw [← hq]; simpa using hy
    refine ⟨op (evalc ((1 + X ^ 2) * q)), op (evalc ((1 + X ^ 2) * p)), ?_, ?_⟩
    · apply unop_injective
      rw [smul_eq_mul, unop_mul, smul_eq_mul, unop_mul, unop_op, unop_op, hp, hq, ← map_mul, ← map_mul,
        mul_comm]
    · rw [Ne, ← unop_eq_zero_iff, smul_eq_mul, unop_mul, unop_op, hp, ← map_mul, evalc_eq_zero_iff]
      rw [Ne, evalc_eq_zero_iff] at hp0 hq0
      exact mul_ne_zero hp0 hq0

theorem lineR_le {n : R_134} (hn : n ∈ N) : ∀ w ∈ lineR n hn, w.unop ∈ N := by
  rintro w ⟨α, hα⟩
  rw [hα]; exact algebraMap_mul_mem_N α hn

end R_134

end DartLean
