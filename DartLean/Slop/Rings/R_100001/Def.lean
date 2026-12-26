module

public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Triangular.TriangularSocle
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # A left nonsingular ring with a singular corner

For a division ring `A`, any ring `B` and an `(A, B)`-bimodule `N` containing an element `n₀` with
`n₀ b = 0 ⇒ b = 0` (e.g. `N = B`, `n₀ = 1`), the triangular ring `R = [[A, N], [0, B]]` is **left
nonsingular, whatever `B` is** (`Triangular.isLeftNonsingular_of_faithful`).

The proof only uses the first row: every `[[a₀, m₀], [0, 0]]` generates the left ideal
`{[[c a₀, c m₀], [0, 0]] : c ∈ A}`, which meets `l(x)` trivially as soon as `[[a₀, m₀], [0, 0]] · x ≠ 0`
(`A` is a division ring).  For `x = [[a, n], [0, b]] ≠ 0` one of `e₁₁ x = [[a, n], [0, 0]]` and
`[[0, n₀], [0, 0]] x = [[0, n₀ b], [0, 0]]` is nonzero.

With `A = ℝ` and `B = N = ℝ[x]/(x²)` (`R_49`), the corner `e₂₂ R e₂₂ ≅ R_49` is not left
nonsingular, so left nonsingularity does not pass to arbitrary (non-full) corners: `¬ MP_7 P_73`. -/

universe u

namespace DartLean

namespace Triangular

variable {A B N : Type*} [DivisionRing A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- A nonzero first-row matrix `g` with `g x ≠ 0` witnesses that `l(x)` is not essential. -/
theorem not_isEssential_of_mul_ne_zero {x : Triangular A B N} (a₀ : A) (m₀ : N)
    (hgx : mk a₀ 0 m₀ * x ≠ 0) : ¬ IsEssential (leftAnnihilator {x}) := by
  intro hess
  have hg : (mk a₀ 0 m₀ : Triangular A B N) ≠ 0 := fun h => hgx (by rw [h, zero_mul])
  refine hess (Submodule.span _ {mk a₀ 0 m₀}) (by simpa using hg)
    ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy2
  rw [mem_leftAnnihilator_singleton, smul_eq_mul] at hy1
  rw [smul_eq_mul, mul_mk_zero]
  by_cases hc : r.fst.1 = 0
  · rw [hc]; simp
  · exfalso
    apply hgx
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = mk a b n := ⟨_, _, _, (mk_fst_snd x).symm⟩
    rw [mul_mk_zero, mk_mul_mk] at hy1
    rw [mk_mul_mk]
    obtain ⟨h1, -, h3⟩ := mk_eq_mk_iff.mp (hy1.trans mk_zero_zero_zero.symm)
    refine (mk_eq_mk_iff.mpr ⟨?_, zero_mul b, ?_⟩).trans mk_zero_zero_zero
    · rw [mul_assoc] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc
    · rw [mul_smul, ← smul_comm _ (MulOpposite.op b), ← smul_add] at h3
      exact (smul_eq_zero.mp h3).resolve_left hc

/-- **`[[A, N], [0, B]]` is left nonsingular** for a division ring `A`, *any* ring `B`, and a
bimodule `N` with an element `n₀` whose right annihilator in `B` is `0`. -/
theorem isLeftNonsingular_of_faithful (n₀ : N)
    (hn₀ : ∀ b : B, (MulOpposite.op b : Bᵐᵒᵖ) • n₀ = 0 → b = 0) :
    IsLeftNonsingular (Triangular A B N) := by
  intro x hx
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = mk a b n := ⟨_, _, _, (mk_fst_snd x).symm⟩
  by_contra hx0
  by_cases h1 : (mk 1 0 0 : Triangular A B N) * mk a b n = 0
  · refine not_isEssential_of_mul_ne_zero 0 n₀ (fun h2 => hx0 ?_) hx
    rw [mk_mul_mk] at h1 h2
    obtain ⟨ha, -, hn⟩ := mk_eq_mk_iff.mp (h1.trans mk_zero_zero_zero.symm)
    obtain ⟨-, -, hb⟩ := mk_eq_mk_iff.mp (h2.trans mk_zero_zero_zero.symm)
    simp only [one_mul, one_smul, smul_zero, add_zero] at ha hn
    simp only [zero_smul, zero_add] at hb
    rw [ha, hn, hn₀ b hb, mk_zero_zero_zero]
  · exact not_isEssential_of_mul_ne_zero 1 0 h1 hx

end Triangular

/-! ### The witness `[[ℝ, R_49], [0, R_49]]` -/

/-- `[[ℝ, ℝ[x]/(x²)], [0, ℝ[x]/(x²)]]`. -/
abbrev R_100001 : Type := Triangular ℝ R_49 R_49

theorem P_73_left_R_100001 : P_73.left R_100001 :=
  Triangular.isLeftNonsingular_of_faithful (1 : R_49) fun b hb => by
    simpa using hb

end DartLean
