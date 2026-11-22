module

public import DartLean.Slop.Rings.R_161.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # DART `RING_000161`: a strictly descending chain of idempotents

A sequence of idempotents `f₀, f₁, …` with `f (n+1) f n = f n f (n+1) = f (n+1)` and
`f n ≠ f (n+1)` makes a ring neither left nor right Artinian and, if left self-injective,
uncountable (`not_isArtinianRing_of_chain`, `not_countable_of_chain`, in
`DartLean/Slop/Injectivity/SelfInjectiveOrthogonal.lean`).

Here the chain is `F v = ι v (E_{i₀ i₀})`, the diagonal matrix unit of `M_{n_v}(D)` at the
index `i₀ = (⋯((*, 0), 0) ⋯, 0)`; under the block-diagonal embedding `E_{i₀ i₀}` becomes
`Σ_b E_{(i₀,b)(i₀,b)} ≥ E_{(i₀,0)(i₀,0)}`, strictly since `k v ≥ 2`.  Its rank is `1 / n_v`
(von Neumann's descending chain witnessing "case ∞", i.e. failure of the DCC), and `F 0 = 1`.
-/

namespace DartLean


namespace R_161

open RankCompletion Matrix

universe u

variable (prm : R_161.Param.{u})

/-- The idempotent `E_v ∈ M_{n_v}(D)`: `E_0 = 1`, `E_{v+1} = diag(E_v, 0, …, 0)`. -/
noncomputable def Emat : ∀ v, Mat prm.k prm.D v
  | 0 => 1
  | v + 1 => blockDiagonal (Pi.single (⟨0, zero_lt_k prm v⟩ : Fin (prm.k v)) (Emat v))

theorem Emat_succ (v : ℕ) : Emat prm (v + 1) =
    blockDiagonal (Pi.single (⟨0, zero_lt_k prm v⟩ : Fin (prm.k v)) (Emat prm v)) := rfl

theorem Emat_idem : ∀ v, IsIdempotentElem (Emat prm v)
  | 0 => by change (1 : Mat prm.k prm.D 0) * 1 = 1; rw [mul_one]
  | v + 1 => by
      change Emat prm (v + 1) * Emat prm (v + 1) = Emat prm (v + 1)
      rw [Emat_succ, ← blockDiagonal_mul]
      congr 1
      funext b
      by_cases hb : b = ⟨0, zero_lt_k prm v⟩
      · subst hb; simp only [Pi.single_eq_same]; exact (Emat_idem v).eq
      · simp [Pi.single_eq_of_ne hb]

theorem Emat_ne_zero : ∀ v, Emat prm v ≠ 0
  | 0 => one_ne_zero
  | v + 1 => by
      rw [Emat_succ]
      intro h
      rw [← blockDiagonal_zero] at h
      have := congrFun (blockDiagonal_injective h) ⟨0, zero_lt_k prm v⟩
      simp only [Pi.single_eq_same, Pi.zero_apply] at this
      exact Emat_ne_zero v this

theorem Emat_mul_step (v : ℕ) :
    Emat prm (v + 1) * step prm.k prm.D v (Emat prm v) = Emat prm (v + 1) ∧
      step prm.k prm.D v (Emat prm v) * Emat prm (v + 1) = Emat prm (v + 1) := by
  rw [step_eq, Emat_succ, ← blockDiagonal_mul, ← blockDiagonal_mul]
  constructor <;> congr 1 <;> funext b <;>
    by_cases hb : b = ⟨0, zero_lt_k prm v⟩
  · subst hb; simp only [Pi.single_eq_same]; exact (Emat_idem prm v).eq
  · simp [Pi.single_eq_of_ne hb]
  · subst hb; simp only [Pi.single_eq_same]; exact (Emat_idem prm v).eq
  · simp [Pi.single_eq_of_ne hb]

theorem Emat_ne_step (v : ℕ) : Emat prm (v + 1) ≠ step prm.k prm.D v (Emat prm v) := by
  rw [step_eq, Emat_succ]
  intro h
  have h1 : (⟨1, prm.hk v⟩ : Fin (prm.k v)) ≠ ⟨0, zero_lt_k prm v⟩ := by
    intro h'; simp [Fin.ext_iff] at h'
  have := congrFun (blockDiagonal_injective h) ⟨1, prm.hk v⟩
  simp only [Pi.single_eq_of_ne h1] at this
  exact Emat_ne_zero prm v this.symm

/-- The chain `F v = ι v (E_v) ∈ RC k D`. -/
noncomputable def F (v : ℕ) : RC prm.k prm.D := RankCompletion.ι prm.k prm.D v (Emat prm v)

theorem F_idem (v : ℕ) : IsIdempotentElem (F prm v) := by
  change F prm v * F prm v = F prm v
  rw [F, ← map_mul, (Emat_idem prm v).eq]

theorem F_zero : F prm 0 = 1 := map_one _

theorem F_eq_step (v : ℕ) :
    F prm v = RankCompletion.ι prm.k prm.D (v + 1) (step prm.k prm.D v (Emat prm v)) := by
  rw [F, ← trans_succ, ι_trans]

theorem F_succ_mul (v : ℕ) : F prm (v + 1) * F prm v = F prm (v + 1) := by
  rw [F_eq_step prm v, F, ← map_mul, (Emat_mul_step prm v).1]

theorem F_mul_succ (v : ℕ) : F prm v * F prm (v + 1) = F prm (v + 1) := by
  rw [F_eq_step prm v, F, ← map_mul, (Emat_mul_step prm v).2]

theorem F_ne_succ (v : ℕ) : F prm v ≠ F prm (v + 1) := by
  rw [F_eq_step prm v, F]
  exact fun h ↦ Emat_ne_step prm v (RankCompletion.ι_injective prm.k prm.D (v + 1) h).symm

theorem F_one_ne_zero : F prm 1 ≠ 0 := fun h ↦ F_ne_succ prm 1 (by
  rw [← F_succ_mul prm 1, h, mul_zero])

theorem F_one_ne_one : F prm 1 ≠ 1 := fun h ↦ F_ne_succ prm 0 (by rw [F_zero, h])

end R_161

end DartLean
