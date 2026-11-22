module

public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Rings.R_181.Def
public import DartLean.Slop.Rings.R_181.BlockDoublingColumn

@[expose] public section

namespace DartLean

/-! # `RING_000181` (`lim T_{2^n}(ℚ)`) is not semilocal

DART's reason: "`R/J(R)` is not even orthogonally finite".  The diagonal matrix units
`E_{w k, w k}` at the index `w k := (default, 1) ∈ I (k+1)` give an infinite orthogonal family of
nonzero idempotents in `R_181` itself, which already refutes `P_24`
(`SemilocalRefute.not_P_24_of_orthogonalIdempotents`, a repackaging of
`orthogonallyFinite_of_isArtinianRing_quotient`). -/

namespace BlockDoubling

/-! ## Diagonal matrices along the tower -/

/-- The iterated first projection `I l → I k` (`k ≤ l`), dropping the trailing digits. -/
def proj (k : ℕ) : ∀ {l : ℕ}, k ≤ l → I l → I k :=
  fun {_l} h ↦ Nat.leRecOn (motive := fun j ↦ I j → I k) h (fun {_} φ ↦ φ ∘ Prod.fst) id

@[simp] theorem proj_self (k : ℕ) (h : k ≤ k) : proj k h = id := Nat.leRecOn_self _

theorem proj_succ (k l : ℕ) (h1 : k ≤ l) (h2 : k ≤ l + 1) :
    proj k h2 = proj k h1 ∘ Prod.fst := Nat.leRecOn_succ h1 _

/-- `proj` sends `default` to `default`. -/
theorem proj_default (k : ℕ) : ∀ (l : ℕ) (h : k ≤ l), proj k h (default : I l) = (default : I k) := by
  intro l h
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
      rw [proj_succ k l hl _]
      exact ih

/-- Doubling maps diagonal matrices to diagonal matrices, dropping the last digit. -/
theorem dbl_diagonal (n : ℕ) (d : I n → ℚ) :
    dbl n (Matrix.diagonal d) = Matrix.diagonal (fun z : I (n + 1) ↦ d z.1) := by
  funext x y
  rw [dbl_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy2 : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra hc
      push Not at hc
      exact hxy (Prod.ext hc.1 hc.2)
    rw [Matrix.diagonal_apply_ne _ hxy]
    split
    · rename_i h12
      rcases hxy2 with h1 | h1
      · exact Matrix.diagonal_apply_ne _ h1
      · exact absurd h12 h1
    · rfl

/-- `matHom` sends diagonal matrices to diagonal matrices, precomposing the index with `proj`. -/
theorem matHom_diagonal (k : ℕ) (d : I k → ℚ) :
    ∀ (l : ℕ) (h : k ≤ l), matHom k l h (Matrix.diagonal d) =
      Matrix.diagonal (fun z ↦ d (proj k h z)) := by
  intro l h
  induction l, h using Nat.le_induction with
  | base => simp [matHom]
  | succ l hl ih =>
      rw [matHom_succ k l hl _ _, ih, dbl_diagonal, proj_succ k l hl _]
      rfl

/-- Diagonal matrices are upper triangular. -/
theorem diagonal_mem_UT (n : ℕ) (d : I n → ℚ) : Matrix.diagonal d ∈ UT n := by
  intro i j hij
  refine Matrix.diagonal_apply_ne d (fun hc ↦ ?_)
  rw [hc] at hij
  exact absurd hij (lt_irrefl _)

end BlockDoubling

open BlockDoubling

/-- The index `(default, 1) ∈ I (k+1)`, the location of the `k`-th diagonal idempotent. -/
def blockW (k : ℕ) : I (k + 1) := (default, 1)

/-- The indicator function at `blockW k`, i.e. the diagonal of the `k`-th diagonal idempotent. -/
def blockD (k : ℕ) : I (k + 1) → ℚ := Pi.single (blockW k) 1

theorem blockD_apply_self {k : ℕ} : blockD k (blockW k) = 1 := Pi.single_eq_same _ _

theorem blockD_apply_of_ne {k : ℕ} {z : I (k + 1)} (hz : z ≠ blockW k) : blockD k z = 0 :=
  Pi.single_eq_of_ne hz _

/-- The diagonal matrix unit at `blockW k`, an upper-triangular idempotent in `T_{2^{k+1}}(ℚ)`. -/
def blockE (k : ℕ) : Tri (k + 1) :=
  ⟨Matrix.diagonal (blockD k), diagonal_mem_UT _ _⟩

theorem blockW_ne (k l : ℕ) (h : k < l) :
    proj (k + 1) (Nat.succ_le_succ h.le) (blockW l) ≠ blockW k := by
  have hfst : (blockW l).1 = (default : I l) := rfl
  rw [proj_succ (k + 1) l h (Nat.succ_le_succ h.le), Function.comp_apply, hfst, proj_default (k + 1) l h]
  intro hc
  have h2 := congrArg Prod.snd hc
  have e1 : (default : I (k + 1)).2 = (0 : Fin 2) := rfl
  have e2 : (blockW k).2 = (1 : Fin 2) := rfl
  rw [e1, e2] at h2
  exact absurd h2 (by decide)

/-- The two diagonal idempotents at levels `k < l`, pushed to the common level `l + 1`, multiply
to zero **in either order**: `blockW l`'s image under `proj` at level `k + 1` is
`default ≠ blockW k` (`blockW_ne`), so the diagonal entries of the two matrices never overlap. -/
theorem blockE_mul_eq_zero (k l : ℕ) (h : k < l) :
    triHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k) * blockE l = 0 ∧
    blockE l * triHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k) = 0 := by
  constructor
  · apply Subtype.ext
    have hcoe : ((triHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k) * blockE l : Tri (l + 1)) :
        Mat (l + 1)) =
        matHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k : Mat (k + 1)) *
          (blockE l : Mat (l + 1)) := by
      rw [Subalgebra.coe_mul, triHom_val]
    rw [hcoe]
    change matHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (Matrix.diagonal (blockD k)) *
      Matrix.diagonal (blockD l) = 0
    rw [matHom_diagonal (k + 1) _ (l + 1) (Nat.succ_le_succ h.le), Matrix.diagonal_mul_diagonal]
    have hf : (fun i : I (l + 1) ↦ blockD k (proj (k + 1) (Nat.succ_le_succ h.le) i) * blockD l i) =
        (0 : I (l + 1) → ℚ) := by
      funext z
      by_cases hz : z = blockW l
      · subst hz; simp [blockD_apply_of_ne (blockW_ne k l h), blockD_apply_self]
      · simp [blockD_apply_of_ne hz]
    rw [hf]; exact Matrix.diagonal_zero
  · apply Subtype.ext
    have hcoe : ((blockE l * triHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k) : Tri (l + 1)) :
        Mat (l + 1)) =
        (blockE l : Mat (l + 1)) *
          matHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (blockE k : Mat (k + 1)) := by
      rw [Subalgebra.coe_mul, triHom_val]
    rw [hcoe]
    change Matrix.diagonal (blockD l) *
      matHom (k + 1) (l + 1) (Nat.succ_le_succ h.le) (Matrix.diagonal (blockD k)) = 0
    rw [matHom_diagonal (k + 1) _ (l + 1) (Nat.succ_le_succ h.le), Matrix.diagonal_mul_diagonal]
    have hf : (fun i : I (l + 1) ↦ blockD l i * blockD k (proj (k + 1) (Nat.succ_le_succ h.le) i)) =
        (0 : I (l + 1) → ℚ) := by
      funext z
      by_cases hz : z = blockW l
      · subst hz; simp [blockD_apply_of_ne (blockW_ne k l h), blockD_apply_self]
      · simp [blockD_apply_of_ne hz]
    rw [hf]; exact Matrix.diagonal_zero

/-- **The diagonal idempotents `blockE k` are an infinite orthogonal family of nonzero
idempotents in `R_181`**, refuting `P_24 R_181` (semilocal). -/
@[dart_ring_property]
theorem not_P_24_R_181 : ¬ P_24 R_181 := by
  classical
  refine SemilocalRefute.not_P_24_of_orthogonalIdempotents
    (fun k ↦ R_181.ι (k + 1) (blockE k)) ⟨?_, ?_⟩ ?_
  · -- each `blockE k` is idempotent
    intro k
    have hidem : IsIdempotentElem (blockE k) := by
      apply Subtype.ext
      change Matrix.diagonal (blockD k) * Matrix.diagonal (blockD k) = Matrix.diagonal (blockD k)
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = blockW k
      · subst hi; simp [blockD_apply_self]
      · simp [blockD_apply_of_ne hi]
    exact hidem.map (R_181.ι (k + 1))
  · -- pairwise orthogonal
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have hle : k + 1 ≤ l + 1 := Nat.succ_le_succ hlt.le
      have hstep : R_181.ι (k + 1) (blockE k) =
          R_181.ι (l + 1) (triHom (k + 1) (l + 1) hle (blockE k)) :=
        (DirectLimit.mk_apply (k + 1) (l + 1) (blockE k) hle).symm
      rw [hstep, ← map_mul, (blockE_mul_eq_zero k l hlt).1, map_zero]
    · have hle : l + 1 ≤ k + 1 := Nat.succ_le_succ hlt.le
      have hstep : R_181.ι (l + 1) (blockE l) =
          R_181.ι (k + 1) (triHom (l + 1) (k + 1) hle (blockE l)) :=
        (DirectLimit.mk_apply (l + 1) (k + 1) (blockE l) hle).symm
      rw [hstep, ← map_mul, (blockE_mul_eq_zero l k hlt).2, map_zero]
  · -- each `blockE k` is nonzero
    intro k
    have hne : blockE k ≠ 0 := by
      intro hc
      have := congrArg (fun A : Tri (k + 1) ↦ (A : Mat (k + 1)) (blockW k) (blockW k)) hc
      simp [blockE, Matrix.diagonal_apply_eq, blockD_apply_self] at this
    exact fun hc ↦ hne (R_181.ι_injective (k + 1) (by simpa using hc))

end DartLean
