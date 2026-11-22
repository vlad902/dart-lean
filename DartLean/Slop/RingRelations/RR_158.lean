module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_181.Nilpotent
public import DartLean.Slop.Rings.R_182.Def
public import Mathlib.Tactic.Continuity

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `R_182 = lim ℚ^{2ⁿ}` inside and onto `R_181 = lim T_{2ⁿ}(ℚ)`

Levelwise, `φ n : ℚ^{2ⁿ} → T_{2ⁿ}(ℚ)` puts a tuple on the diagonal and `ψ n : T_{2ⁿ}(ℚ) → ℚ^{2ⁿ}`
reads the diagonal off; `ψ n ∘ φ n = id`.  Both are compatible with the structure maps (tuple
duplication `v ↦ v ∘ (· % 2ⁿ)` on `R_182`'s side, block doubling `A ↦ diag(A, A)` on
`R_181`'s), once `I n` is identified with `Fin (2ⁿ)` through `rkEquiv` — the block digit of
`rk` is the most significant one, so `rk (x, c) % 2ⁿ = rk x`.  Hence `Φ : R_182 →+* R_181` and
`Ψ : R_181 →+* R_182` with `Ψ ∘ Φ = id`: `Φ` is injective (`RR_158`) and `Ψ` surjective
(`RR_159`). -/

namespace RR_158

/-- `rk (x, c) % 2ⁿ = rk x`. -/
theorem idx_rkEquiv_succ (m : ℕ) (x : I (m + 1)) :
    R_182.idx m (rkEquiv (m + 1) x) = rkEquiv m x.1 := by
  apply Fin.ext
  change (rk (m + 1) x) % 2 ^ m = rk m x.1
  rw [rk_succ, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rk_lt m x.1)]

theorem f_self (n : ℕ) (h : n ≤ n) (v : R_182.G n) : R_182.f n n h v = v := by
  funext k
  simp only [R_182.f_apply, R_182.idx]
  exact congrArg v (Fin.ext (Nat.mod_eq_of_lt k.isLt))

theorem f_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) (v : R_182.G n) :
    R_182.f n (m + 1) h2 v = R_182.f m (m + 1) (Nat.le_succ m) (R_182.f n m h1 v) := by
  funext k
  simp only [R_182.f_apply, R_182.idx]
  exact congrArg v (Fin.ext (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h1)).symm)

theorem triHom_succ_self (m : ℕ) (h : m ≤ m + 1) (A : Tri m) : triHom m (m + 1) h A = dblUT m A := by
  rw [triHom, tower_succ dblUT m m le_rfl h, tower_self]; rfl

/-- Reindex `ℚ^{2ⁿ}` to `ℚ^{I n}` along `rkEquiv`. -/
noncomputable def reidx (n : ℕ) : R_182.G n →+* (I n → ℚ) where
  toFun v := v ∘ rkEquiv n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Reindex `ℚ^{I n}` to `ℚ^{2ⁿ}` along `rkEquiv⁻¹`. -/
noncomputable def unreidx (n : ℕ) : (I n → ℚ) →+* R_182.G n where
  toFun w := w ∘ (rkEquiv n).symm
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The diagonal embedding `ℚ^{2ⁿ} → T_{2ⁿ}(ℚ)`. -/
noncomputable def φ (n : ℕ) : R_182.G n →+* Tri n :=
  ((Matrix.diagonalRingHom (I n) ℚ).comp (reidx n)).codRestrict (UT n).toSubring fun v i j h =>
    Matrix.diagonal_apply_ne _ fun hij => by rw [hij] at h; exact lt_irrefl _ h

theorem φ_val (n : ℕ) (v : R_182.G n) :
    ((φ n v : Tri n) : Mat n) = Matrix.diagonal (fun i => v (rkEquiv n i)) := rfl

/-- The diagonal `T_{2ⁿ}(ℚ) → ℚ^{2ⁿ}`. -/
noncomputable def ψ (n : ℕ) : Tri n →+* R_182.G n := (unreidx n).comp (utDiag n)

theorem ψ_apply (n : ℕ) (A : Tri n) (k : Fin (2 ^ n)) :
    ψ n A k = (A : Mat n) ((rkEquiv n).symm k) ((rkEquiv n).symm k) := rfl

theorem ψ_φ (n : ℕ) (v : R_182.G n) : ψ n (φ n v) = v := by
  funext k
  rw [ψ_apply, φ_val, Matrix.diagonal_apply_eq, Equiv.apply_symm_apply]

theorem φ_step (m : ℕ) (w : R_182.G m) :
    φ (m + 1) (R_182.f m (m + 1) (Nat.le_succ m) w) = dblUT m (φ m w) := by
  apply Subtype.ext
  funext x y
  change Matrix.diagonal _ x y = dbl m (Matrix.diagonal (fun i => w (rkEquiv m i))) x y
  rw [dbl_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, ite_true]
    exact congrArg w (idx_rkEquiv_succ m x)
  · rw [Matrix.diagonal_apply_ne _ hxy]
    by_cases h2 : x.2 = y.2
    · have h1 : x.1 ≠ y.1 := fun h1 => hxy (Prod.ext h1 h2)
      simp only [h2, ite_true, Matrix.diagonal_apply_ne _ h1]
    · simp only [h2, ite_false]

theorem ψ_step (m : ℕ) (A : Tri m) :
    ψ (m + 1) (dblUT m A) = R_182.f m (m + 1) (Nat.le_succ m) (ψ m A) := by
  funext k
  obtain ⟨x, rfl⟩ := (rkEquiv (m + 1)).surjective k
  rw [ψ_apply, R_182.f_apply, ψ_apply, Equiv.symm_apply_apply, idx_rkEquiv_succ,
    Equiv.symm_apply_apply]
  change dbl m (A : Mat m) x x = _
  rw [dbl_apply]
  simp only [ite_true]

theorem Φ_compat (i j : ℕ) (hij : i ≤ j) (v : R_182.G i) :
    R_181.ι j (φ j (R_182.f i j hij v)) = R_181.ι i (φ i v) := by
  induction j, hij using Nat.le_induction with
  | base => rw [f_self]
  | succ j hj ih =>
      rw [f_succ i j hj, φ_step, ← ih, ← triHom_succ_self j (Nat.le_succ j)]
      exact (DirectLimit.eq_of_le (f := fun i j h ↦ triHom i j h) ⟨j, _⟩ (j + 1) _).symm

theorem Ψ_compat (i j : ℕ) (hij : i ≤ j) (A : Tri i) :
    R_182.ι j (ψ j (triHom i j hij A)) = R_182.ι i (ψ i A) := by
  induction j, hij using Nat.le_induction with
  | base => rw [triHom, tower_self]; rfl
  | succ j hj ih =>
      rw [triHom, tower_succ dblUT i j hj, RingHom.comp_apply, ψ_step, ← ih]
      exact (DirectLimit.eq_of_le (f := fun i j h ↦ R_182.f i j h) ⟨j, _⟩ (j + 1) _).symm

/-- `Φ : R_182 →+* R_181`, induced by the diagonal embeddings. -/
noncomputable def Φ : R_182 →+* R_181 :=
  DirectLimit.Ring.lift R_182.G (fun i j h ↦ R_182.f i j h) R_181
    (fun n => (R_181.ι n).comp (φ n)) Φ_compat

/-- `Ψ : R_181 →+* R_182`, induced by taking diagonals. -/
noncomputable def Ψ : R_181 →+* R_182 :=
  DirectLimit.Ring.lift Tri (fun i j h ↦ triHom i j h) R_182
    (fun n => (R_182.ι n).comp (ψ n)) Ψ_compat

theorem Ψ_Φ (z : R_182) : Ψ (Φ z) = z := by
  obtain ⟨n, v, rfl⟩ := R_182.exists_ι z
  change R_182.ι n (ψ n (φ n v)) = R_182.ι n v
  rw [ψ_φ]

end RR_158

/-- `RINGRELATION_000158`: `RING_000182` (`lim ℚ^{2ⁿ}`) `SUBRING_OF` `RING_000181`
(`lim T_{2ⁿ}(ℚ)`), as the diagonal matrices: `RR_158.Φ`, which has the left inverse
`RR_158.Ψ` (take the diagonal). -/
@[dart_ring_rel]
theorem RR_158 : SubringOf R_182 R_181 :=
  ⟨RR_158.Φ, Function.LeftInverse.injective RR_158.Ψ_Φ⟩

end DartLean
