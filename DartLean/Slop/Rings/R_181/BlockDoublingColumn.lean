module

public import DartLean.Slop.Matrix.BlockDoublingLimit

@[expose] public section

namespace DartLean
namespace BlockDoubling

open Matrix

/-!
# Rows and columns along the block-doubling tower

To prove that a principal left ideal of `⟶lim M_{2^n}(ℚ)` or `⟶lim T_{2^n}(ℚ)` is *strictly*
smaller than another one, one has to refute an equation `matHom W = C * matHom M` at **every**
level `m` — with `C` an arbitrary matrix at that level.  The cheap invariant that does this is a
vanishing column: if the column `v` of `M` is zero then so is the column `emb v` of `matHom M`
at every later level, hence so is that column of `C * matHom M`, whereas `matHom W` has a nonzero
entry there.

`emb n m : I n → I m` is the index embedding that appends `1`-digits, i.e. lands in the *last*
diagonal block at every doubling step; `matHom_apply_emb` says the tower maps read off the
original entries at those indices.

## Main results

* `matHom_succ` / `triHom_succ` / `triHom_val` — one step of the tower, and the compatibility of
  the upper-triangular tower with the full matrix tower.
* `emb`, `matHom_apply_emb` — the index embedding and the entries it reads.
* `matHom_col_eq_zero` / `matHom_row_eq_zero` — a vanishing column (row) stays vanishing.
-/

/-- One step of the matrix tower. -/
theorem matHom_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) (M : Mat n) :
    matHom n (m + 1) h2 M = dbl m (matHom n m h1 M) := by
  rw [show matHom n (m + 1) h2 = tower dbl n (m + 1) h2 from rfl, tower_succ dbl n m h1]
  rfl

/-- One step of the upper-triangular tower. -/
theorem triHom_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) (X : Tri n) :
    triHom n (m + 1) h2 X = dblUT m (triHom n m h1 X) := by
  rw [show triHom n (m + 1) h2 = tower dblUT n (m + 1) h2 from rfl, tower_succ dblUT n m h1]
  rfl

/-- The upper-triangular tower is the restriction of the matrix tower. -/
theorem triHom_val (n : ℕ) (X : Tri n) :
    ∀ (m : ℕ) (h : n ≤ m), ((triHom n m h X : Tri m) : Mat m) = matHom n m h (X : Mat n) := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [triHom_succ n m hm _ X, matHom_succ n m hm _ (X : Mat n)]
      exact congrArg (dbl m) ih

/-- The embedding of index sets `I n → I m` that appends `1`-digits: it selects the *last*
diagonal block at each doubling step. -/
def emb (n m : ℕ) (h : n ≤ m) : I n → I m :=
  Nat.leRecOn (motive := fun k ↦ I n → I k) h (fun {_} φ x ↦ (φ x, (1 : Fin 2))) id

@[simp] theorem emb_self (n : ℕ) (h : n ≤ n) : emb n n h = id := Nat.leRecOn_self _

theorem emb_eq_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) :
    emb n (m + 1) h2 = fun x ↦ ((emb n m h1 x, 1) : I m × Fin 2) :=
  Nat.leRecOn_succ h1 _

theorem emb_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) (x : I n) :
    emb n (m + 1) h2 x = ((emb n m h1 x, 1) : I m × Fin 2) := by
  rw [emb_eq_succ n m h1 h2]

/-- The tower maps read off the original entries at the `emb`-indices. -/
theorem matHom_apply_emb (n : ℕ) (M : Mat n) (u v : I n) :
    ∀ (m : ℕ) (h : n ≤ m), matHom n m h M (emb n m h u) (emb n m h v) = M u v := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [matHom_succ n m hm _ M, emb_succ n m hm _ u, emb_succ n m hm _ v, dbl_apply]
      simpa using ih

/-- **A vanishing column stays vanishing.**  If column `v` of `M` is zero, then column `emb v` of
every image of `M` further up the tower is zero. -/
theorem matHom_col_eq_zero (n : ℕ) (M : Mat n) (v : I n) (hv : ∀ t, M t v = 0) :
    ∀ (m : ℕ) (h : n ≤ m) (s : I m), matHom n m h M s (emb n m h v) = 0 := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => intro s; simpa using hv s
  | succ m hm ih =>
      intro s
      rw [matHom_succ n m hm _ M, emb_succ n m hm _ v, dbl_apply]
      by_cases hc : s.2 = (1 : Fin 2)
      · simpa [hc] using ih s.1
      · simp [hc]

/-- **A vanishing row stays vanishing**, the mirror of `matHom_col_eq_zero`. -/
theorem matHom_row_eq_zero (n : ℕ) (M : Mat n) (u : I n) (hu : ∀ t, M u t = 0) :
    ∀ (m : ℕ) (h : n ≤ m) (s : I m), matHom n m h M (emb n m h u) s = 0 := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => intro s; simpa using hu s
  | succ m hm ih =>
      intro s
      rw [matHom_succ n m hm _ M, emb_succ n m hm _ u, dbl_apply]
      by_cases hc : (1 : Fin 2) = s.2
      · simpa [hc] using ih s.1
      · simp [hc]

end BlockDoubling
end DartLean
