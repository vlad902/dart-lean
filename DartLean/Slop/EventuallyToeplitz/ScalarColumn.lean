module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel

@[expose] public section

namespace DartLean

namespace Ster2014

universe u

/-! # Stage 7a: the finite column algebra of Šter's scalar case

Stage **S7a**.  J. Šter, J. Algebra **420** (2014), Theorem 6.2, pp. 34–37, works with
`k × k` blocks; all block identities it needs are identities in the ring `B = M_k(R)`, collected
here for an **arbitrary ring `B`**.  Indexing is `0`-based: Šter's `K_{i+1,1}` is `K i`, and his
`K_{n+1,1} = E + U` is `K (Fin.last n)`.

* `exists_blockIso`: `R ≅ R^{n+1}` (row `a`, column `b`) gives `M_k(R) ≅ M_k(R)^{n+1}` blockwise
  (diagonal matrices `aᵢ • 1`, `bᵢ • 1`) — the first block column of Šter's unit `u = u₀^k`.
* `scalarCol`: the first block column of Šter's element `x` (p. 36):
  `(−X₂, …, −Xₙ, T₁ − X₁, T₀ − V E)` with `X₁ = (Kₙ − T₁) U⁻¹ E`, `Xᵢ = K_{i−1} U⁻¹ E`,
  `V = −T₀ U⁻¹`.
* `scalarCol_iso`: that column is again an isomorphism `B → B^{n+1}`: it equals `L · K` for the
  invertible block matrix `L⁻¹ =` (top-left `(n+1) × (n+1)` block of Šter's `v`), whose rows are
  `eᵢ + (Kᵢ T₀⁻¹) e_n` (`i < n−1`), `e_{n−1} + ((K_{n−1} − T₁) T₀⁻¹) e_n`, `(U T₀⁻¹) e_n`.

Pure noncommutative ring algebra.  Estimate 100–200 lines.
-/

variable {R B : Type u} [Ring R] [Ring B]

/-- `R ≅ R^{n+1}` gives `M_k(R) ≅ M_k(R)^{n+1}` (blockwise). -/
theorem exists_blockIso {n : ℕ} (a b : Fin (n + 1) → R)
    (hab : ∀ i j, a i * b j = if i = j then 1 else 0) (hba : ∑ i, b i * a i = 1) (k : ℕ) :
    ∃ K K' : Fin (n + 1) → Matrix (Fin k) (Fin k) R,
      (∀ i j, K i * K' j = if i = j then 1 else 0) ∧ ∑ i, K' i * K i = 1 := by
  refine ⟨fun i => Matrix.scalar (Fin k) (a i), fun i => Matrix.scalar (Fin k) (b i), ?_, ?_⟩
  · intro i j
    rw [← map_mul, hab]
    split_ifs <;> simp
  · simp_rw [← map_mul, ← map_sum, hba, map_one]

/-- The first block column of Šter's `x` (Theorem 6.2, p. 36), `0`-indexed:
entry `j < n − 1` is `−K_j U⁻¹ E`, entry `n − 1` is `T₁ − (K_{n−1} − T₁) U⁻¹ E`, entry `n` is
`T₀ + T₀ U⁻¹ E`.  (`U'` is `U⁻¹`.) -/
def scalarCol {n : ℕ} (K : Fin (n + 1) → B) (E U' T₀ T₁ : B) (j : Fin (n + 1)) : B :=
  if j.val + 1 < n then -(K j * U' * E)
  else if j.val + 1 = n then T₁ - (K ⟨n - 1, by omega⟩ - T₁) * U' * E
  else T₀ + T₀ * U' * E

/-- Abstract form of Šter's triangular change of basis: if `s` is obtained from an isomorphism
`K : B → B^{n+1}` by `s_last = d' K_last` (`d'` a unit with inverse `d`) and
`s_i = K_i − w_i s_last` for `i < n`, then `s` is again an isomorphism, with inverse row
`c'_i = K'_i` (`i < n`), `c'_last = ∑_{l<n} K'_l w_l + K'_last d`. -/
theorem iso_of_triangular {n : ℕ} (K K' : Fin (n + 1) → B)
    (hKK' : ∀ i j, K i * K' j = if i = j then 1 else 0) (hK'K : ∑ i, K' i * K i = 1)
    (s : Fin (n + 1) → B) (w : Fin n → B) {d d' : B} (hdd' : d * d' = 1) (hd'd : d' * d = 1)
    (hlast : s (Fin.last n) = d' * K (Fin.last n))
    (hcs : ∀ i : Fin n, s i.castSucc = K i.castSucc - w i * s (Fin.last n)) :
    ∃ c' : Fin (n + 1) → B,
      (∀ i j, s i * c' j = if i = j then 1 else 0) ∧ ∑ i, c' i * s i = 1 := by
  have hne : ∀ i : Fin n, K (Fin.last n) * K' i.castSucc = 0 := fun i => by
    simp [hKK', (Fin.castSucc_lt_last i).ne']
  have hne' : ∀ i : Fin n, K i.castSucc * K' (Fin.last n) = 0 := fun i => by
    simp [hKK', (Fin.castSucc_lt_last i).ne]
  have hll : K (Fin.last n) * K' (Fin.last n) = 1 := by simp [hKK']
  set c := ∑ l : Fin n, K' l.castSucc * w l + K' (Fin.last n) * d with hc
  have hKc : ∀ i : Fin n, K i.castSucc * c = w i := fun i => by
    rw [hc, mul_add, Finset.mul_sum, ← mul_assoc, hne', zero_mul, add_zero]
    simp_rw [← mul_assoc, hKK', Fin.castSucc_inj, ite_mul, one_mul, zero_mul]
    simp
  have hKlc : K (Fin.last n) * c = d := by
    rw [hc, mul_add, Finset.mul_sum, ← mul_assoc, hll, one_mul]
    simp_rw [← mul_assoc, hne, zero_mul, Finset.sum_const_zero, zero_add]
  refine ⟨Fin.lastCases c (fun j => K' j.castSucc), ?_, ?_⟩
  · intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp [hlast, mul_assoc, hKlc, hd'd]
      | cast j =>
        simp [hlast, mul_assoc, hne, (Fin.castSucc_lt_last j).ne']
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, hcs, sub_mul, hKc, hlast, mul_assoc, hKlc, hd'd, mul_one,
          sub_self, (Fin.castSucc_lt_last i).ne, ite_false]
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        rw [hcs, sub_mul, hlast, mul_assoc, mul_assoc, hne, mul_zero, mul_zero, sub_zero, hKK']
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hcs, mul_sub, hlast, hc, add_mul,
      Finset.sum_mul, Finset.sum_sub_distrib]
    rw [← hK'K, Fin.sum_univ_castSucc]
    simp only [mul_assoc]
    rw [← mul_assoc d d', hdd', one_mul]
    abel

/-- **Šter's column is an isomorphism `B → B^{n+1}`** whenever `K` is, `K (last) = E + U` with
`E` idempotent and `U` a unit, and `T₀` is a unit. -/
theorem scalarCol_iso {n : ℕ} (hn : 1 ≤ n) (K K' : Fin (n + 1) → B)
    (hKK' : ∀ i j, K i * K' j = if i = j then 1 else 0) (hK'K : ∑ i, K' i * K i = 1)
    {E U U' T₀ T₀' T₁ : B} (_hE : IsIdempotentElem E) (hUU' : U * U' = 1) (hU'U : U' * U = 1)
    (hT : T₀ * T₀' = 1) (hT' : T₀' * T₀ = 1) (hlast : K (Fin.last n) = E + U) :
    ∃ c' : Fin (n + 1) → B,
      (∀ i j, scalarCol K E U' T₀ T₁ i * c' j = if i = j then 1 else 0) ∧
        ∑ i, c' i * scalarCol K E U' T₀ T₁ i = 1 := by
  -- `hE`, `hn` are unused: Šter's `L⁻¹` is invertible without them (unused-variable lint expected).
  have hsl : scalarCol K E U' T₀ T₁ (Fin.last n) = T₀ + T₀ * U' * E := by
    simp [scalarCol]
  refine iso_of_triangular K K' hKK' hK'K _
    (fun i => if i.val + 1 < n then K i.castSucc * T₀' else (K i.castSucc - T₁) * T₀')
    (d := U * T₀') (d' := T₀ * U') ?_ ?_ ?_ ?_
  · rw [mul_assoc, ← mul_assoc T₀', hT', one_mul, hUU']
  · rw [mul_assoc, ← mul_assoc U', hU'U, one_mul, hT]
  · rw [hsl, hlast, mul_add, mul_assoc T₀ U' U, hU'U, mul_one, add_comm]
  · intro i
    rw [hsl]
    have hT0 : ∀ X : B, X * T₀' * (T₀ + T₀ * U' * E) = X + X * U' * E := fun X => by
      simp only [mul_add, mul_assoc, ← mul_assoc T₀' T₀, hT', one_mul, mul_one]
    split_ifs with h1
    · simp only [scalarCol, Fin.val_castSucc, h1, ↓reduceIte]
      rw [hT0]; abel
    · have h2 : i.val + 1 = n := by omega
      have hi : (⟨n - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp; omega)
      simp only [scalarCol, Fin.val_castSucc, h2, lt_irrefl, ↓reduceIte]
      rw [hT0, hi]
      simp only [sub_mul]; abel

end Ster2014

end DartLean
