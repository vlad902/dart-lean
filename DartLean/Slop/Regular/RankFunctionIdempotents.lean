module

public import DartLean.Slop.Regular.RankFunction

@[expose] public section

/-!
# Idempotents of a regular ring with a rank function

In a von Neumann regular ring with a rank function `N` (Goodearl, *Von Neumann Regular Rings*,
ch. 16), the idempotents are exactly the elements `x` with `N x + N (1 - x) = 1` (for matrices
this is the rank identity `rk A + rk (1 - A) = n + rk (A - A²)`).

* `→`: `x`, `1 - x` are orthogonal idempotents summing to `1`.
* `←`: write `x = x a x`, `e = a x` (`R e = R x`, `x e = x`, `N e = N x`).  Then
  `1 - e = (1 - x)(1 - e)`, and `t = e (1 - x) = (1 - x)(e + x - e x)`.  With `t = t b t`,
  `g' = t b e` is an idempotent under `e` with `N g' = N t`, so `g' + (1 - e) ∈ (1 - x) R` is an
  idempotent of rank `N t + 1 - N x`.  Hence `N x + N (1 - x) ≥ 1 + N t`, so `N t = 0`, `t = 0`,
  i.e. `e = e x`, and `x = x e = x e x = x²`.
-/

namespace DartLean

namespace PseudoRankFunction

variable {R : Type*} [Ring R]

/-- In a regular ring with a pseudo-rank function, `N x + N (1 - x) ≥ 1 + N (e (1 - x))` for any
`e = a x` with `x = x a x`. -/
theorem one_add_le_add (N : PseudoRankFunction R) (hreg : IsVonNeumannRegular R) {x a : R}
    (ha : x = x * a * x) : 1 + N (a * x * (1 - x)) ≤ N x + N (1 - x) := by
  obtain ⟨e, he_def⟩ : ∃ e, e = a * x := ⟨_, rfl⟩
  rw [← he_def]
  have hxe : x * e = x := by rw [he_def, ← mul_assoc, ← ha]
  have he : IsIdempotentElem e := by
    change e * e = e
    rw [he_def, mul_assoc, ← mul_assoc x, ← ha]
  have hNe : N e = N x := le_antisymm (by rw [he_def]; exact N.mul_le_right _ _)
    (by calc N x = N (x * e) := by rw [hxe]
      _ ≤ N e := N.mul_le_right _ _)
  obtain ⟨t, ht_def⟩ : ∃ t, t = e * (1 - x) := ⟨_, rfl⟩
  rw [← ht_def]
  obtain ⟨b, hb⟩ := hreg t
  have het : e * t = t := by rw [ht_def, ← mul_assoc, he.eq]
  obtain ⟨g, hg_def⟩ : ∃ g, g = t * b * e := ⟨_, rfl⟩
  have hgt : g * t = t := by rw [hg_def, mul_assoc, het]; exact hb.symm
  have hg : IsIdempotentElem g := by
    change g * g = g
    nth_rewrite 2 [hg_def]
    rw [← mul_assoc, ← mul_assoc, hgt, hg_def]
  have heg : e * g = g := by rw [hg_def, ← mul_assoc, ← mul_assoc, het]
  have hge : g * e = g := by rw [hg_def, mul_assoc, he.eq]
  have hNg : N g = N t := le_antisymm
    (by rw [hg_def, mul_assoc]; exact N.mul_le_left _ _)
    (by calc N t = N (g * t) := by rw [hgt]
      _ ≤ N g := N.mul_le_left _ _)
  have h1e : IsIdempotentElem (1 - e) := he.one_sub
  have horth1 : g * (1 - e) = 0 := by rw [mul_sub, mul_one, hge, sub_self]
  have horth2 : (1 - e) * g = 0 := by rw [sub_mul, one_mul, heg, sub_self]
  have hsum := N.add_of_orthogonal hg h1e horth1 horth2
  have hsum' := N.add_of_orthogonal he h1e (by rw [mul_sub, mul_one, he.eq, sub_self])
    (by rw [sub_mul, one_mul, he.eq, sub_self])
  rw [add_sub_cancel, map_one] at hsum'
  -- `g + (1 - e) ∈ (1 - x) R`
  have ht' : t = (1 - x) * (e + x - e * x) := by
    rw [ht_def]
    simp only [mul_sub, sub_mul, mul_add, one_mul, mul_one, hxe]
    rw [← mul_assoc, hxe]
    abel
  have h1e' : 1 - e = (1 - x) * (1 - e) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hxe]; abel
  have hmem : g + (1 - e) = (1 - x) * ((e + x - e * x) * b * e + (1 - e)) := by
    rw [mul_add, ← h1e', hg_def, ht', mul_assoc, mul_assoc, mul_assoc]
  have hle : N (g + (1 - e)) ≤ N (1 - x) := by rw [hmem]; exact N.mul_le_left _ _
  linarith

/-- **Idempotents of a regular ring with a rank function**: `x` is idempotent iff
`N x + N (1 - x) = 1`. -/
theorem isIdempotentElem_iff {N : PseudoRankFunction R} (hN : N.IsRankFunction)
    (hreg : IsVonNeumannRegular R) (x : R) : IsIdempotentElem x ↔ N x + N (1 - x) = 1 := by
  constructor
  · intro hx
    have h := N.add_of_orthogonal hx hx.one_sub (by rw [mul_sub, mul_one, hx.eq, sub_self])
      (by rw [sub_mul, one_mul, hx.eq, sub_self])
    rwa [add_sub_cancel, map_one, eq_comm] at h
  · intro hx
    obtain ⟨a, ha⟩ := hreg x
    have h := N.one_add_le_add hreg ha
    have ht : a * x * (1 - x) = 0 := hN _ (le_antisymm (by linarith) (N.nonneg _))
    have h1 : a * x * x = a * x := by
      rw [mul_sub, mul_one] at ht; exact (sub_eq_zero.mp ht).symm
    change x * x = x
    calc x * x = x * a * x * x := by rw [← ha]
      _ = x * (a * x * x) := by simp only [mul_assoc]
      _ = x := by rw [h1, ← mul_assoc, ← ha]

end PseudoRankFunction

end DartLean
