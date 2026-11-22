module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.Rings.R_24.Basis

@[expose] public section

namespace DartLean

namespace R_24

/-! # `RING_000024` is reversible (`PROP_000035`)

DART records `PROP_000035` as **true** for `RING_000024` — that is the whole point of Marks'
example: a reversible ring that is not symmetric.

The proof uses the `13`-element basis of `Basis.lean`.  Write `a = lc p`, `b = lc q` for the
coordinate vectors `p, q : Fin 13 → 𝔽₂` in the order `1, x, y, z, xy, yx, yz, zy, zx, xz, xzy,
yxz, zyx`.

* If `aug a ≠ 0` then `a` is a unit (`R_24` is local, `Def.lean`), so `a * b = 0` forces `b = 0`;
  symmetrically for `b`.  So we may assume `p 0 = q 0 = 0`.
* Otherwise the six chain representations `ψA … ψF` of `Basis.lean` turn `a * b = 0` into nine
  scalar equations over `𝔽₂` in the twelve coordinates
  `p 1, p 2, p 3, p 5, p 7, p 9` and `q 1, q 2, q 3, q 5, q 7, q 9`
  (the degree-1 coordinates `x, y, z` and the degree-2 coordinates `yx, zy, xz`; no other
  coordinate of `a` or `b` can contribute to `a * b`, since `xy`, `yz`, `zx` annihilate everything
  of positive degree on both sides and the degree-3 part is in the socle):

  `p₁q₂ = p₂q₃ = p₃q₁ = p₁q₃ = p₃q₂ = p₂q₁ = 0`,
  `p₁q₇ + p₉q₂ = 0`,  `p₃q₅ + p₇q₁ = 0`,  `p₂q₉ + p₅q₃ = 0`.

  The same six representations read off all thirteen coordinates of `b * a`, and each is one of
  the nine swapped expressions.  `key35` (a `4096`-case `decide` over `𝔽₂¹²`) checks that the nine
  equations above imply their swaps.

  Conceptually: the first six say `α_i β_j = 0` for `i ≠ j` where `α, β` are the degree-`1`
  coefficient vectors — a symmetric condition, which forces `α = 0`, `β = 0`, or `α = β = eᵢ`;
  in each of those cases the last three equations coincide with their swaps. -/

/-- The body of `key35` is decidable; synthesized separately, since synthesizing the whole
`Decidable` instance for `key35` at once exceeds the default `synthInstance.maxSize`. -/
private local instance key35Dec (p1 p2 p3 p5 p7 p9 q1 q2 q3 q5 q7 q9 : ZMod 2) : Decidable (
    p1 * q2 = 0 → p2 * q3 = 0 → p3 * q1 = 0 → p1 * q3 = 0 → p3 * q2 = 0 → p2 * q1 = 0 →
    p1 * q7 + p9 * q2 = 0 → p3 * q5 + p7 * q1 = 0 → p2 * q9 + p5 * q3 = 0 →
    q1 * p2 = 0 ∧ q2 * p3 = 0 ∧ q3 * p1 = 0 ∧ q1 * p3 = 0 ∧ q3 * p2 = 0 ∧ q2 * p1 = 0 ∧
      q1 * p7 + q9 * p2 = 0 ∧ q3 * p5 + q7 * p1 = 0 ∧ q2 * p9 + q5 * p3 = 0) :=
  inferInstance

/-- The `𝔽₂`-linear algebra behind reversibility of `R_24`: `4096` cases. -/
private theorem key35 : ∀ p1 p2 p3 p5 p7 p9 q1 q2 q3 q5 q7 q9 : ZMod 2,
    p1 * q2 = 0 → p2 * q3 = 0 → p3 * q1 = 0 → p1 * q3 = 0 → p3 * q2 = 0 → p2 * q1 = 0 →
    p1 * q7 + p9 * q2 = 0 → p3 * q5 + p7 * q1 = 0 → p2 * q9 + p5 * q3 = 0 →
    q1 * p2 = 0 ∧ q2 * p3 = 0 ∧ q3 * p1 = 0 ∧ q1 * p3 = 0 ∧ q3 * p2 = 0 ∧ q2 * p1 = 0 ∧
      q1 * p7 + q9 * p2 = 0 ∧ q3 * p5 + q7 * p1 = 0 ∧ q2 * p9 + q5 * p3 = 0 := by
  decide

/-- The reversibility statement in the augmentation-ideal case. -/
theorem mul_comm_eq_zero_of_aug {a b : R_24} (ha : aug a = 0) (hb : aug b = 0)
    (hab : a * b = 0) : b * a = 0 := by
  obtain ⟨p, hp⟩ := exists_lc a
  obtain ⟨q, hq⟩ := exists_lc b
  obtain ⟨w, hw⟩ := exists_lc (b * a)
  have hp0 : p 0 = 0 := by rw [← aug_lc p, hp]; exact ha
  have hq0 : q 0 = 0 := by rw [← aug_lc q, hq]; exact hb
  obtain ⟨ψA, hgA⟩ := exists_psiA
  obtain ⟨ψB, hgB⟩ := exists_psiB
  obtain ⟨ψC, hgC⟩ := exists_psiC
  obtain ⟨ψD, hgD⟩ := exists_psiD
  obtain ⟨ψE, hgE⟩ := exists_psiE
  obtain ⟨ψF, hgF⟩ := exists_psiF
  have PA : ∀ v : Fin 13 → ZMod 2,
      ψA (lc v) = !![v 0, v 1, v 4; 0, v 0, v 2; 0, 0, v 0] := fun v => by
    rw [map_lc ψA gA hgA, matA]
  have PB : ∀ v : Fin 13 → ZMod 2,
      ψB (lc v) = !![v 0, v 2, v 6; 0, v 0, v 3; 0, 0, v 0] := fun v => by
    rw [map_lc ψB gB hgB, matB]
  have PC : ∀ v : Fin 13 → ZMod 2,
      ψC (lc v) = !![v 0, v 3, v 8; 0, v 0, v 1; 0, 0, v 0] := fun v => by
    rw [map_lc ψC gC hgC, matC]
  have PD : ∀ v : Fin 13 → ZMod 2,
      ψD (lc v) = !![v 0, v 1, v 9, v 10; 0, v 0, v 3, v 7; 0, 0, v 0, v 2; 0, 0, 0, v 0] :=
    fun v => by rw [map_lc ψD gD hgD, matD]
  have PE : ∀ v : Fin 13 → ZMod 2,
      ψE (lc v) = !![v 0, v 3, v 7, v 12; 0, v 0, v 2, v 5; 0, 0, v 0, v 1; 0, 0, 0, v 0] :=
    fun v => by rw [map_lc ψE gE hgE, matE]
  have PF : ∀ v : Fin 13 → ZMod 2,
      ψF (lc v) = !![v 0, v 2, v 5, v 11; 0, v 0, v 1, v 9; 0, 0, v 0, v 3; 0, 0, 0, v 0] :=
    fun v => by rw [map_lc ψF gF hgF, matF]
  -- the six equations coming from `a * b = 0`
  have hA1 : ψA (lc p) * ψA (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  have hB1 : ψB (lc p) * ψB (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  have hC1 : ψC (lc p) * ψC (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  have hD1 : ψD (lc p) * ψD (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  have hE1 : ψE (lc p) * ψE (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  have hF1 : ψF (lc p) * ψF (lc q) = 0 := by rw [hp, hq, ← map_mul, hab, map_zero]
  rw [PA p, PA q, hp0, hq0] at hA1
  rw [PB p, PB q, hp0, hq0] at hB1
  rw [PC p, PC q, hp0, hq0] at hC1
  rw [PD p, PD q, hp0, hq0] at hD1
  rw [PE p, PE q, hp0, hq0] at hE1
  rw [PF p, PF q, hp0, hq0] at hF1
  have e1 : p 1 * q 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 0 2) hA1
  have e2 : p 2 * q 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 0 2) hB1
  have e3 : p 3 * q 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 0 2) hC1
  have e4 : p 1 * q 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 0 2) hD1
  have e5 : p 3 * q 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 1 3) hD1
  have e6 : p 2 * q 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 1 3) hE1
  have e7 : p 1 * q 7 + p 9 * q 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 0 3) hD1
  have e8 : p 3 * q 5 + p 7 * q 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 0 3) hE1
  have e9 : p 2 * q 9 + p 5 * q 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M => M 0 3) hF1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    key35 (p 1) (p 2) (p 3) (p 5) (p 7) (p 9) (q 1) (q 2) (q 3) (q 5) (q 7) (q 9)
      e1 e2 e3 e4 e5 e6 e7 e8 e9
  -- read the thirteen coordinates of `b * a`
  have hAw : ψA (lc w) = ψA (lc q) * ψA (lc p) := by rw [hp, hq, hw]; exact map_mul ψA b a
  have hBw : ψB (lc w) = ψB (lc q) * ψB (lc p) := by rw [hp, hq, hw]; exact map_mul ψB b a
  have hCw : ψC (lc w) = ψC (lc q) * ψC (lc p) := by rw [hp, hq, hw]; exact map_mul ψC b a
  have hDw : ψD (lc w) = ψD (lc q) * ψD (lc p) := by rw [hp, hq, hw]; exact map_mul ψD b a
  have hEw : ψE (lc w) = ψE (lc q) * ψE (lc p) := by rw [hp, hq, hw]; exact map_mul ψE b a
  have hFw : ψF (lc w) = ψF (lc q) * ψF (lc p) := by rw [hp, hq, hw]; exact map_mul ψF b a
  rw [PA w, PA p, PA q, hp0, hq0] at hAw
  rw [PB w, PB p, PB q, hp0, hq0] at hBw
  rw [PC w, PC p, PC q, hp0, hq0] at hCw
  rw [PD w, PD p, PD q, hp0, hq0] at hDw
  rw [PE w, PE p, PE q, hp0, hq0] at hEw
  rw [PF w, PF p, PF q, hp0, hq0] at hFw
  have w0 : w 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 0 0) hAw
  have w1 : w 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 0 1) hAw
  have w2 : w 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 1 2) hAw
  have w3 : w 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M => M 1 2) hBw
  have w4 : w 4 = 0 := by
    have := congrArg (fun M => M 0 2) hAw
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at this
    simpa [g1] using this
  have w5 : w 5 = 0 := by
    have := congrArg (fun M => M 1 3) hEw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g6] using this
  have w6 : w 6 = 0 := by
    have := congrArg (fun M => M 0 2) hBw
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at this
    simpa [g2] using this
  have w7 : w 7 = 0 := by
    have := congrArg (fun M => M 1 3) hDw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g5] using this
  have w8 : w 8 = 0 := by
    have := congrArg (fun M => M 0 2) hCw
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at this
    simpa [g3] using this
  have w9 : w 9 = 0 := by
    have := congrArg (fun M => M 0 2) hDw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g4] using this
  have w10 : w 10 = 0 := by
    have := congrArg (fun M => M 0 3) hDw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g7] using this
  have w11 : w 11 = 0 := by
    have := congrArg (fun M => M 0 3) hFw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g9] using this
  have w12 : w 12 = 0 := by
    have := congrArg (fun M => M 0 3) hEw
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    simpa [g8] using this
  have hwz : w = 0 := by
    funext i
    fin_cases i <;> assumption
  rw [← hw, hwz]
  simp [lc]

end R_24

/-- DART's `PROP_000035` (reversible) for `RING_000024`: **true**.  This is the defining feature of
Marks' example — a reversible ring that is not symmetric (`PROP_000036`, refuted in
`DartLean/Slop/Rings/R_24/Properties.lean`).

Reference: Greg Marks, *Reversible and symmetric rings*, Journal of Pure and Applied Algebra,
volume 174, number 3, 2002, pages 311–318. -/
@[dart_ring_property]
theorem P_35_R_24 : P_35 R_24 := by
  intro a b hab
  by_cases ha : R_24.aug a = 0
  · by_cases hb : R_24.aug b = 0
    · exact R_24.mul_comm_eq_zero_of_aug ha hb hab
    · obtain ⟨u, rfl⟩ := R_24.isUnit_of_aug_ne_zero hb
      have haz : a = 0 := by
        have h : a * (↑u : R_24) * (↑u⁻¹ : R_24) = 0 * (↑u⁻¹ : R_24) := by rw [hab]
        simpa using h
      rw [haz, mul_zero]
  · obtain ⟨u, rfl⟩ := R_24.isUnit_of_aug_ne_zero ha
    have hbz : b = 0 := by
      have h : (↑u⁻¹ : R_24) * ((↑u : R_24) * b) = (↑u⁻¹ : R_24) * 0 := by rw [hab]
      simpa using h
    rw [hbz, zero_mul]

end DartLean
