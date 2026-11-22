module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Rings.R_187.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_158.Meta
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.PI.PIStandardIdentity
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

/-! # `R_187`: ring-property facts

Proofs of `P_m` facts about `R_187` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000040` (Abelian) fails for `RING_000187 = M₂(R_186)`: the idempotent `e₀₀` does not
commute with `e₀₁` (`e₀₀ e₀₁ = e₀₁ ≠ 0 = e₀₁ e₀₀`). -/
@[dart_ring_property]
theorem not_P_40_R_187 : ¬ P_40 R_187 := by
  intro h
  have hidem : IsIdempotentElem R_187_e00 := by
    change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_186) * !![1, 0; 0, 0] = !![1, 0; 0, 0]
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hc := h _ hidem R_187_e01
  change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_186) * !![0, 1; 0, 0]
      = !![0, 1; 0, 0] * !![1, 0; 0, 0] at hc
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at hc
  have := congrFun (congrFun hc 0) 1
  simp at this

end

section

/-- `R_187 = M₂(R_186)` satisfies a polynomial identity: `Mₙ(A)` over a *commutative* ring `A`
always satisfies the standard identity `s_{n²+1}` (`P51.P_51_matrix`; here `n = 2`, so
`s₅` works — Amitsur–Levitzki's sharper `s₄` is not needed). -/
@[dart_ring_property]
theorem P_51_R_187 : P_51 R_187 := P51.P_51_matrix R_186 2

end

section

namespace R_187.Core

/-- The left ideal of `M₂(D)` of matrices with zero first column. -/
def zeroFirstCol (D : Type*) [Ring D] : Ideal (Matrix (Fin 2) (Fin 2) D) where
  carrier := {X | X 0 0 = 0 ∧ X 1 0 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨hX0, hX1⟩ ⟨hY0, hY1⟩
    exact ⟨by simp [hX0, hY0], by simp [hX1, hY1]⟩
  smul_mem' := by
    rintro c X ⟨hX0, hX1⟩
    refine ⟨?_, ?_⟩ <;>
      simp [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hX0, hX1]

theorem not_P_96_left_matrix (D : Type*) [Ring D] [Nontrivial D] :
    ¬ P_96.left (Matrix (Fin 2) (Fin 2) D) := by
  intro h
  have hne : zeroFirstCol D ≠ ⊤ := by
    intro htop
    have h1 : (1 : Matrix (Fin 2) (Fin 2) D) ∈ zeroFirstCol D := htop ▸ Submodule.mem_top
    exact one_ne_zero (α := D) (by simpa [zeroFirstCol] using h1.1)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal _ hne
  have h01 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) D) ∈ M :=
    hLM ⟨by simp, by simp⟩
  have h11 : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) D) ∈ M :=
    hLM ⟨by simp, by simp⟩
  have h00 := h M hM _ h01 (Matrix.single 1 0 1)
  rw [Matrix.single_mul_single_same, one_mul] at h00
  have h1 : (1 : Matrix (Fin 2) (Fin 2) D) ∈ M := by
    have : (1 : Matrix (Fin 2) (Fin 2) D) = Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this]
    exact M.add_mem h00 h11
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

end R_187.Core

/-- `PROP_000096` (quasi-duo) fails on the right for `RING_000187 = M₂(R_186)`: there is a maximal
left ideal `M ⊇ {X | first column = 0}` containing `e₀₁` but not `e₀₁ e₁₀ = e₀₀`; the right-handed
statement follows by the transpose anti-automorphism. -/
@[dart_ring_property]
theorem not_P_96_right_R_187 : ¬ P_96.right R_187 := fun h =>
  R_187.Core.not_P_96_left_matrix R_186 (P_96.well_defined (Matrix.transposeRingEquiv (Fin 2) R_186).symm h)

end

section

namespace R_187.Core

/-- Over a domain `D`, a nonzero idempotent `2 × 2` matrix other than `1` has trace `1`. -/
theorem trace_eq_one_of_idempotent {D : Type*} [CommRing D] [IsDomain D] (a b c d : D)
    (h11 : a * a + b * c = a) (h12 : a * b + b * d = b) (h21 : c * a + d * c = c)
    (h22 : c * b + d * d = d) (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (h1 : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1)) : a + d = 1 := by
  by_contra ht
  have ht' : a + d - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hb : b = 0 := by
    have : b * (a + d - 1) = 0 := by linear_combination h12
    exact (mul_eq_zero.mp this).resolve_right ht'
  have hc : c = 0 := by
    have : c * (a + d - 1) = 0 := by linear_combination h21
    exact (mul_eq_zero.mp this).resolve_right ht'
  have had : a = d := by
    have : (a - d) * (a + d - 1) = 0 := by
      linear_combination h11 - h22
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ht')
  subst hb hc had
  have : a * (a - 1) = 0 := by linear_combination h11
  rcases mul_eq_zero.mp this with h | h
  · exact h0 ⟨h, rfl, rfl, h⟩
  · exact h1 ⟨sub_eq_zero.mp h, rfl, rfl, sub_eq_zero.mp h⟩

end R_187.Core

/-- `PROP_000144` (compressible) for `RING_000187 = M₂(R_186)`: every nonzero idempotent is full.
For `e = !![a, b; c, d]` the sum `E₀₀ e E₀₀ + E₀₁ e E₁₀ + E₁₀ e E₀₁ + E₁₁ e E₁₁` is
`(a + d) · 1`, and `a + d = 1` for an idempotent `e ≠ 0, 1` over the domain `R_186`
(`R_187.Core.trace_eq_one_of_idempotent`); for `e = 1` it is trivially full. -/
@[dart_ring_property]
theorem P_144_R_187 : P_144 R_187 := by
  refine p144_of_forall_full fun e he he0 => ?_
  change Matrix (Fin 2) (Fin 2) R_186 at e
  by_cases he1 : e = 1
  · exact ⟨1, fun _ => 1, fun _ => 1, by simp [he1]⟩
  · have hee : e * e = e := he.eq
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : R_186, e = !![a, b; c, d] :=
      ⟨e 0 0, e 0 1, e 1 0, e 1 1, Matrix.eta_fin_two e⟩
    have h11 := congrFun (congrFun hee 0) 0
    have h12 := congrFun (congrFun hee 0) 1
    have h21 := congrFun (congrFun hee 1) 0
    have h22 := congrFun (congrFun hee 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h11 h12 h21 h22
    have h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      apply he0
      exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
    have h1 : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      exact he1 (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp)
    have ht := R_187.Core.trace_eq_one_of_idempotent a b c d h11 h12 h21 h22 h0 h1
    refine ⟨4, ![Matrix.single 0 0 1, Matrix.single 0 1 1, Matrix.single 1 0 1, Matrix.single 1 1 1],
      ![Matrix.single 0 0 1, Matrix.single 1 0 1, Matrix.single 0 1 1, Matrix.single 1 1 1], ?_⟩
    change ∑ i : Fin 4, (![Matrix.single 0 0 1, Matrix.single 0 1 1, Matrix.single 1 0 1,
      Matrix.single 1 1 1] i : Matrix (Fin 2) (Fin 2) R_186) * !![a, b; c, d] *
      (![Matrix.single 0 0 1, Matrix.single 1 0 1, Matrix.single 0 1 1,
        Matrix.single 1 1 1] i : Matrix (Fin 2) (Fin 2) R_186) = 1
    rw [Fin.sum_univ_four]
    have key : (Matrix.single 0 0 1 * !![a, b; c, d] * Matrix.single 0 0 1 +
        Matrix.single 0 1 1 * !![a, b; c, d] * Matrix.single 1 0 1 +
        (Matrix.single 1 0 1 * !![a, b; c, d] * Matrix.single 0 1 1 +
          Matrix.single 1 1 1 * !![a, b; c, d] * Matrix.single 1 1 1) :
        Matrix (Fin 2) (Fin 2) R_186) = (a + d) • (1 : Matrix (Fin 2) (Fin 2) R_186) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [add_assoc, key, ht, one_smul]

end

section

/-- `R_187 = M₂(R_186)` is countable: finitely many entries in the countable ring `R_186`. -/
@[dart_ring_property]
theorem P_149_R_187 : P_149 R_187 := by
  dsimp [P_149]
  infer_instance

end

section

open P158 Matrix

/-! ### `M₂(D)` is IC for a commutative UFD `D`; `RING_000187` is IC (`PROP_000158`)

Elementwise, via Khurana–Lam's `IC R ↔ RegUReg R` (`ic_iff_regUReg`): every regular `x ∈ M₂(D)` is
unit-regular.

* `det x` a unit: `x` is a unit, take `u = x⁻¹`.
* Otherwise `x y x = x` forces `det x = 0`.  Over a UFD a `2 × 2` matrix of determinant `0` is an
  outer product `x = λ pᵀ` (`exists_outer`: factor a nonzero row as `g · p` with `p` relatively
  prime, then the other row is a multiple of `p`).  Then `x y x = s · x` with `s = pᵀ y λ`, so
  `s = 1` when `x ≠ 0`: `p` and `λ` are unimodular, `pᵀ q = 1 = q'ᵀ λ` (`q = yλ`, `q' = yᵀp`).
  The determinant-`1` matrices `B = [[q₀, -p₁], [q₁, p₀]]`, `A = [[q'₀, q'₁], [-λ₁, λ₀]]` satisfy
  `pᵀB = e₀ᵀ`, `Aλ = e₀`, so `u = BA` is a unit with `pᵀ u λ = 1`, i.e. `x u x = x`.

This is the elementary form of the Morita argument "rank-one projective summands of `D²` are free
since `Pic D = 0`". -/

namespace R_187

variable {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

/-- A `2 × 2` matrix `[[a, b], [c, d]]` of determinant `0` over a UFD is an outer product. -/
theorem exists_outer (a b c d : D) (h : a * d = b * c) :
    ∃ l₀ l₁ p₀ p₁ : D, a = l₀ * p₀ ∧ b = l₀ * p₁ ∧ c = l₁ * p₀ ∧ d = l₁ * p₁ := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    by_cases hc : c = 0
    · subst hc
      exact ⟨0, d, 0, 1, by simp, by simp, by simp, by simp⟩
    · obtain ⟨c', d', g, -, hc', hd'⟩ := UniqueFactorizationMonoid.exists_reduced_factors c hc d
      exact ⟨0, g, c', d', by simp, by simp, hc'.symm, hd'.symm⟩
  · by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
      have hc : c = 0 := by
        rcases mul_eq_zero.mp (by rw [← h]; ring : b * c = 0) with h1 | h1
        · exact absurd h1 hb
        · exact h1
      subst hc
      exact ⟨b, d, 0, 1, by simp, by simp, by simp, by simp⟩
    · obtain ⟨a', b', g, hrel, ha', hb'⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
      have hg : g ≠ 0 := by rintro rfl; exact ha (by rw [← ha', zero_mul])
      have ha0 : a' ≠ 0 := by rintro rfl; exact ha (by rw [← ha', mul_zero])
      have h1 : a' * d = b' * c := by
        apply mul_left_cancel₀ hg
        rw [← mul_assoc, ha', ← mul_assoc, hb', h]
      obtain ⟨μ, hμ⟩ := hrel.dvd_of_dvd_mul_left (⟨d, h1.symm⟩ : a' ∣ b' * c)
      have hd : d = μ * b' := by
        apply mul_left_cancel₀ ha0
        rw [h1, hμ]; ring
      exact ⟨g, μ, a', b', ha'.symm, hb'.symm, by rw [hμ]; ring, hd⟩

/-- **`M₂(D)` has internal cancellation for every commutative UFD `D`**, elementwise. -/
theorem regUReg_matrix_two : RegUReg (Matrix (Fin 2) (Fin 2) D) := by
  rintro x ⟨y, hxy⟩
  by_cases hdet : IsUnit x.det
  · have hu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).mpr hdet
    exact ⟨hu.unit⁻¹, by rw [IsUnit.mul_val_inv, one_mul]⟩
  by_cases hx0 : x = 0
  · exact ⟨1, by simp [hx0]⟩
  have hdet0 : x.det = 0 := by
    have h1 := congrArg Matrix.det hxy
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have h2 : x.det * (x.det * y.det - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨_, sub_eq_zero.mp h3⟩) hdet
  rw [Matrix.det_fin_two] at hdet0
  obtain ⟨l₀, l₁, p₀, p₁, ha, hb, hc, hd⟩ :=
    exists_outer (x 0 0) (x 0 1) (x 1 0) (x 1 1) (sub_eq_zero.mp hdet0)
  have hx : x = !![l₀ * p₀, l₀ * p₁; l₁ * p₀, l₁ * p₁] := by
    rw [Matrix.eta_fin_two x, ha, hb, hc, hd]
  set q₀ := y 0 0 * l₀ + y 0 1 * l₁
  set q₁ := y 1 0 * l₀ + y 1 1 * l₁
  set s := p₀ * q₀ + p₁ * q₁ with hs
  have hxyx : x * y * x = s • x := by
    rw [hx, Matrix.eta_fin_two y]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hs, q₀, q₁] <;> ring
  have hs1 : s = 1 := by
    rw [hxyx] at hxy
    have hne : ∃ i j, x i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx0 (Matrix.ext hcon)
    obtain ⟨i, j, hij⟩ := hne
    have := congrArg (fun m => m i j) hxy
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact (mul_eq_right₀ hij).mp this
  set r₀ := p₀ * y 0 0 + p₁ * y 1 0
  set r₁ := p₀ * y 0 1 + p₁ * y 1 1
  have hr : r₀ * l₀ + r₁ * l₁ = s := by simp only [hs, q₀, q₁, r₀, r₁]; ring
  let B : Matrix (Fin 2) (Fin 2) D := !![q₀, -p₁; q₁, p₀]
  let A : Matrix (Fin 2) (Fin 2) D := !![r₀, r₁; -l₁, l₀]
  have hBA : IsUnit (B * A) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    have : (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = s * s := by
      simp only [B, A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [show q₀ * p₀ - -p₁ * q₁ = r₀ * l₀ + r₁ * l₁ by rw [hr, hs]; ring]; ring
    rw [this, hs1, mul_one]; exact isUnit_one
  refine ⟨hBA.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have key : x * (B * A) * x = (s * s) • x := by
    rw [hx]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, A, Matrix.mul_apply, hs, q₀, q₁, r₀, r₁] <;> ring
  rw [key, hs1, mul_one, one_smul]

/-- **`M₂(D)` is an IC ring for every commutative UFD `D`.** -/
theorem ic_matrix_two : IC (Matrix (Fin 2) (Fin 2) D) := ic_iff_regUReg.mpr regUReg_matrix_two

end R_187

/-- **`RING_000187 = M₂(R_186)` is an IC ring** (`PROP_000158`): `R_186 = (1 + I)⁻¹ℚ[a, b, c]` is a
UFD (a localization of `ℚ[a, b, c]`), and `M₂` of a commutative UFD is IC
(`R_187.ic_matrix_two`). -/
@[dart_ring_property]
theorem P_158_R_187 : P_158 R_187 := R_187.ic_matrix_two (D := R_186)

end

end DartLean
