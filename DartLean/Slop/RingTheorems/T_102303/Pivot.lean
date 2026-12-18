module

public import DartLean.Slop.RingTheorems.T_102303.Action
public import DartLean.Slop.Localization.UnivLocSpecialization

@[expose] public section

/-! # Finite pivot selection under generator interpretations -/

namespace DartLean.PrincipallyInjectiveMcCoy

open Matrix

universe u

variable {R : Type u} [Ring R]

/-- An accepted or rejected scalar remains so under a left translate. -/
theorem decided_of_translate {b a : R} (ha : Generates b a ∨ b * a = 0) (t : R) :
    Generates (t * b) a ∨ (t * b) * a = 0 :=
  ha.imp (·.translate t) (fun h => by rw [mul_assoc, h, mul_zero])

/-- After finitely many decisions, each scalar either generates the same right ideal or
annihilates the chosen translate. -/
theorem exists_translate_deciding (hp : P_95.left R) {b : R} (hb : b ≠ 0) (F : Finset R) :
    ∃ l : R, l * b ≠ 0 ∧ ∀ a ∈ F, Generates (l * b) a ∨ (l * b) * a = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simpa, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨l, hl, hF⟩ := ih
    rcases translate_or_generates hp (b := l * b) (a := a) with h | ⟨t, ht, hzero⟩
    · exact ⟨l, hl, fun x hx => (Finset.mem_insert.mp hx).elim (fun e => e ▸ Or.inl h) (hF x)⟩
    · refine ⟨t * l, by simpa only [mul_assoc] using ht, fun x hx => ?_⟩
      rw [mul_assoc t l b]
      exact (Finset.mem_insert.mp hx).elim (fun e => e ▸ Or.inr hzero)
        (fun hx => decided_of_translate (hF x hx) t)

theorem Interprets.mem_of_decided {D : Type u} [Ring D] {K : Subring R} {φ : K →+* D}
    {b a : R} (h : Interprets b φ) (ha : Generates b a ∨ b * a = 0) : a ∈ K :=
  ha.elim h.mem_of_generates h.mem_of_mul_eq_zero

/-- Apply an interpretation entrywise to a matrix in its carrier. -/
def interpretMatrix {D : Type u} [Ring D] {ι κ : Type*} {K : Subring R}
    (φ : K →+* D) (A : Matrix ι κ R) (hA : ∀ i j, A i j ∈ K) : Matrix ι κ D :=
  fun i j => φ ⟨A i j, hA i j⟩

private theorem eq_one_of_left_mul_eq_one_of_isUnit {D : Type*} [Monoid D] {a b : D}
    (ha : IsUnit a) (hab : a * b = 1) : b * a = 1 := by
  obtain ⟨a, rfl⟩ := ha
  have hb : b = ↑a⁻¹ := by
    calc b = (↑a⁻¹ : D) * (↑a * b) := by simp [← mul_assoc]
         _ = ↑a⁻¹ := by rw [hab, mul_one]
  rw [hb]
  exact a.inv_mul

private theorem schur_right_inverse {D : Type*} [Ring D] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A B : Matrix (ι ⊕ κ) (ι ⊕ κ) D)
    (hAB : A * B = 1) {d : Matrix ι ι D} (hd : d * A.toBlocks₁₁ = 1) :
    (A.toBlocks₂₂ - A.toBlocks₂₁ * d * A.toBlocks₁₂) * B.toBlocks₂₂ = 1 := by
  have h12 := congrArg Matrix.toBlocks₁₂ hAB
  have h22 := congrArg Matrix.toBlocks₂₂ hAB
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply,
    toBlocks_fromBlocks₁₂, ← fromBlocks_one, toBlocks_fromBlocks₁₂] at h12
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply,
    toBlocks_fromBlocks₂₂, ← fromBlocks_one, toBlocks_fromBlocks₂₂] at h22
  have h12' : B.toBlocks₁₂ + d * A.toBlocks₁₂ * B.toBlocks₂₂ = 0 := by
    have h := congrArg (d * ·) h12
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hd, Matrix.one_mul, Matrix.mul_zero] using h
  have h12'' : B.toBlocks₁₂ = -(d * A.toBlocks₁₂ * B.toBlocks₂₂) := eq_neg_of_add_eq_zero_left h12'
  rw [h12''] at h22
  calc
    _ = A.toBlocks₂₁ * -(d * A.toBlocks₁₂ * B.toBlocks₂₂) + A.toBlocks₂₂ * B.toBlocks₂₂ := by
      rw [Matrix.sub_mul, Matrix.mul_neg, neg_add_eq_sub]
      simp only [Matrix.mul_assoc]
    _ = 1 := h22

private theorem isUnit_of_schur {D : Type*} [Ring D] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix (ι ⊕ κ) (ι ⊕ κ) D)
    {d : Matrix ι ι D} (ha : IsUnit A.toBlocks₁₁) (hd : A.toBlocks₁₁ * d = 1)
    (hs : IsUnit (A.toBlocks₂₂ - A.toBlocks₂₁ * d * A.toBlocks₁₂)) : IsUnit A := by
  have hd' : d = Ring.inverse A.toBlocks₁₁ := by
    calc d = Ring.inverse A.toBlocks₁₁ * (A.toBlocks₁₁ * d) := by
          rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ ha, Matrix.one_mul]
         _ = _ := by rw [hd, Matrix.mul_one]
  rw [← fromBlocks_toBlocks A]
  exact FreeField.isUnit_fromBlocks_of_schur ha (hd' ▸ hs)

private theorem eq_one_from_reindex {D : Type*} [Ring D] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι D} (σ τ : κ ≃ ι)
    (h : B.submatrix τ σ * A.submatrix σ τ = 1) : B * A = 1 := by
  rw [submatrix_mul_equiv] at h
  exact submatrix_equiv_eq_one_iff.mp h

/-- Finite adaptive pivot choices guarantee that a square matrix with a right inverse has
a left inverse after any interpretation of any subsequent nonzero translate. -/
theorem exists_translate_for_matrix (hp : P_95.left R) (hm : P_156.left R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {b : R} (hb : b ≠ 0) :
    ∃ l : R, l * b ≠ 0 ∧
      ∀ (t : R) {D : Type u} [Ring D] [Nontrivial D] {K : Subring R} (φ : K →+* D),
        Interprets (t * (l * b)) φ →
        ∃ hA : ∀ i j, A i j ∈ K,
          ∀ B, interpretMatrix φ A hA * B = 1 → B * interpretMatrix φ A hA = 1 := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨1, by simpa, ?_⟩
    intro t D _ _ K φ hφ
    exact ⟨fun i _ => Fin.elim0 i, fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let F : Finset R := Finset.univ.image (fun p : Fin (n + 1) × Fin (n + 1) => A p.1 p.2)
    obtain ⟨s, hs, hF⟩ := exists_translate_deciding hp hb F
    have hDec (i j) : Generates (s * b) (A i j) ∨ (s * b) * A i j = 0 :=
      hF _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    by_cases hPivot : ∃ i j, Generates (s * b) (A i j)
    · obtain ⟨i, j, hij⟩ := hPivot
      obtain ⟨d, hd⟩ := hij
      let σ : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans ((finCongr (Nat.add_comm 1 n)).trans (Equiv.swap 0 i))
      let τ : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans ((finCongr (Nat.add_comm 1 n)).trans (Equiv.swap 0 j))
      have hσ : σ (Sum.inl 0) = i := by
        change Equiv.swap 0 i ((finCongr (Nat.add_comm 1 n)) (finSumFinEquiv (Sum.inl 0))) = i
        rw [show ((finCongr (Nat.add_comm 1 n)) (finSumFinEquiv (Sum.inl 0))) = 0 by apply Fin.ext; rfl]
        exact Equiv.swap_apply_left _ _
      have hτ : τ (Sum.inl 0) = j := by
        change Equiv.swap 0 j ((finCongr (Nat.add_comm 1 n)) (finSumFinEquiv (Sum.inl 0))) = j
        rw [show ((finCongr (Nat.add_comm 1 n)) (finSumFinEquiv (Sum.inl 0))) = 0 by apply Fin.ext; rfl]
        exact Equiv.swap_apply_left _ _
      let A₀ := A.submatrix σ τ
      let C : Matrix (Fin n) (Fin n) R := fun k m =>
        A₀ (Sum.inr k) (Sum.inr m) - A₀ (Sum.inr k) (Sum.inl 0) * d * A₀ (Sum.inl 0) (Sum.inr m)
      obtain ⟨r, hr, hrec⟩ := ih C hs
      refine ⟨r * s, by simpa only [mul_assoc] using hr, ?_⟩
      intro t D _ _ K φ hφ
      have hφ' : Interprets ((t * r) * (s * b)) φ := by simpa only [mul_assoc] using hφ
      have hA (k m) : A k m ∈ K := hφ'.mem_of_decided (decided_of_translate (hDec k m) _)
      obtain ⟨hC, hCI⟩ := hrec t φ (by simpa only [mul_assoc] using hφ')
      refine ⟨hA, fun B hAB => eq_one_from_reindex σ τ ?_⟩
      let X := (interpretMatrix φ A hA).submatrix σ τ
      let Y := B.submatrix τ σ
      have hXY : X * Y = 1 := by
        dsimp only [X, Y]
        rw [submatrix_mul_equiv, hAB, submatrix_one_equiv]
      let d' : K := ⟨d, hφ'.mem_of_generates ((inverse_generates hp hm hd).translate (t * r))⟩
      let a' : K := ⟨A i j, hA i j⟩
      have ha' : IsUnit (φ a') := hφ'.isUnit_of_generates a' ((show Generates (s * b) (A i j) from ⟨d, hd⟩).translate _)
      have had : φ a' * φ d' = 1 := by
        have hz : ((t * r) * (s * b)) * ((a' * d' - 1 : K) : R) = 0 := by
          change (t * r * (s * b)) * (A i j * d - 1) = 0
          rw [mul_sub, mul_one, mul_assoc (t * r), ← mul_assoc (s * b), hd, sub_self]
        have hh := hφ'.eq_zero_of_mul_eq_zero (a' * d' - 1) hz
        simpa only [map_sub, map_mul, map_one, sub_eq_zero] using hh
      let D' : Matrix (Fin 1) (Fin 1) D := Matrix.scalar _ (φ d')
      have hcorner : X.toBlocks₁₁ = Matrix.scalar _ (φ a') := by
        ext k m
        rw [Subsingleton.elim k 0, Subsingleton.elim m 0]
        simp [X, Matrix.toBlocks₁₁, interpretMatrix, Matrix.scalar_apply, a', hσ, hτ]
      have hcornerUnit : IsUnit X.toBlocks₁₁ := by
        rw [hcorner]
        exact ha'.map (Matrix.scalar (Fin 1))
      have hXD : X.toBlocks₁₁ * D' = 1 := by
        rw [hcorner, show D' = Matrix.scalar _ (φ d') from rfl, ← map_mul, had, map_one]
      have hDX : D' * X.toBlocks₁₁ = 1 := eq_one_of_left_mul_eq_one_of_isUnit hcornerUnit hXD
      have hSchur : X.toBlocks₂₂ - X.toBlocks₂₁ * D' * X.toBlocks₁₂ = interpretMatrix φ C hC := by
        ext k m
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, D',
          Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.toBlocks₂₁,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, X, interpretMatrix]
        let z (p q : Fin 1 ⊕ Fin n) : K := ⟨A₀ p q, hA (σ p) (τ q)⟩
        change φ (z (Sum.inr k) (Sum.inr m)) -
          φ (z (Sum.inr k) (Sum.inl 0)) * φ d' * φ (z (Sum.inl 0) (Sum.inr m)) =
            φ ⟨C k m, hC k m⟩
        rw [← map_mul, ← map_mul, ← map_sub]
        rfl
      have hS := schur_right_inverse X Y hXY hDX
      rw [hSchur] at hS
      have hSU : IsUnit (interpretMatrix φ C hC) :=
        ⟨⟨_, _, hS, hCI _ hS⟩, rfl⟩
      exact eq_one_of_left_mul_eq_one_of_isUnit (isUnit_of_schur X hcornerUnit hXD (by simpa only [hSchur] using hSU)) hXY
    · refine ⟨s, hs, fun t D _ _ K φ hφ => ?_⟩
      have hzero (i j) : (t * (s * b)) * A i j = 0 := by
        have h := (hDec i j).resolve_left (fun h => hPivot ⟨i, j, h⟩)
        rw [mul_assoc, h, mul_zero]
      have hA (i j) : A i j ∈ K := hφ.mem_of_mul_eq_zero (hzero i j)
      refine ⟨hA, fun B hAB => ?_⟩
      have hz : interpretMatrix φ A hA = 0 := by
        ext i j
        exact hφ.eq_zero_of_mul_eq_zero ⟨A i j, hA i j⟩ (hzero i j)
      rw [hz, Matrix.zero_mul] at hAB
      have h00 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) D => M 0 0) hAB
      simp at h00

end DartLean.PrincipallyInjectiveMcCoy
