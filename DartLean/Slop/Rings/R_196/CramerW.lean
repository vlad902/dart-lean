module

public import DartLean.Slop.Rings.R_196.Partition

@[expose] public section

/-! # `R_196`, stream D: Cramer's rule for `W` with factor-inverting denominators

(A1): every element of `W = A_Σ` (`Σ = {X, X'}`) is the value
`a − x · M⁻¹ · u` of a display over `A = A8` whose denominator `M` is full over `A` and
factor-inverting for `toW : A → W` (Cohn *FIR* Thm 7.1.2, with the denominators tracked;
cf. Cohn–Dicks 1976 Lemma 3). The proof is `exists_dispVal` (`Cramer.lean`) transplanted to
`W`, by `UnivLoc.induction`:

* `toW r`: the empty display (an empty matrix is trivially full and factor-inverting);
* the entries of `X⁻¹`, `X'⁻¹`: the display `(X, −eⱼ, eᵢ, 0)`; `X` is factor-inverting because it
  is a matrix atom (one factor of `X = PQ` is invertible over `A`, and `X` itself is invertible
  over `W`, so the other factor is too);
* `+`, `·`: `dval_add`, `dval_mul`, with factor-inversion of `M ⊕ N` and `[[M, u y], [0, N]]`
  from the partition lemma (`Partition.factorInverting_fromBlocks_upper`).
-/

open Matrix

namespace DartLean.FreeField.R196.CramerW

variable {R : Type*} [Ring R] {S : Type*} [Ring S]

/-- An empty matrix is factor-inverting for any homomorphism. -/
theorem factorInverting_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (f : R →+* S) (M : Matrix ι ι R) : FactorInverting f M :=
  fun _ _ _ => ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩

/-- A **matrix atom** that becomes invertible under `f` is factor-inverting for `f`. -/
theorem factorInverting_of_atom {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S)
    {M : Matrix ι ι R} (hM : IsUnit (M.map f))
    (hatom : ∀ P Q : Matrix ι ι R, P * Q = M → IsUnit P ∨ IsUnit Q) : FactorInverting f M := by
  intro P Q hPQ
  have h : P.map f * Q.map f = M.map f := by rw [← Matrix.map_mul, hPQ]
  rcases hatom P Q hPQ with hP | hQ
  · obtain ⟨u, hu⟩ := hP.map f.mapMatrix
    rw [RingHom.mapMatrix_apply] at hu
    rw [← hu] at h ⊢
    refine ⟨u.isUnit, ?_⟩
    rw [← Units.isUnit_units_mul u, h]
    exact hM
  · obtain ⟨u, hu⟩ := hQ.map f.mapMatrix
    rw [RingHom.mapMatrix_apply] at hu
    rw [← hu] at h ⊢
    refine ⟨?_, u.isUnit⟩
    rw [← Units.isUnit_mul_units _ u, h]
    exact hM

section Display

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem dvalMap_of_isEmpty [IsEmpty ι] (f : R →+* S) (M : Matrix ι ι R) (u x : ι → R) (a : R) :
    dvalMap f M u x a = f a := by
  simp [dvalMap, dval, dotProduct]

theorem dvalMap_add (f : R →+* S) {M : Matrix ι ι R} {N : Matrix κ κ R}
    (hM : IsUnit (M.map f)) (hN : IsUnit (N.map f)) (u x : ι → R) (v y : κ → R) (a b : R) :
    dvalMap f (fromBlocks M 0 0 N) (Sum.elim u v) (Sum.elim x y) (a + b) =
      dvalMap f M u x a + dvalMap f N v y b := by
  have h := dval_add hM hN (f ∘ u) (f ∘ x) (f ∘ v) (f ∘ y) (f a) (f b)
  unfold dvalMap
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Sum.comp_elim, Sum.comp_elim, map_add]
  exact h

theorem dvalMap_mul (f : R →+* S) {M : Matrix ι ι R} {N : Matrix κ κ R}
    (hM : IsUnit (M.map f)) (hN : IsUnit (N.map f)) (u x : ι → R) (v y : κ → R) (a b : R) :
    dvalMap f (fromBlocks M (vecMulVec u y) 0 N) (Sum.elim (fun i => u i * b) v)
      (Sum.elim x (fun j => a * y j)) (a * b) = dvalMap f M u x a * dvalMap f N v y b := by
  have h := dval_mul hM hN (f ∘ u) (f ∘ x) (f ∘ v) (f ∘ y) (f a) (f b)
  unfold dvalMap
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Sum.comp_elim, Sum.comp_elim, map_mul]
  convert h using 3
  · ext i j; simp [vecMulVec_apply]
  · funext i; simp
  · funext i; simp

end Display

/-- The entries of the inverse of a `Σ`-matrix are display values. -/
theorem dvalMap_single {n : ℕ} {M : Matrix (Fin n) (Fin n) A8} (hM : SigW n M) (i j : Fin n) :
    dvalMap toW M (-Pi.single j 1) (Pi.single i 1) 0 = UnivLoc.invMat SigW M hM i j := by
  have h₁ : ∀ k : Fin n, (toW ∘ Pi.single k (1 : A8)) = Pi.single k 1 := by
    intro k; funext l; by_cases h : l = k <;> simp [h]
  have h₂ : (toW ∘ (-Pi.single j (1 : A8))) = -Pi.single j 1 := by
    rw [← h₁ j]; funext l; simp
  rw [dvalMap, dval, h₁, h₂, UnivLoc.invMat_eq_inverse]
  simp [mulVec_neg]

/-- **Cramer's rule for `W`** (A1), modulo stream A's inputs (`X`, `X'` full matrix atoms). -/
theorem exists_dvalMap_W_of (hX : IsFull Xmat) (hX' : IsFull Xmat')
    (atomX : ∀ P Q : Matrix (Fin 2) (Fin 2) A8, P * Q = Xmat → IsUnit P ∨ IsUnit Q)
    (atomX' : ∀ P Q : Matrix (Fin 2) (Fin 2) A8, P * Q = Xmat' → IsUnit P ∨ IsUnit Q)
    (p : W) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι A8) (u x : ι → A8) (a : A8),
      IsFullG M ∧ FactorInverting toW M ∧ p = dvalMap toW M u x a := by
  induction p using UnivLoc.induction with
  | h_of r =>
    exact ⟨Fin 0, inferInstance, inferInstance, 0, 0, 0, r, isFullG_of_isEmpty _,
      factorInverting_of_isEmpty _ _, (dvalMap_of_isEmpty _ _ _ _ _).symm⟩
  | h_inv n M hM i j =>
    refine ⟨Fin n, inferInstance, inferInstance, M, -Pi.single j 1, Pi.single i 1, 0, ?_, ?_,
      (dvalMap_single hM i j).symm⟩
    · obtain ⟨rfl, hM'⟩ := hM
      rw [finCongr_refl, reindex_refl_refl] at hM'
      rcases hM' with rfl | rfl
      · exact (isFullG_iff_isFull _).2 hX
      · exact (isFullG_iff_isFull _).2 hX'
    · have hU := UnivLoc.isUnit_map_toLoc hM
      obtain ⟨rfl, hM'⟩ := hM
      rw [finCongr_refl, reindex_refl_refl] at hM'
      rcases hM' with rfl | rfl
      · exact factorInverting_of_atom toW hU atomX
      · exact factorInverting_of_atom toW hU atomX'
  | h_add p q hp hq =>
    obtain ⟨ι, _, _, M, u, x, a, hM, hMf, rfl⟩ := hp
    obtain ⟨κ, _, _, N, v, y, b, hN, hNf, rfl⟩ := hq
    exact ⟨ι ⊕ κ, inferInstance, inferInstance, _, _, _, _, hM.fromBlocks_diag hN,
      Partition.factorInverting_fromBlocks_upper toW hM hN hMf hNf 0,
      (dvalMap_add toW hMf.isUnit hNf.isUnit u x v y a b).symm⟩
  | h_mul p q hp hq =>
    obtain ⟨ι, _, _, M, u, x, a, hM, hMf, rfl⟩ := hp
    obtain ⟨κ, _, _, N, v, y, b, hN, hNf, rfl⟩ := hq
    exact ⟨ι ⊕ κ, inferInstance, inferInstance, _, _, _, _, isFullG_fromBlocks_upper hM hN _,
      Partition.factorInverting_fromBlocks_upper toW hM hN hMf hNf (vecMulVec u y),
      (dvalMap_mul toW hMf.isUnit hNf.isUnit u x v y a b).symm⟩

end DartLean.FreeField.R196.CramerW
