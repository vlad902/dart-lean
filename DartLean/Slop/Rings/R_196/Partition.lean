module

public import DartLean.Slop.Rings.R_196.EmbeddingReduction

@[expose] public section

/-! # `R_196`, stream B: the partition lemma over a semifir

Cohn, *Free Ideal Rings and Localization in General Rings*, Lemma 2.3.15 p. 119 (partition
lemma), via the trivialization of a relation (Thm 2.3.1 / Cor 2.3.2); cf. Cohn–Dicks 1976,
*Localization in semifirs II*, Lemma 3.

Let `R` be a semifir (f.g. left ideals free, IBN) and `PQ = [[A, C], [0, B]]` with `A`, `B` full.
Put `φ : Rⁿ → Rᶥ`, `v ↦ v · Q_left` (`Q_left` = the first `ι` columns of `Q`). Its range is f.g.,
hence free, hence projective, so `Rⁿ ≃ ker φ × range φ` with free summands; the rows of the
bottom block of `P` lie in `ker φ`. Choosing bases gives `T ∈ GLₙ(R)` with `PT⁻¹` and `TQ` block
upper-triangular; the diagonal blocks multiply to `A` and `B`, and fullness of `A`, `B` plus IBN
force the blocks to be square. Hence factor-inversion is closed under block upper-triangular
matrices with full diagonal blocks (`factorInverting_fromBlocks_upper_of_semifir`), which is
specialised to the free algebra `A8` in `factorInverting_fromBlocks_upper`.
-/

open Matrix

namespace DartLean.FreeField.R196.Partition

variable {R : Type*} [Ring R]

/-- A left-linear map of row vectors is right multiplication by its matrix of images of the
standard basis. -/
theorem linearMap_eq_vecMul {m n : Type*} [Fintype m] [DecidableEq m]
    (g : (m → R) →ₗ[R] (n → R)) (v : m → R) :
    g v = v ᵥ* Matrix.of fun i => g (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum, vecMul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have : (fun j => if i = j then (1 : R) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this]
  rfl

theorem mul_apply_eq_vecMul {l m n : Type*} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (i : l) (j : n) : (X * Y) i j = (X i ᵥ* Y) j := rfl

/-- **Partition lemma, factor-inversion form** (Cohn *FIR* Lemma 2.3.15; Cohn–Dicks 1976
Lemma 3), over any semifir. -/
theorem factorInverting_fromBlocks_upper_of_semifir
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) [InvariantBasisNumber R]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Type*} [Ring S]
    (f : R →+* S) {A : Matrix ι ι R} {B : Matrix κ κ R} (hA : IsFullG A) (hB : IsFullG B)
    (hAf : FactorInverting f A) (hBf : FactorInverting f B) (C : Matrix ι κ R) :
    FactorInverting f (fromBlocks A C 0 B) := by
  intro P Q hPQ
  -- the relation `P_bottom · Q_left = 0`
  set φ : ((ι ⊕ κ) → R) →ₗ[R] (ι → R) := (Q.submatrix id Sum.inl).vecMulLinear with hφ
  have hPker : ∀ k, P (Sum.inr k) ∈ LinearMap.ker φ := by
    intro k
    rw [LinearMap.mem_ker, hφ, vecMulLinear_apply]
    funext i
    have := congrFun (congrFun hPQ (Sum.inr k)) (Sum.inl i)
    simpa [Matrix.mul_apply, vecMul, dotProduct] using this
  -- split `Rⁿ ≃ ker φ × range φ` with free summands
  have : Module.Finite R ↥(LinearMap.range φ) := Module.Finite.range φ
  have : Module.Free R ↥(LinearMap.range φ) :=
    semifir_free_fg_submodule_pi hfree _ (Module.Finite.iff_fg.mp ‹_›)
  have : Module.Projective R ↥(LinearMap.range φ) := Module.Projective.of_free
  obtain ⟨e, he⟩ := semifir_split_ker φ
  have : Module.Finite R ↥(LinearMap.ker φ) :=
    Module.Finite.of_surjective ((LinearMap.fst R _ _).comp e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)
  have : Module.Free R ↥(LinearMap.ker φ) :=
    semifir_free_fg_submodule_pi hfree _ (Module.Finite.iff_fg.mp ‹_›)
  have := Module.Free.ChooseBasisIndex.fintype R ↥(LinearMap.ker φ)
  have := Module.Free.ChooseBasisIndex.fintype R ↥(LinearMap.range φ)
  set bK := (Module.Free.chooseBasis R ↥(LinearMap.ker φ)).reindex (Fintype.equivFin _)
  set bI := (Module.Free.chooseBasis R ↥(LinearMap.range φ)).reindex (Fintype.equivFin _)
  set a := Fintype.card (Module.Free.ChooseBasisIndex R ↥(LinearMap.ker φ))
  set b := Fintype.card (Module.Free.ChooseBasisIndex R ↥(LinearMap.range φ))
  -- the coordinate isomorphism `E : Rⁿ ≃ R^(b + a)` (range coordinates first)
  let E : ((ι ⊕ κ) → R) ≃ₗ[R] ((Fin b ⊕ Fin a) → R) :=
    e ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ (bI.equivFun.prodCongr bK.equivFun) ≪≫ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin b) (Fin a) R R).symm
  have hEker : ∀ x ∈ LinearMap.ker φ, ∀ j, E x (Sum.inl j) = 0 := by
    intro x hx j
    simp [E, he x hx]
  have hEsymm : ∀ w : (Fin b ⊕ Fin a) → R, (∀ j, w (Sum.inl j) = 0) →
      E.symm w ∈ LinearMap.ker φ := by
    intro w hw
    obtain ⟨k, hk⟩ : ∃ k : ↥(LinearMap.ker φ), bK.equivFun k = fun j => w (Sum.inr j) :=
      ⟨bK.equivFun.symm _, bK.equivFun.apply_symm_apply _⟩
    have : E.symm w = k := by
      rw [LinearEquiv.symm_apply_eq]
      funext j
      rcases j with j | j
      · simp [E, he k k.property, hw]
      · have := congrFun hk j
        simp only [Module.Basis.equivFun_apply] at this
        simp [E, he k k.property, this]
    rw [this]
    exact k.property
  -- the matrices of `E` and `E⁻¹` (acting on row vectors)
  set M : Matrix (ι ⊕ κ) (Fin b ⊕ Fin a) R := of fun i => E (Pi.single i 1) with hM
  set M' : Matrix (Fin b ⊕ Fin a) (ι ⊕ κ) R := of fun j => E.symm (Pi.single j 1) with hM'
  have hEM : ∀ v, E v = v ᵥ* M := fun v => linearMap_eq_vecMul E.toLinearMap v
  have hEM' : ∀ w, E.symm w = w ᵥ* M' := fun w => linearMap_eq_vecMul E.symm.toLinearMap w
  have hMM' : M * M' = 1 := by
    ext i j
    rw [mul_apply_eq_vecMul, ← hEM']
    change E.symm (E (Pi.single i 1)) j = _
    rw [LinearEquiv.symm_apply_apply, one_eq_pi_single]
  have hM'M : M' * M = 1 := by
    ext i j
    rw [mul_apply_eq_vecMul, ← hEM]
    change E (E.symm (Pi.single i 1)) j = _
    rw [LinearEquiv.apply_symm_apply, one_eq_pi_single]
  -- `P' = P E`, `Q' = E⁻¹ Q` are block upper-triangular
  set P' := P * M with hP'
  set Q' := M' * Q with hQ'
  have hP'Q' : P' * Q' = P * Q := by
    rw [hP', hQ', Matrix.mul_assoc, ← Matrix.mul_assoc M, hMM', Matrix.one_mul]
  have hP'0e : ∀ k j, P' (Sum.inr k) (Sum.inl j) = 0 := by
    intro k j
    rw [hP', mul_apply_eq_vecMul, ← hEM]
    exact hEker _ (hPker k) j
  have hQ'0e : ∀ j i, Q' (Sum.inr j) (Sum.inl i) = 0 := by
    intro j i
    have hk := hEsymm (Pi.single (Sum.inr j) 1) (fun j' => by simp)
    rw [LinearMap.mem_ker, hφ, vecMulLinear_apply] at hk
    have := congrFun hk i
    rw [hQ', mul_apply_eq_vecMul]
    simpa [vecMul, dotProduct, mul_apply, hM'] using this
  have hP'0 : P'.toBlocks₂₁ = 0 := by ext k j; exact hP'0e k j
  have hQ'0 : Q'.toBlocks₂₁ = 0 := by ext j i; exact hQ'0e j i
  have hblk := hPQ
  rw [← hP'Q', ← fromBlocks_toBlocks P', ← fromBlocks_toBlocks Q', hP'0, hQ'0,
    fromBlocks_multiply, fromBlocks_inj] at hblk
  obtain ⟨h11, -, -, h22⟩ := hblk
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at h11 h22
  -- block sizes
  have hb : Fintype.card ι ≤ b := by
    by_contra h
    exact hA b (by omega) (factorsThrough_of_eq_mul _ _ h11 (by simp))
  have ha : Fintype.card κ ≤ a := by
    by_contra h
    exact hB a (by omega) (factorsThrough_of_eq_mul _ _ h22 (by simp))
  have hcard : Fintype.card ι + Fintype.card κ = b + a := by
    simpa using card_eq_of_linearEquiv R E
  let σ : ι ≃ Fin b := Fintype.equivFinOfCardEq (by omega)
  let τ : κ ≃ Fin a := Fintype.equivFinOfCardEq (by omega)
  -- the diagonal blocks, made square
  have hA' : P'.toBlocks₁₁.submatrix id σ * Q'.toBlocks₁₁.submatrix σ id = A := by
    rw [submatrix_mul_equiv, h11, submatrix_id_id]
  have hB' : P'.toBlocks₂₂.submatrix id τ * Q'.toBlocks₂₂.submatrix τ id = B := by
    rw [submatrix_mul_equiv, h22, submatrix_id_id]
  obtain ⟨hP1, hQ1⟩ := hAf _ _ hA'
  obtain ⟨hP4, hQ4⟩ := hBf _ _ hB'
  let g : ι ⊕ κ ≃ Fin b ⊕ Fin a := Equiv.sumCongr σ τ
  have hPe : P'.submatrix id g = fromBlocks (P'.toBlocks₁₁.submatrix id σ)
      (P'.toBlocks₁₂.submatrix id τ) 0 (P'.toBlocks₂₂.submatrix id τ) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hP'0e _ _
    · rfl
  have hQe : Q'.submatrix g id = fromBlocks (Q'.toBlocks₁₁.submatrix σ id)
      (Q'.toBlocks₁₂.submatrix σ id) 0 (Q'.toBlocks₂₂.submatrix τ id) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hQ'0e _ _
    · rfl
  -- `T = E⁻¹` (reindexed) is invertible over `R`
  have hT : IsUnit (M'.submatrix g id) := by
    refine ⟨⟨M'.submatrix g id, M.submatrix id g, ?_, ?_⟩, rfl⟩
    · rw [show M'.submatrix g id = M'.submatrix g (Equiv.refl _) from rfl,
        show M.submatrix id g = M.submatrix (Equiv.refl _) g from rfl, submatrix_mul_equiv,
        hM'M, submatrix_one_equiv]
    · rw [submatrix_mul_equiv, hMM', submatrix_id_id]
  have hTinv : IsUnit (M.submatrix id g) := by
    refine ⟨⟨M.submatrix id g, M'.submatrix g id, ?_, ?_⟩, rfl⟩
    · rw [submatrix_mul_equiv, hMM', submatrix_id_id]
    · rw [show M'.submatrix g id = M'.submatrix g (Equiv.refl _) from rfl,
        show M.submatrix id g = M.submatrix (Equiv.refl _) g from rfl, submatrix_mul_equiv,
        hM'M, submatrix_one_equiv]
  have hPfac : P = P'.submatrix id g * M'.submatrix g id := by
    rw [submatrix_mul_equiv, hP', Matrix.mul_assoc, hMM', Matrix.mul_one, submatrix_id_id]
  have hQfac : Q = M.submatrix id g * Q'.submatrix g id := by
    rw [submatrix_mul_equiv, hQ', ← Matrix.mul_assoc, hMM', Matrix.one_mul, submatrix_id_id]
  constructor
  · rw [hPfac, Matrix.map_mul, hPe, fromBlocks_map, Matrix.map_zero _ (map_zero f)]
    exact (isUnit_fromBlocks_upper hP1 hP4 _).mul (hT.map f.mapMatrix)
  · rw [hQfac, Matrix.map_mul, hQe, fromBlocks_map, Matrix.map_zero _ (map_zero f)]
    exact (hTinv.map f.mapMatrix).mul (isUnit_fromBlocks_upper hQ1 hQ4 _)


/-- The free algebra `A8 = ℚ⟨x_ij, x'_ij⟩` is a semifir (`FA.free_of_ideal`, Cohn *FIR*
Thm 2.5.3 + 2.4.6), as a `P_15` fact. -/
theorem P_15_A8 : P_15 A8 :=
  P_15.well_defined
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 8)).symm.toRingEquiv
    ⟨fun I _ => FA.free_of_ideal I, FA.invariantBasisNumber_fa⟩

/-- (A3) **The partition lemma over `A8`**: factor-inversion is closed under block
upper-triangular matrices with full diagonal blocks. -/
theorem factorInverting_fromBlocks_upper {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Type*} [Ring S] (f : A8 →+* S) {A : Matrix ι ι A8} {B : Matrix κ κ A8}
    (hA : IsFullG A) (hB : IsFullG B) (hAf : FactorInverting f A) (hBf : FactorInverting f B)
    (C : Matrix ι κ A8) : FactorInverting f (fromBlocks A C 0 B) :=
  have : InvariantBasisNumber A8 := P_15_A8.2
  factorInverting_fromBlocks_upper_of_semifir P_15_A8.1 f hA hB hAf hBf C

end DartLean.FreeField.R196.Partition
