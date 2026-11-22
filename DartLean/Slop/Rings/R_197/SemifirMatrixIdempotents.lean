module

public import DartLean.Slop.Modules.SemifirProjectiveFree
public import Mathlib.GroupTheory.GroupAction.Ring

@[expose] public section

/-! # Idempotent `2 × 2` matrices over a semifir, and lifting along a square-zero kernel

* `R_197.exists_factor` — over a ring `A` all of whose f.g. left ideals are free and which
  has IBN (a semifir, `P_15`), an idempotent `e ∈ M₂(A)` with `e ≠ 0, 1` factors as `e = c pᵀ`
  with `p · c = 1`.  The row space `P = A² e` and `Q = A² (1 − e)` are f.g. submodules of `A²`,
  hence free (`SemifirProjectiveFree.free_of_fg_of_basis`), with
  `P ⊕ Q = A²`; IBN forces `rk P + rk Q = 2`, and `e ≠ 0, 1` forces both ranks to be `1`.
* `R_197.exists_conj_single` — such an `e` is conjugate to `E₁₁`: with `e = c pᵀ`,
  `1 − e = c' p'ᵀ`, the matrix `V = [c c']` is invertible with inverse the rows `p, p'`, and
  `e = V E₁₁ V⁻¹`.
* `R_197.isIdempotentElem_iff` — idempotents of `M₂(A)`: `0`, `1`, conjugates of `E₁₁`.
* `R_197.exists_conj_of_sqZero` — idempotents congruent modulo a square-zero kernel are
  conjugate (`u = E e₀ + (1 − E)(1 − e₀)`).
-/

namespace DartLean

namespace R_197

open _root_.Matrix

variable {A : Type*} [Ring A]

/-- Right multiplication by `e` on row vectors, a left `A`-linear map. -/
def vecMulLin (e : Matrix (Fin 2) (Fin 2) A) : (Fin 2 → A) →ₗ[A] (Fin 2 → A) where
  toFun v := v ᵥ* e
  map_add' v w := add_vecMul e v w
  map_smul' a v := smul_vecMul a v e

theorem vecMul_self_of_mem {e : Matrix (Fin 2) (Fin 2) A} (he : IsIdempotentElem e)
    {x : Fin 2 → A} (hx : x ∈ LinearMap.range (vecMulLin e)) : x ᵥ* e = x := by
  obtain ⟨v, rfl⟩ := hx
  change v ᵥ* e ᵥ* e = v ᵥ* e
  rw [vecMul_vecMul, he.eq]

theorem vecMul_one_sub_of_mem {e : Matrix (Fin 2) (Fin 2) A} (he : IsIdempotentElem e)
    {x : Fin 2 → A} (hx : x ∈ LinearMap.range (vecMulLin e)) : x ᵥ* (1 - e) = 0 := by
  rw [vecMul_sub, vecMul_one, vecMul_self_of_mem he hx, sub_self]

theorem row_mem (e : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    e i ∈ LinearMap.range (vecMulLin e) :=
  ⟨Pi.single i 1, by change Pi.single i 1 ᵥ* e = e i; rw [single_one_vecMul]; rfl⟩

/-- `A² ≃ P × Q` for `P = A² e`, `Q = A² (1 − e)`. -/
noncomputable def splitEquiv {e : Matrix (Fin 2) (Fin 2) A} (he : IsIdempotentElem e) :
    (Fin 2 → A) ≃ₗ[A]
      ↥(LinearMap.range (vecMulLin e)) × ↥(LinearMap.range (vecMulLin (1 - e))) where
  toFun v := (⟨v ᵥ* e, v, rfl⟩, ⟨v ᵥ* (1 - e), v, rfl⟩)
  map_add' v w := by ext <;> simp [add_vecMul]
  map_smul' a v := by ext <;> simp [smul_vecMul]
  invFun pq := pq.1 + pq.2
  left_inv v := by
    change v ᵥ* e + v ᵥ* (1 - e) = v
    rw [← vecMul_add, add_sub_cancel, vecMul_one]
  right_inv pq := by
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := pq
    have he' : IsIdempotentElem (1 - e) := he.one_sub
    have hq1 : q ᵥ* e = 0 := by
      have := vecMul_one_sub_of_mem he' hq
      rwa [sub_sub_cancel] at this
    have hp1 : p ᵥ* (1 - e) = 0 := vecMul_one_sub_of_mem he hp
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (p + q) ᵥ* e = p
      rw [add_vecMul, hq1, add_zero, vecMul_self_of_mem he hp]
    · change (p + q) ᵥ* (1 - e) = q
      rw [add_vecMul, hp1, zero_add, vecMul_self_of_mem he' hq]

theorem fg_range (e : Matrix (Fin 2) (Fin 2) A) : (LinearMap.range (vecMulLin e)).FG := by
  rw [LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

/-- A free f.g. submodule `P ≤ A²` with a basis of one element is `A p` with `p` torsion-free. -/
theorem exists_gen_of_card_eq_one [Nontrivial A] {P : Submodule A (Fin 2 → A)} {ι : Type*}
    [Fintype ι] (b : Module.Basis ι A P) (h1 : Fintype.card ι = 1) :
    ∃ p ∈ P, (∀ x ∈ P, ∃ a : A, x = a • p) ∧ ∀ a : A, a • p = 0 → a = 0 := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
  refine ⟨b i₀, (b i₀).property, fun x hx => ⟨b.repr ⟨x, hx⟩ i₀, ?_⟩, fun a ha => ?_⟩
  · have h := b.sum_repr ⟨x, hx⟩
    have hsum : ∑ i, b.repr ⟨x, hx⟩ i • b i = b.repr ⟨x, hx⟩ i₀ • b i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi => absurd (hi₀ i) hi) (by simp)]
    rw [hsum] at h
    exact (congrArg Subtype.val h).symm
  · have h : a • b i₀ = 0 := Subtype.ext ha
    have := b.linearIndependent
    rw [linearIndependent_iff'] at this
    exact this {i₀} (fun _ => a) (by simpa using h) i₀ (Finset.mem_singleton_self _)

/-- **Rank count**: `P` and `Q` are free of ranks summing to `2`. -/
theorem exists_rank_one (hfree : ∀ I : Ideal A, I.FG → Module.Free A I) [InvariantBasisNumber A]
    [Nontrivial A] {e : Matrix (Fin 2) (Fin 2) A} (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) :
    ∃ p ∈ LinearMap.range (vecMulLin e),
      (∀ x ∈ LinearMap.range (vecMulLin e), ∃ a : A, x = a • p) ∧ ∀ a : A, a • p = 0 → a = 0 := by
  set P := LinearMap.range (vecMulLin e)
  set Q := LinearMap.range (vecMulLin (1 - e))
  have : Module.Free A P := SemifirProjectiveFree.free_of_fg_of_basis hfree (Pi.basisFun A (Fin 2)) P (fg_range e)
  have : Module.Free A Q := SemifirProjectiveFree.free_of_fg_of_basis hfree (Pi.basisFun A (Fin 2)) Q (fg_range (1 - e))
  have : Module.Finite A P := Module.Finite.iff_fg.mpr (fg_range e)
  have : Module.Finite A Q := Module.Finite.iff_fg.mpr (fg_range (1 - e))
  let bP := Module.Free.chooseBasis A P
  let bQ := Module.Free.chooseBasis A Q
  have : Finite (Module.Free.ChooseBasisIndex A P) := Module.Finite.finite_basis bP
  have : Finite (Module.Free.ChooseBasisIndex A Q) := Module.Finite.finite_basis bQ
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex A P)
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex A Q)
  set ιP := Module.Free.ChooseBasisIndex A P
  set ιQ := Module.Free.ChooseBasisIndex A Q
  -- `A² ≃ A^(ιP ⊕ ιQ) ≃ A^(|ιP| + |ιQ|)`
  let E : (Fin 2 → A) ≃ₗ[A] (Fin (Fintype.card ιP + Fintype.card ιQ) → A) :=
    (splitEquiv he).trans <|
      (LinearEquiv.prodCongr (bP.repr.trans (Finsupp.linearEquivFunOnFinite A A ιP))
        (bQ.repr.trans (Finsupp.linearEquivFunOnFinite A A ιQ))).trans <|
      (LinearEquiv.sumArrowLequivProdArrow ιP ιQ A A).symm.trans <|
        LinearEquiv.funCongrLeft A A
          ((finSumFinEquiv.symm.trans
            (Equiv.sumCongr (Fintype.equivFin ιP) (Fintype.equivFin ιQ)).symm))
  have hcard := eq_of_fin_equiv A E
  -- neither rank is `0`
  have hP : Fintype.card ιP ≠ 0 := by
    intro hc
    have : IsEmpty ιP := Fintype.card_eq_zero_iff.mp hc
    have hsub : ∀ x ∈ P, x = 0 := fun x hx => by
      have := bP.repr.injective (a₁ := ⟨x, hx⟩) (a₂ := 0) (Subsingleton.elim _ _)
      exact congrArg Subtype.val this
    exact h0 (funext fun i => hsub _ (row_mem e i))
  have hQ : Fintype.card ιQ ≠ 0 := by
    intro hc
    have : IsEmpty ιQ := Fintype.card_eq_zero_iff.mp hc
    have hsub : ∀ x ∈ Q, x = 0 := fun x hx => by
      have := bQ.repr.injective (a₁ := ⟨x, hx⟩) (a₂ := 0) (Subsingleton.elim _ _)
      exact congrArg Subtype.val this
    exact h1 (sub_eq_zero.mp (funext fun i => hsub _ (row_mem (1 - e) i))).symm
  exact exists_gen_of_card_eq_one bP (by omega)

/-- **Rank-one factorization**: an idempotent `e ≠ 0, 1` of `M₂(A)` over a semifir is `c pᵀ` with
`p · c = 1`. -/
theorem exists_factor (hfree : ∀ I : Ideal A, I.FG → Module.Free A I) [InvariantBasisNumber A]
    [Nontrivial A] {e : Matrix (Fin 2) (Fin 2) A} (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) : ∃ c p : Fin 2 → A, e = vecMulVec c p ∧ p ⬝ᵥ c = 1 := by
  obtain ⟨p, hp, hgen, htf⟩ := exists_rank_one hfree he h0 h1
  choose c hc using fun i => hgen _ (row_mem e i)
  have he_eq : e = vecMulVec c p := by
    ext i j
    rw [vecMulVec_apply]
    exact congrFun (hc i) j
  refine ⟨c, p, he_eq, ?_⟩
  have hfix := vecMul_self_of_mem he hp
  have hpe : p ᵥ* e = (p ⬝ᵥ c) • p := by
    rw [he_eq]
    ext j
    simp [vecMul, dotProduct, vecMulVec_apply, Fin.sum_univ_two, add_mul, mul_assoc]
  rw [hfix] at hpe
  have : (p ⬝ᵥ c - 1) • p = 0 := by rw [sub_smul, ← hpe, one_smul, sub_self]
  exact sub_eq_zero.mp (htf _ this)

/-- Two complementary rank-one factorizations make `e` a conjugate of `E₁₁`. -/
theorem exists_conj_single_of_factor {e : Matrix (Fin 2) (Fin 2) A} {c p c' p' : Fin 2 → A}
    (he : e = vecMulVec c p) (hpc : p ⬝ᵥ c = 1) (he' : 1 - e = vecMulVec c' p')
    (hpc' : p' ⬝ᵥ c' = 1) :
    ∃ u : (Matrix (Fin 2) (Fin 2) A)ˣ, e = (u : Matrix (Fin 2) (Fin 2) A) * single 0 0 1 * ((u⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) := by
  -- `p · c' = 0` and `p' · c = 0`
  have hrow : ∀ (x y : Fin 2 → A) (z : Fin 2 → A), x ᵥ* vecMulVec y z = (x ⬝ᵥ y) • z := by
    intro x y z
    ext j
    simp [vecMul, dotProduct, vecMulVec_apply, Fin.sum_univ_two, add_mul, mul_assoc]
  have hdot : ∀ (a : A) (z w : Fin 2 → A), (a • z) ⬝ᵥ w = a * (z ⬝ᵥ w) := by
    intro a z w
    simp [dotProduct, Fin.sum_univ_two, mul_add, mul_assoc]
  have hsum : e + (1 - e) = 1 := add_sub_cancel _ _
  have hp0 : p ⬝ᵥ c' = 0 := by
    -- `p (1 − e) = p − (p·c) p = 0`
    have h : p ᵥ* (1 - e) = 0 := by
      rw [vecMul_sub, vecMul_one, he, hrow, hpc, one_smul, sub_self]
    rw [he', hrow] at h
    have := congrArg (fun z => z ⬝ᵥ c') h
    simp only [hdot, hpc', mul_one, zero_dotProduct] at this
    exact this
  have hp0' : p' ⬝ᵥ c = 0 := by
    have h : p' ᵥ* e = 0 := by
      have h2 : p' ᵥ* (1 - e) = p' := by rw [he', hrow, hpc', one_smul]
      rw [vecMul_sub, vecMul_one] at h2
      have := congrArg (fun z => p' - z) h2
      simpa using this
    rw [he, hrow] at h
    have := congrArg (fun z => z ⬝ᵥ c) h
    simp only [hdot, hpc, mul_one, zero_dotProduct] at this
    exact this
  let V : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j => ![c i, c' i] j
  let U : Matrix (Fin 2) (Fin 2) A := Matrix.of ![p, p']
  have hVU : V * U = 1 := by
    calc V * U = vecMulVec c p + vecMulVec c' p' := by
          ext i j
          simp [V, U, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
      _ = 1 := by rw [← he, ← he', hsum]
  have hUV : U * V = 1 := by
    have key : ∀ i j, (U * V) i j = (![p, p'] i) ⬝ᵥ (![c, c'] j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ext i j
    rw [key]
    fin_cases i <;> fin_cases j <;> simp [hpc, hpc', hp0, hp0']
  refine ⟨⟨V, U, hVU, hUV⟩, ?_⟩
  change e = V * single 0 0 1 * U
  rw [he]
  ext i j
  simp [V, U, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, Matrix.single_apply]

/-- A conjugate of an idempotent is idempotent. -/
theorem isIdempotentElem_conj {S : Type*} [Ring S] (u : Sˣ) {e : S} (he : IsIdempotentElem e) :
    IsIdempotentElem ((u : S) * e * ((u⁻¹ : Sˣ) : S)) := by
  change _ * _ = _
  calc (u : S) * e * ↑u⁻¹ * (↑u * e * ↑u⁻¹) = ↑u * (e * (↑u⁻¹ * ↑u) * e) * ↑u⁻¹ := by
        simp only [mul_assoc]
    _ = ↑u * e * ↑u⁻¹ := by rw [Units.inv_mul, mul_one, he.eq, mul_assoc]

/-- **Idempotents of `M₂(A)`** over a semifir: `0`, `1`, and the conjugates of `E₁₁`. -/
theorem isIdempotentElem_iff (hfree : ∀ I : Ideal A, I.FG → Module.Free A I)
    [InvariantBasisNumber A] [Nontrivial A] (e : Matrix (Fin 2) (Fin 2) A) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 ∨
      ∃ u : (Matrix (Fin 2) (Fin 2) A)ˣ, e = (u : Matrix (Fin 2) (Fin 2) A) * single 0 0 1 * ((u⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) := by
  constructor
  · intro he
    by_cases h0 : e = 0
    · exact Or.inl h0
    by_cases h1 : e = 1
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr ?_)
    obtain ⟨c, p, hcp, hpc⟩ := exists_factor hfree he h0 h1
    obtain ⟨c', p', hcp', hpc'⟩ := exists_factor hfree he.one_sub
      (fun h => h1 (sub_eq_zero.mp h).symm) (fun h => h0 (by simpa using h))
    exact exists_conj_single_of_factor hcp hpc hcp' hpc'
  · rintro (rfl | rfl | ⟨u, rfl⟩)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact isIdempotentElem_conj u (by
        change single 0 0 1 * single 0 0 1 = (single 0 0 1 : Matrix (Fin 2) (Fin 2) A)
        rw [single_mul_single_same, mul_one])

/-- The product identity behind the conjugating unit of two idempotents. -/
theorem conj_mul_eq {S : Type*} [Ring S] {E e₀ : S} (hE : IsIdempotentElem E)
    (he₀ : IsIdempotentElem e₀) :
    (E * e₀ + (1 - E) * (1 - e₀)) * (e₀ * E + (1 - e₀) * (1 - E)) =
      1 - (E * (1 - e₀) * E + (1 - E) * e₀ * (1 - E)) := by
  have he₀' : ∀ x, e₀ * (e₀ * x) = e₀ * x := fun x => by rw [← mul_assoc, he₀.eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hE.eq, he₀.eq,
    he₀']
  abel

/-- **Idempotents congruent modulo a square-zero kernel are conjugate**: if `g E = g e₀` and products
of two elements of `ker g` vanish, then `E = u e₀ u⁻¹` with `u = E e₀ + (1 − E)(1 − e₀)`. -/
theorem exists_conj_of_sqZero {S S' : Type*} [Ring S] [Ring S'] (g : S →+* S')
    (hsq : ∀ x y, g x = 0 → g y = 0 → x * y = 0) {E e₀ : S} (hE : IsIdempotentElem E)
    (he₀ : IsIdempotentElem e₀) (hg : g E = g e₀) :
    ∃ u : Sˣ, E = (u : S) * e₀ * ((u⁻¹ : Sˣ) : S) := by
  have hf : IsIdempotentElem (g e₀) := he₀.map g
  have hf0 : g e₀ * (1 - g e₀) = 0 := by rw [mul_sub, mul_one, hf.eq, sub_self]
  have hf1 : (1 - g e₀) * g e₀ = 0 := by rw [sub_mul, one_mul, hf.eq, sub_self]
  have hk1 : g (E * (1 - e₀) * E + (1 - E) * e₀ * (1 - E)) = 0 := by
    simp only [map_add, map_mul, map_sub, map_one, hg, hf0, hf1, zero_mul, add_zero]
  have hk2 : g (e₀ * (1 - E) * e₀ + (1 - e₀) * E * (1 - e₀)) = 0 := by
    simp only [map_add, map_mul, map_sub, map_one, hg, hf0, hf1, zero_mul, add_zero]
  set z := E * (1 - e₀) * E + (1 - E) * e₀ * (1 - E)
  set z' := e₀ * (1 - E) * e₀ + (1 - e₀) * E * (1 - e₀)
  set u := E * e₀ + (1 - E) * (1 - e₀)
  set w := e₀ * E + (1 - e₀) * (1 - E)
  have huw : u * w = 1 - z := conj_mul_eq hE he₀
  have hwu : w * u = 1 - z' := conj_mul_eq he₀ hE
  have hzz : z * z = 0 := hsq z z hk1 hk1
  have hzz' : z' * z' = 0 := hsq z' z' hk2 hk2
  have hr : u * (w * (1 + z)) = 1 := by
    rw [← mul_assoc, huw, sub_mul, one_mul, mul_add, mul_one, hzz]; abel
  have hl : (1 + z') * w * u = 1 := by
    rw [mul_assoc, hwu, add_mul, one_mul, mul_sub, mul_one, hzz']; abel
  have hlr : (1 + z') * w = w * (1 + z) := by
    calc (1 + z') * w = (1 + z') * w * (u * (w * (1 + z))) := by rw [hr, mul_one]
      _ = ((1 + z') * w * u) * (w * (1 + z)) := by simp only [mul_assoc]
      _ = w * (1 + z) := by rw [hl, one_mul]
  let uu : Sˣ := ⟨u, w * (1 + z), hr, by rw [← hlr]; exact hl⟩
  refine ⟨uu, ?_⟩
  have hcomm : u * e₀ = E * u := by
    simp only [u, add_mul, mul_add, mul_assoc, he₀.eq, hE.eq, sub_mul, mul_sub, one_mul, mul_one]
    rw [← mul_assoc E E, hE.eq]
    abel
  change E = u * e₀ * (w * (1 + z))
  rw [hcomm, mul_assoc, hr, mul_one]

end R_197

end DartLean
