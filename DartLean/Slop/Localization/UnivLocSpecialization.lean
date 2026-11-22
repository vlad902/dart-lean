module

public import DartLean.Slop.FreeField.Cramer

@[expose] public section

/-! # The localization at the matrices inverted by a map to a skew field is local

Let `f : R →+* K` be a ring homomorphism into a division ring and let `Σ_f` be the set of square
matrices over `R` that `f` inverts.  The universal `Σ_f`-inverting ring `R_{Σ_f}`
(`UnivLoc.Loc (SigOf f)`) comes with `λ : R_{Σ_f} → K` (the lift of `f`), and:

* **Cramer's rule** (`exists_eq_dval`): every element of `R_{Σ_f}` is a display value
  `a − x A⁻¹ u` with `A ∈ Σ_f` (Cohn, *FIR* Thm 7.1.2, as in `FreeField/Cramer.lean`);
* **locality** (`isUnit_of_lam_ne_zero`; Cohn's localization at the matrices inverted by a
  homomorphism to a skew field is a local ring): if `λ y ≠ 0` then `y` is a unit — the display
  matrix `[[A, u], [x, a]]` has invertible Schur complement `λ y` over `K`, so it lies in `Σ_f`.
* **specialization** (`lam_eq_zero_of_map_eq_zero`): for any homomorphism `g` from `R_{Σ_f}` to a
  nontrivial ring, `g y = 0` forces `λ y = 0`.  This is what makes Cohn's specializations work:
  `R_{Σ_f} → U` (`U` the universal field of fractions) has kernel inside `ker λ`.
-/

namespace DartLean.FreeField

open Matrix

universe u v

section Generic

variable {S : Type*} [Ring S] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- Converse Schur complement: if `A` and `D − C A⁻¹ B` are invertible, so is the block matrix. -/
theorem isUnit_fromBlocks_of_schur {A : Matrix ι ι S} {B : Matrix ι κ S} {C : Matrix κ ι S}
    {D : Matrix κ κ S} (hA : IsUnit A) (hs : IsUnit (D - C * Ring.inverse A * B)) :
    IsUnit (fromBlocks A B C D) := by
  set s := D - C * Ring.inverse A * B
  have hL := isUnit_fromBlocks_one_zero_one (ι := ι) (κ := κ) (C * Ring.inverse A)
  have hU := isUnit_fromBlocks_upper (isUnit_one (M := Matrix ι ι S))
    (isUnit_one (M := Matrix κ κ S)) (Ring.inverse A * B)
  have hD : IsUnit (fromBlocks A 0 0 s) := by
    simpa using isUnit_fromBlocks_upper hA hs 0
  have hfac : fromBlocks A B C D =
      fromBlocks 1 0 (C * Ring.inverse A) 1 * fromBlocks A 0 0 s *
        fromBlocks 1 (Ring.inverse A * B) 0 1 := by
    simp only [fromBlocks_multiply, s]
    congr 1
    · simp
    · simp [← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hA]
    · simp [Matrix.mul_assoc, Ring.inverse_mul_cancel _ hA]
    · simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
      rw [Matrix.mul_assoc C (Ring.inverse A) A, Ring.inverse_mul_cancel _ hA, Matrix.mul_one,
        ← Matrix.mul_assoc]
      abel
  rw [hfac]
  exact (hL.mul hD).mul hU

/-- A `Unit × Unit` matrix with a unit entry is a unit. -/
theorem isUnit_of_fun_unit {s : S} (hs : IsUnit s) : IsUnit (of fun (_ _ : Unit) => s) := by
  obtain ⟨w, rfl⟩ := hs
  refine ⟨⟨of fun _ _ => (w : S), of fun _ _ => ((w⁻¹ : Sˣ) : S), ?_, ?_⟩, rfl⟩ <;>
    ext <;> simp [Matrix.mul_apply]

end Generic

namespace Spec

variable {R : Type u} [Ring R] {K : Type v} [Ring K] (f : R →+* K)

/-- `Σ_f`: the square matrices over `R` inverted by `f`. -/
def SigOf : ∀ n : ℕ, Matrix (Fin n) (Fin n) R → Prop := fun _ A => IsUnit (A.map f)

/-- `R_{Σ_f}`. -/
abbrev Loc := UnivLoc.Loc (SigOf f)

/-- `R → R_{Σ_f}`. -/
noncomputable abbrev toLoc : R →+* Loc f := UnivLoc.toLoc (SigOf f)

/-- `λ : R_{Σ_f} → K`, the lift of `f`. -/
noncomputable def lam : Loc f →+* K := UnivLoc.lift f fun _ _ hA => hA

theorem lam_toLoc (r : R) : lam f (toLoc f r) = f r := UnivLoc.lift_toLoc _ _ r

theorem lam_comp_toLoc : (lam f).comp (toLoc f) = f := UnivLoc.lift_comp_toLoc _ _

variable {f}

/-- `toLoc` inverts every matrix (over any finite index type) that `f` inverts. -/
theorem isUnit_map_toLoc {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R}
    (hA : IsUnit (A.map f)) : IsUnit (A.map (toLoc f)) := by
  let e := Fintype.equivFin ι
  have hA' : SigOf f _ (reindex e e A) := by
    have := hA.map (reindexRingEquiv K e)
    simpa [SigOf, reindexRingEquiv, reindex_apply, Matrix.submatrix_map] using this
  have h := (UnivLoc.isUnit_map_toLoc hA').map (reindexRingEquiv (Loc f) e.symm)
  convert h using 1
  ext i j
  simp [reindexRingEquiv, reindex_apply]

/-- The display value `a − x A⁻¹ u` in `R_{Σ_f}`. -/
noncomputable def dv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (u x : ι → R)
    (a : R) : Loc f :=
  dval (A.map (toLoc f)) (toLoc f ∘ u) (toLoc f ∘ x) (toLoc f a)

/-- **Cramer's rule** in `R_{Σ_f}`. -/
theorem exists_eq_dv (p : Loc f) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι R) (u x : ι → R) (a : R),
      IsUnit (A.map f) ∧ p = dv A u x a := by
  induction p using UnivLoc.induction with
  | h_of r =>
    refine ⟨Fin 0, inferInstance, inferInstance, 0, 0, 0, r, isUnit_of_subsingleton _, ?_⟩
    simp [dv, dval, dotProduct]
  | h_inv n A hA i j =>
    refine ⟨Fin n, inferInstance, inferInstance, A, -Pi.single j 1, Pi.single i 1, 0, hA, ?_⟩
    have h₁ : ∀ k : Fin n, (toLoc f ∘ Pi.single k (1 : R)) = Pi.single k 1 := by
      intro k; funext l; by_cases h : l = k <;> simp [h]
    have h₂ : (toLoc f ∘ (-Pi.single j (1 : R))) = -Pi.single j 1 := by
      rw [← h₁ j]; funext l; simp
    rw [dv, dval, h₁, h₂, ← UnivLoc.invMat_eq_inverse hA]
    simp [mulVec_neg]
  | h_add p q hp hq =>
    obtain ⟨ι, _, _, A, u, x, a, hA, rfl⟩ := hp
    obtain ⟨κ, _, _, B, v, y, b, hB, rfl⟩ := hq
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, fromBlocks A 0 0 B, Sum.elim u v, Sum.elim x y,
      a + b, ?_, ?_⟩
    · rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
      simpa using isUnit_fromBlocks_upper hA hB 0
    · have h := dval_add (isUnit_map_toLoc hA) (isUnit_map_toLoc hB)
        (toLoc f ∘ u) (toLoc f ∘ x) (toLoc f ∘ v) (toLoc f ∘ y) (toLoc f a) (toLoc f b)
      unfold dv
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
        Sum.comp_elim, Sum.comp_elim, map_add]
      exact h.symm
  | h_mul p q hp hq =>
    obtain ⟨ι, _, _, A, u, x, a, hA, rfl⟩ := hp
    obtain ⟨κ, _, _, B, v, y, b, hB, rfl⟩ := hq
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, fromBlocks A (vecMulVec u y) 0 B,
      Sum.elim (fun i => u i * b) v, Sum.elim x (fun j => a * y j), a * b, ?_, ?_⟩
    · rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      exact isUnit_fromBlocks_upper hA hB _
    · have h := dval_mul (isUnit_map_toLoc hA) (isUnit_map_toLoc hB)
        (toLoc f ∘ u) (toLoc f ∘ x) (toLoc f ∘ v) (toLoc f ∘ y) (toLoc f a) (toLoc f b)
      unfold dv
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Sum.comp_elim, Sum.comp_elim, map_mul]
      symm
      convert h using 3
      · ext i j; simp [vecMulVec_apply]
      · funext i; simp
      · funext i; simp

variable {K : Type v} [DivisionRing K] {f : R →+* K}

/-- **`R_{Σ_f}` is local over `K`**: an element with nonzero image in `K` is a unit. -/
theorem isUnit_of_lam_ne_zero {y : Loc f} (hy : lam f y ≠ 0) : IsUnit y := by
  obtain ⟨ι, _, _, A, u, x, a, hA, rfl⟩ := exists_eq_dv y
  have hAL := isUnit_map_toLoc hA
  set B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
    fromBlocks A (replicateCol Unit u) (replicateRow Unit x) (of fun _ _ => a)
  have hval : lam f (dv A u x a) = dval (A.map f) (f ∘ u) (f ∘ x) (f a) := by
    rw [dv, map_dval _ hAL, Matrix.map_map, ← Function.comp_assoc, ← Function.comp_assoc]
    simp only [← RingHom.coe_comp, lam_comp_toLoc]
    rw [← RingHom.comp_apply, lam_comp_toLoc]
  have hB : IsUnit (B.map f) := by
    rw [fromBlocks_map]
    refine isUnit_fromBlocks_of_schur hA ?_
    have hs : IsUnit (dval (A.map f) (f ∘ u) (f ∘ x) (f a)) := (hval ▸ hy).isUnit
    convert isUnit_of_fun_unit hs using 1
    ext i j
    simp only [dval, Matrix.sub_apply, of_apply]
    rw [← replicateRow_mul_mul_replicateCol_apply]
    congr 2
  have hBL := isUnit_map_toLoc hB
  refine isUnit_dval hAL ?_
  convert hBL using 1
  rw [fromBlocks_map]
  congr 1

/-- **Specialization**: a homomorphism `g` from `R_{Σ_f}` to a nontrivial ring kills only elements
of `ker λ`. -/
theorem lam_eq_zero_of_map_eq_zero {T : Type*} [Ring T] [Nontrivial T] (g : Loc f →+* T)
    {y : Loc f} (hy : g y = 0) : lam f y = 0 := by
  by_contra h
  exact not_isUnit_zero (hy ▸ (isUnit_of_lam_ne_zero h).map g)

end Spec

end DartLean.FreeField
