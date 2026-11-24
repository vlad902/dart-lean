module

public import DartLean.Slop.Rings.R_174.Def
public import Mathlib.RingTheory.Algebraic.Integral
public import DartLean.Slop.Matrix.MatrixFinTwo
import DartLean.Slop.RingTheorems.T_94
import DartLean.Slop.RingTheorems.T_104
import DartLean.Slop.RingTheorems.T_122
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.NoncommRing
public import DartLean.RingProperties.P_52.Def
import DartLean.Slop.Rings.R_174.PairedChangeOfBasis
import DartLean.Slop.Rings.R_174.TwoGood

@[expose] public section

/-! # Clean decompositions for algebraic elements and matrices with an identity block -/

namespace DartLean.R_174

/-- The single-generated algebra of an algebraic element is finite and hence Artinian.
Its clean decomposition maps into the ambient ring. -/
theorem clean_of_isAlgebraic {A : Type*} [Ring A] [Algebra ℚ A] {a : A}
    (ha : IsAlgebraic ℚ a) :
    ∃ e u : A, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let _ : Module.Finite ℚ S := Algebra.finite_adjoin_simple_of_isIntegral ha.isIntegral
  let _ : IsArtinianRing S := IsArtinianRing.of_finite ℚ S
  have h : P_52 S := T_122 (T_104 (Or.inl (T_94 (show IsSemiprimaryRing S from inferInstance)).1))
  obtain ⟨e, u, he, hu, hsum⟩ := h (⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩ : S)
  refine ⟨S.val e, S.val u, ?_, hu.map S.val.toRingHom, ?_⟩
  · simpa only [IsIdempotentElem, map_mul] using congrArg S.val he
  · have hh := congrArg S.val hsum
    rw [map_add] at hh
    exact hh

/-- If the sum of the diagonal blocks minus one is a sum of units, an identity lower-left
block gives a clean decomposition. -/
theorem clean_finTwo {A : Type*} [Ring A] (a b d u v : A)
    (hu : IsUnit u) (hv : IsUnit v) (h : a + d - 1 = u + v) :
    ∃ e w : Matrix (Fin 2) (Fin 2) A, IsIdempotentElem e ∧ IsUnit w ∧
      !![a, b; 1, d] = e + w := by
  let p := a - u
  let e : Matrix (Fin 2) (Fin 2) A := !![p, p * (1 - p); 1, 1 - p]
  let w : Matrix (Fin 2) (Fin 2) A := !![u, b - p * (1 - p); 0, v]
  have hd : d = (1 - p) + v := calc
    d = (1 - p) + (a + d - 1 - u) := by dsimp [p]; abel
    _ = (1 - p) + v := by rw [h, add_comm u v, add_sub_cancel_right]
  refine ⟨e, w, ?_, isUnit_of_upper_triangular w rfl hu hv, ?_⟩
  · change e * e = e
    dsimp only [e]
    rw [Matrix.mul_fin_two]
    congr 1
    noncomm_ring
  · ext i j
    fin_cases i <;> fin_cases j
    · change a = p + u
      dsimp [p]
      abel
    · change b = p * (1 - p) + (b - p * (1 - p))
      abel
    · exact (add_zero (1 : A)).symm
    · exact hd

end DartLean.R_174

end

public section

/-! # The rational row-and-column-finite matrix ring is clean -/

namespace DartLean
namespace R_174

open EndFinsupp

private def coordinate (b : Fin 2) (i : ℕ) : ℕ :=
  cyclicCoordinate (if b = 0 then Sum.inl i else Sum.inr i)

private theorem coordinate_injective (b : Fin 2) : Function.Injective (coordinate b) := by
  intro i j h
  have h' := cyclicCoordinate.injective h
  by_cases hb : b = 0 <;> simpa [hb] using h'

private noncomputable def insertEnd (b : Fin 2) : Module.End ℚ VV :=
  Finsupp.linearCombination ℚ fun i => Finsupp.single (coordinate b i) 1

private theorem insertEnd_single (b : Fin 2) (i : ℕ) :
    insertEnd b (Finsupp.single i 1) = Finsupp.single (coordinate b i) 1 := by
  rw [insertEnd, Finsupp.linearCombination_single, one_smul]

private theorem insertEnd_mem (b : Fin 2) : insertEnd b ∈ R_174Sub := by
  intro i
  by_cases hi : i ∈ Set.range (coordinate b)
  · obtain ⟨k, rfl⟩ := hi
    refine (Set.finite_singleton k).subset fun j hj => ?_
    change entry (insertEnd b) (coordinate b k) j ≠ 0 at hj
    rw [entry_def, insertEnd_single, Finsupp.single_apply] at hj
    by_contra h
    exact hj (ite_eq_right (fun he => h ((coordinate_injective b) he)))
  · refine Set.finite_empty.subset fun j hj => ?_
    change entry (insertEnd b) i j ≠ 0 at hj
    rw [entry_def, insertEnd_single, Finsupp.single_apply] at hj
    exact False.elim (hj (ite_eq_right (fun he => hi ⟨j, he⟩)))

private noncomputable def insertCoord (b : Fin 2) : R_174 :=
  ⟨insertEnd b, insertEnd_mem b⟩

private noncomputable def projectCoord (b : Fin 2) : R_174 :=
  ⟨EndFinsupp.transpose (insertEnd b) (insertEnd_mem b),
    rowFinite_transpose (insertEnd b) (insertEnd_mem b)⟩

private theorem projectCoord_apply (b : Fin 2) (v : VV) (i : ℕ) :
    (projectCoord b).toEnd v i = v (coordinate b i) := by
  change EndFinsupp.transpose (insertEnd b) (insertEnd_mem b) v i = _
  rw [← pair_single_left, ← pair_transpose (insertEnd b) (insertEnd_mem b),
    insertEnd_single, pair_single_left]

private theorem projectCoord_single (b c : Fin 2) (i : ℕ) :
    (projectCoord b).toEnd (Finsupp.single (coordinate c i) 1) =
      if b = c then Finsupp.single i 1 else 0 := by
  apply Finsupp.ext
  intro j
  rw [projectCoord_apply]
  by_cases hbc : b = c
  · subst c
    simp [Finsupp.single_apply, (coordinate_injective b).eq_iff]
  · have hn : coordinate c i ≠ coordinate b j := by
      intro he
      have he' := cyclicCoordinate.injective he
      fin_cases b <;> fin_cases c <;> simp at he' hbc
    simp [hbc, hn]

private theorem project_insert (b c : Fin 2) :
    projectCoord b * insertCoord c = if b = c then 1 else 0 := by
  apply R_174.toEnd_injective
  rw [map_mul]
  apply ext_of_single
  intro i
  change (projectCoord b).toEnd (insertEnd c (Finsupp.single i 1)) = _
  rw [insertEnd_single, projectCoord_single]
  split <;> rfl

private theorem insert_project_sum : insertCoord 0 * projectCoord 0 +
    insertCoord 1 * projectCoord 1 = 1 := by
  apply R_174.toEnd_injective
  rw [map_add, map_mul, map_mul, map_one]
  apply ext_of_single
  intro j
  obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
  rcases j with i | i
  · change insertEnd 0 ((projectCoord 0).toEnd (Finsupp.single (coordinate 0 i) 1)) +
      insertEnd 1 ((projectCoord 1).toEnd (Finsupp.single (coordinate 0 i) 1)) =
      Finsupp.single (coordinate 0 i) 1
    rw [projectCoord_single, projectCoord_single]
    simp [insertEnd_single]
  · change insertEnd 0 ((projectCoord 0).toEnd (Finsupp.single (coordinate 1 i) 1)) +
      insertEnd 1 ((projectCoord 1).toEnd (Finsupp.single (coordinate 1 i) 1)) =
      Finsupp.single (coordinate 1 i) 1
    rw [projectCoord_single, projectCoord_single]
    simp [insertEnd_single]

private noncomputable def blockTerm (i j : Fin 2) (a : R_174) : R_174 :=
  insertCoord i * a * projectCoord j

private theorem blockTerm_mul (i j k l : Fin 2) (a b : R_174) :
    blockTerm i j a * blockTerm k l b = if j = k then blockTerm i l (a * b) else 0 := by
  unfold blockTerm
  calc
    _ = insertCoord i * a * (projectCoord j * insertCoord k) * b * projectCoord l := by
      simp only [mul_assoc]
    _ = _ := by rw [project_insert]; split <;> simp [mul_assoc]

private theorem blockTerm_add (i j : Fin 2) (a b : R_174) :
    blockTerm i j (a + b) = blockTerm i j a + blockTerm i j b := by
  simp only [blockTerm, mul_add, add_mul]

private noncomputable def blockHom : Matrix (Fin 2) (Fin 2) R_174 →+* R_174 where
  toFun M := blockTerm 0 0 (M 0 0) + blockTerm 0 1 (M 0 1) +
    blockTerm 1 0 (M 1 0) + blockTerm 1 1 (M 1 1)
  map_zero' := by simp [blockTerm]
  map_one' := by simpa [blockTerm, Matrix.one_fin_two] using insert_project_sum
  map_add' M N := by
    simp only [Matrix.add_apply, blockTerm_add]
    abel
  map_mul' M N := by
    simp only [mul_apply_fin_two, blockTerm_add, add_mul, mul_add, blockTerm_mul,
      Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_true, ite_false, zero_add, add_zero]
    abel

private noncomputable def blocksOf (a : R_174) : Matrix (Fin 2) (Fin 2) R_174 :=
  fun i j => projectCoord i * a * insertCoord j

private theorem blockHom_blocksOf (a : R_174) : blockHom (blocksOf a) = a := by
  change blockTerm 0 0 (projectCoord 0 * a * insertCoord 0) +
    blockTerm 0 1 (projectCoord 0 * a * insertCoord 1) +
    blockTerm 1 0 (projectCoord 1 * a * insertCoord 0) +
    blockTerm 1 1 (projectCoord 1 * a * insertCoord 1) = a
  calc
    _ = (insertCoord 0 * projectCoord 0 + insertCoord 1 * projectCoord 1) * a *
        (insertCoord 0 * projectCoord 0 + insertCoord 1 * projectCoord 1) := by
      unfold blockTerm
      noncomm_ring
    _ = a := by simp only [insert_project_sum, one_mul, mul_one]

private theorem lower_block_eq_one (a : R_174)
    (h : ∀ i : ℕ, a.toEnd (Finsupp.single (coordinate 0 i) 1) =
      Finsupp.single (coordinate 1 i) 1) :
    blocksOf a 1 0 = 1 := by
  apply R_174.toEnd_injective
  change (projectCoord 1 * a * insertCoord 0).toEnd = _
  rw [map_mul, map_mul, map_one]
  apply ext_of_single
  intro i
  change (projectCoord 1).toEnd (a.toEnd (insertEnd 0 (Finsupp.single i 1))) = _
  rw [insertEnd_single, h, projectCoord_single, ite_eq_left rfl]
  rfl

private theorem clean_of_shift (a : R_174)
    (h : ∀ i : ℕ, a.toEnd (Finsupp.single (coordinate 0 i) 1) =
      Finsupp.single (coordinate 1 i) 1) :
    ∃ e u : R_174, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  let M := blocksOf a
  obtain ⟨u, v, hu, hv, hsum⟩ := exists_sum_units (M 0 0 + M 1 1 - 1)
  obtain ⟨e, w, he, hw, hew⟩ := clean_finTwo (M 0 0) (M 0 1) (M 1 1) u v hu hv hsum
  have hM : M = !![M 0 0, M 0 1; 1, M 1 1] := by
    have hl : M 1 0 = 1 := lower_block_eq_one a h
    simpa only [hl] using Matrix.eta_fin_two M
  refine ⟨blockHom e, blockHom w, ?_, hw.map blockHom, ?_⟩
  · change blockHom e * blockHom e = blockHom e
    rw [← map_mul, show e * e = e from he]
  · rw [← blockHom_blocksOf a, ← map_add]
    exact congrArg blockHom (hM.trans hew)

private theorem ambient_isAlgebraic_iff (a : R_174) :
    IsAlgebraic ℚ a.toEnd ↔ IsAlgebraic ℚ a := by
  have hmap (p : Polynomial ℚ) :
      Polynomial.aeval a.toEnd p = R_174Sub.val (Polynomial.aeval a p) :=
    Polynomial.aeval_algHom_apply R_174Sub.val a p
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    apply R_174.toEnd_injective
    change R_174Sub.val (Polynomial.aeval a p) = R_174Sub.val 0
    rw [← hmap, he, map_zero]
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, by rw [hmap, he, map_zero]⟩

private theorem clean_of_nonAlgebraic (a : R_174) (h : ¬ IsAlgebraic ℚ a.toEnd) :
    ∃ e u : R_174, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  obtain ⟨S, hS⟩ := exists_cyclic_changeOfBasis a.toEnd a.property h
  let b : R_174 := ↑S⁻¹ * a * ↑S
  have hb (i : ℕ) : b.toEnd (Finsupp.single (coordinate 0 i) 1) =
      Finsupp.single (coordinate 1 i) 1 := by
    dsimp only [b]
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    change (R_174.toEnd (↑S⁻¹ : R_174)) (a.toEnd ((R_174.toEnd (↑S : R_174))
      (Finsupp.single (cyclicCoordinate (Sum.inl i)) 1))) =
      Finsupp.single (cyclicCoordinate (Sum.inr i)) 1
    rw [hS i, ← mul_apply_eq_comp, ← map_mul, S.inv_mul, map_one]
    rfl
  obtain ⟨e, u, he, hu, hsum⟩ := clean_of_shift b hb
  let s : R_174 := S
  let t : R_174 := ↑S⁻¹
  have hst : s * t = 1 := S.val_inv
  have hts : t * s = 1 := S.inv_val
  refine ⟨s * e * t, s * u * t, ?_, ((S.isUnit).mul hu).mul S⁻¹.isUnit, ?_⟩
  · change (s * e * t) * (s * e * t) = s * e * t
    calc
      _ = s * e * (t * s) * e * t := by simp only [mul_assoc]
      _ = _ := by rw [hts, mul_one, mul_assoc s e e, show e * e = e from he]
  · calc
      a = s * b * t := by
        change a = s * (t * a * s) * t
        calc
          _ = (s * t) * a * (s * t) := by rw [hst, one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      _ = s * e * t + s * u * t := by rw [hsum, mul_add, add_mul]

end R_174

/-- DART's rational row-and-column-finite matrix ring satisfies cleanness. -/
@[dart_ring_property]
theorem P_52_R_174 : P_52 R_174 := by
  intro a
  by_cases h : IsAlgebraic ℚ a.toEnd
  · exact R_174.clean_of_isAlgebraic ((R_174.ambient_isAlgebraic_iff a).mp h)
  · exact R_174.clean_of_nonAlgebraic a h

end DartLean

end
