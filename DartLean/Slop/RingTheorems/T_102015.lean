module

public import DartLean.Slop.Distributive.SerialRightACCP
public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers

@[expose] public section

namespace DartLean

/-! # Left ACC on annihilators and right continuity imply left semi-Noetherianity

Utumi, *On continuous rings and self-injective rings* (1965), Lemma 4.1, gives the
essential right annihilators of radical elements. The semiperfectness step uses
Nicholson and Yousif, *Quasi-Frobenius Rings* (2003), Theorem 4.27. Left annihilator
ACC then makes the common right annihilator of the radical essential. If a nonzero left ideal
equals its radical multiple, choose a finite subset that detects its right
annihilator and expand the subset using radical coefficients. One right multiplier
can put all resulting factors into the common right annihilator of the radical
and keep at least one product nonzero. That multiplier kills the detecting subset,
so it also kills the whole ideal, a contradiction. Each nonzero left ideal
therefore has a nonzero semisimple top and thus a maximal
subideal.

No published source is known for the exact implication.
-/

universe u

variable {R : Type u} [Ring R]

open MulOpposite

/-- Annihilating the finitely many right factors of the radical expansions modulo the
right annihilator of the radical suffices to annihilate the original elements. -/
private theorem exists_radical_factors {N : Ideal R} {X : Finset R}
    (hX : ∀ x ∈ X, x ∈ Ring.jacobson R • N) :
    ∃ Y : Finset R, (∀ y ∈ Y, y ∈ N) ∧
      ∀ t : R, (∀ y ∈ Y, ∀ j ∈ Ring.jacobson R, j * (y * t) = 0) →
        ∀ x ∈ X, x * t = 0 := by
  classical
  have oneElement (x : R) (hx : x ∈ Ring.jacobson R • N) :
      ∃ Y : Finset R, (∀ y ∈ Y, y ∈ N) ∧
        ∀ t : R, (∀ y ∈ Y, ∀ j ∈ Ring.jacobson R, j * (y * t) = 0) → x * t = 0 := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro j hj y hy
      exact ⟨{y}, by simpa using hy, fun t ht => by
        simpa only [smul_eq_mul, mul_assoc] using ht y (Finset.mem_singleton_self _) j hj⟩
    · rintro a b ⟨Y, hY, ha⟩ ⟨Z, hZ, hb⟩
      refine ⟨Y ∪ Z, ?_, fun t ht => ?_⟩
      · intro y hy
        exact (Finset.mem_union.mp hy).elim (hY y) (hZ y)
      · rw [add_mul, ha t (fun y hy => ht y (Finset.mem_union_left _ hy)),
          hb t (fun y hy => ht y (Finset.mem_union_right _ hy)), zero_add]
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert x X _ ih =>
    obtain ⟨Y, hY, htY⟩ := oneElement x (hX x (Finset.mem_insert_self _ _))
    obtain ⟨Z, hZ, htZ⟩ := ih (fun y hy => hX y (Finset.mem_insert_of_mem hy))
    refine ⟨Y ∪ Z, ?_, fun t ht z hz => ?_⟩
    · intro y hy
      exact (Finset.mem_union.mp hy).elim (hY y) (hZ y)
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact htY t fun y hy => ht y (Finset.mem_union_left _ hy)
      · exact htZ t (fun y hy => ht y (Finset.mem_union_right _ hy)) z hz

/-- A common right multiplier sends finite coordinates into the right annihilator
of the radical, while keeping at least one coordinate nonzero. -/
private theorem exists_mul_radical_annihilator
    (hacc : P_89.left R)
    (hJZ : ∀ a ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {a}))
    {Y : Finset R} {a : R} (ha : a ≠ 0) :
    ∃ t : R, (∀ y ∈ Y, ∀ j ∈ Ring.jacobson R, j * (y * t) = 0) ∧
      ∃ z : R, (z = a ∨ z ∈ Y) ∧ z * t ≠ 0 := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨1, by simp, a, Or.inl rfl, by simpa using ha⟩
  | insert y Y _ ih =>
    obtain ⟨t, ht, z, hz, hz0⟩ := ih
    by_cases h : ∀ j ∈ Ring.jacobson R, j * (y * t) = 0
    · refine ⟨t, fun u hu => ?_, z, ?_, hz0⟩
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact h
        · exact ht u hu
      · exact hz.imp_right Finset.mem_insert_of_mem
    · have hyt : y * t ≠ 0 := fun hzero => h (by simp [hzero])
      obtain ⟨c, hc, ⟨s, rfl⟩, hs⟩ := ACCAnnKasch.exists_jacobson_mul_eq_zero hacc hJZ hyt
      have hyts : y * (t * s) ≠ 0 := by simpa only [mul_assoc] using hc
      refine ⟨t * s, fun u hu j hj => ?_, y, Or.inr (Finset.mem_insert_self _ _), hyts⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simpa only [mul_assoc] using hs j hj
      · rw [← mul_assoc u t s, ← mul_assoc, ht u hu j hj, zero_mul]

/-- Opposite annihilator DCC excludes any nonzero radical-full left ideal. -/
private theorem not_le_radical_mul (hacc : P_89.left R)
    (hJZ : ∀ a ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {a}))
    {N : Ideal R} (hN : N ≠ ⊥) : ¬ N ≤ Ring.jacobson R • N := by
  classical
  intro hrad
  obtain ⟨X, hX, hdet⟩ := NY422.exists_finset_rightAnn hacc (N : Set R)
  obtain ⟨Y, hY, hkill⟩ := exists_radical_factors (fun x hx => hrad (hX hx))
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hN
  obtain ⟨t, ht, z, hz, hz0⟩ := exists_mul_radical_annihilator hacc hJZ (Y := Y) ha0
  have hzN : z ∈ N := hz.elim (fun h => h.symm ▸ ha) (hY z)
  exact hz0 (hdet t (hkill t ht) z hzN)

/-- Left ACC on annihilators and right continuity imply left semi-Noetherianity. -/
@[dart_ring_theorem]
theorem T_102015 : P_89.left R ∧ P_92.right R → P_176.left R := by
  rintro ⟨hacc, hcont⟩ N hN
  have hfin := OrthogonallyFinite.op (NY422.orthogonallyFinite_of_p89_left hacc)
  obtain ⟨hsp, -, hJZ⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    (isAnnSplitRing_of_p109 (T_138 hcont)) hfin
    (p83_left_of_isC2Ring hcont.2 (T_151 hfin))
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    (IkedaNakayama.isSemiperfectRing_of_op hsp).1
  exact SerialRightACCP.exists_maximal_of_not_le_jacobson_smul N (not_le_radical_mul hacc hJZ hN)

/-- The opposite-ring form of `T_102015`. -/
theorem T_102015_right : P_89.right R ∧ P_92.left R → P_176.right R :=
  fun ⟨hacc, hcont⟩ => T_102015 (R := Rᵐᵒᵖ) ⟨hacc, (RingProperty.left_iff_right_op R).mp hcont⟩

end DartLean
