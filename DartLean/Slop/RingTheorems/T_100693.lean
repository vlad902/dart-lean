module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100693` — uniform (left) ∧ ACC annihilator (left) ⟹ 2-primal

**Proof.**  `P_105.left`: every nonzero left ideal is essential; `P_89.left`: ACC on left
annihilators.  Let `Z = Z(_R R)` be the left singular ideal.
1. *Every nilpotent lies in `Z`*: if `xᵐ = 0` with `m` minimal, then `0 ≠ x^(m-1) ∈ l(x)`, so `l(x)`
   is a nonzero, hence essential, left ideal.
2. *`Z` is nilpotent* (Mewborn–Winton, `isNilpotent_of_wellFoundedGT_leftAnnihilator`; Chatters–
   Hajarnavis, *Rings with Chain Conditions*, Thm 1.6, mirrored), so every element of `Z` is
   nilpotent.
3. Hence the nilpotent elements are exactly the nilpotent ideal `Z`: the ring is NI with a
   nilpotent ideal of nilpotents, and `NITwoPrimal.P_34_of_isNilpotent_nilIdeal` finishes.

The proof shows more: `Z(_R R) = N(R) = P(R)`.  Own proof from the cited Mewborn–Winton lemma
(compare G. Marks, R. Mazurek, *Annelidan rings*, Forum Math. (published online 2015), Remark 3.6).
-/

namespace UniformTwoPrimal

variable {R : Type u} [Ring R]

/-- In a left uniform ring every nilpotent element has essential left annihilator. -/
theorem isEssential_leftAnnihilator_of_isNilpotent (hU : P_105.left R) {x : R}
    (hx : IsNilpotent x) : IsEssential (leftAnnihilator ({x} : Set R)) := by
  classical
  obtain ⟨hnt, hU⟩ := hU
  have hex : ∃ n, x ^ n = 0 := hx
  set m := Nat.find hex with hm
  have hxm : x ^ m = 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero] at hxm
    exact one_ne_zero hxm
  have hne : x ^ (m - 1) ≠ 0 := Nat.find_min hex (by omega)
  have hmem : x ^ (m - 1) ∈ leftAnnihilator ({x} : Set R) := by
    rw [mem_leftAnnihilator_singleton, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0),
      hxm]
  have hL : leftAnnihilator ({x} : Set R) ≠ ⊥ := fun h => hne (by
    rw [h] at hmem; simpa using hmem)
  exact fun K hK => hU _ _ hL hK

/-- In a left uniform ring with ACC on left annihilators the nilpotent elements form a nilpotent
ideal (the left singular ideal). -/
theorem isNilpotent_singularSubmodule (h89 : P_89.left R) :
    IsNilpotent (singularSubmodule R R) :=
  isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
    (fun _ ha r => mem_singularSubmodule_self.2
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.1 ha) r))
    (fun _ ha => mem_singularSubmodule_self.1 ha)

theorem isNilpotent_iff_mem (hU : P_105.left R) (h89 : P_89.left R) {x : R} :
    IsNilpotent x ↔ x ∈ singularSubmodule R R := by
  refine ⟨fun hx => mem_singularSubmodule_self.2 (isEssential_leftAnnihilator_of_isNilpotent hU hx),
    fun hx => ?_⟩
  obtain ⟨n, hn⟩ := isNilpotent_singularSubmodule h89
  have := Ideal.pow_mem_pow hx n
  rw [hn] at this
  exact ⟨n, by simpa using this⟩

/-- A left uniform ring with ACC on left annihilators is NI. -/
theorem P_33_of (hU : P_105.left R) (h89 : P_89.left R) : P_33 R := by
  have h := fun x : R => isNilpotent_iff_mem hU h89 (x := x)
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · rw [h] at ha hb ⊢; exact Submodule.add_mem _ ha hb
  · rw [h] at ha ⊢; exact Submodule.smul_mem _ r ha
  · rw [h] at ha ⊢
    exact mem_singularSubmodule_self.2
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.1 ha) r)

end UniformTwoPrimal

/-- **T_100693**: a left uniform ring with ACC on left annihilators is 2-primal. -/
@[dart_ring_theorem]
theorem T_100693 {R : Type u} [Ring R] : P_105.left R ∧ P_89.left R → P_34 R := by
  rintro ⟨hU, h89⟩
  have hNI := UniformTwoPrimal.P_33_of hU h89
  refine NITwoPrimal.P_34_of_isNilpotent_nilIdeal hNI ?_
  have heq : NITwoPrimal.nilIdeal hNI = singularSubmodule R R := by
    ext x
    exact UniformTwoPrimal.isNilpotent_iff_mem hU h89
  rw [heq]
  exact UniformTwoPrimal.isNilpotent_singularSubmodule h89

/-- Mirror of **T_100693**: right uniform ∧ ACC on right annihilators ⟹ 2-primal. -/
theorem T_100693_right {R : Type u} [Ring R] : P_105.right R ∧ P_89.right R → P_34 R :=
  fun h => (SymmetricRingProperty.symmetric_iff R P_34).mpr (T_100693 (R := Rᵐᵒᵖ) h)

end DartLean
