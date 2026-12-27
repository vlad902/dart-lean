module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.SimpleLeftSocle
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace DartLean

/-! # A simple right socle in a left hereditary ring

Projectivity supplies a free coordinate whose value acts nontrivially on the right socle.
Left multipliers on the right socle are either zero or bijective. Applying the free coordinate
to a preimage shows that every nonzero multiplier has an inverse acting on the socle.
Consequently every nonzero element of the right socle generates a minimal left ideal.

No published source for this implication is known.
-/

open MulOpposite

variable {R : Type*} [Ring R]

/-- A left hereditary ring with simple right socle has nonzero left socle. -/
@[dart_ring_theorem]
theorem T_101716 : P_70.left R ∧ P_98.right R → P_100.left R := by
  classical
  rintro ⟨hHereditary, hSocle⟩
  let T : Ideal Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ
  let S : Ideal R := (Ideal.toTwoSided T).unop.asIdeal
  have hT : IsAtom T := isSimpleModule_iff_isAtom.mp hSocle
  have hmem {z : R} : z ∈ S ↔ op z ∈ T := by simp [S]
  have hzero {b z : R} (hz : z ∈ S) (hz0 : z ≠ 0) (hb : b * z = 0)
      {w : R} (hw : w ∈ S) : b * w = 0 := by
    exact op_injective (SimpleSocle.mul_eq_zero_of_mem hT (hmem.mp hz)
      (fun h => hz0 (op_injective h)) (congrArg op hb) (hmem.mp hw))
  have honto {b z : R} (hz : z ∈ S) (hb : b * z ≠ 0) (w : S) :
      ∃ v : S, b • v = w := by
    obtain ⟨v, hv, heq⟩ := SimpleSocle.exists_mul_eq hT (hmem.mp hz)
      (fun h => hb (op_injective h)) (hmem.mp w.property)
    exact ⟨⟨v.unop, hmem.mpr (by simpa using hv)⟩, Subtype.ext (congrArg unop heq)⟩
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff T).mp hT.1
  let x : S := ⟨z.unop, hmem.mpr (by simpa using hz)⟩
  have hx : (x : R) ≠ 0 := fun h => hz0 (unop_injective h)
  obtain ⟨lift, hlift⟩ := Module.projective_def.mp (hHereditary S)
  have hsum : (∑ j ∈ (lift x).support, lift x j • j) = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, id_eq] using hlift x
  obtain ⟨i, hi⟩ : ∃ i : S, lift x i * (i : R) ≠ 0 := by
    by_contra! h
    have hz : (∑ j ∈ (lift x).support, lift x j • j) = (0 : S) := by
      exact Finset.sum_eq_zero fun j _ => Subtype.ext (h j)
    exact hx (congrArg Subtype.val (hsum.symm.trans hz))
  let f : S →ₗ[R] R := (FunLike.evalLinearMap R (S →₀ R) i).comp lift
  have hpre (b : R) (hb : b * (x : R) ≠ 0) : ∃ a : R, a * (b * (x : R)) = x := by
    have hcb : (f x * b) * (x : R) ≠ 0 := by
      rw [mul_assoc]
      exact fun h => hi (hzero (S.mul_mem_left b x.property) hb h i.property)
    obtain ⟨t, ht⟩ := honto x.property hcb x
    have hft : f x = f x * (b * f t) := by
      rw [← mul_assoc, ← smul_eq_mul, ← map_smul, ht]
    have hba (w : R) (hw : w ∈ S) : (b * f t) * w = w := by
      have hkill : f x * ((b * f t) * w - w) = 0 := by
        rw [mul_sub, ← mul_assoc, ← hft, sub_self]
      have hw' : (b * f t) * w - w ∈ S := S.sub_mem (S.mul_mem_left _ hw) hw
      by_contra hne
      exact hi (hzero hw' (sub_ne_zero.mpr hne) hkill i.property)
    refine ⟨f t, sub_eq_zero.mp ?_⟩
    have hkill : b * (f t * (b * (x : R)) - x) = 0 := by
      rw [mul_sub, sub_eq_zero, ← mul_assoc]
      exact hba _ (S.mul_mem_left _ x.property)
    have hx' : f t * (b * (x : R)) - x ∈ S :=
      S.sub_mem (S.mul_mem_left _ (S.mul_mem_left _ x.property)) x.property
    by_contra hne
    exact hb (hzero hx' hne hkill x.property)
  let I : Ideal R := Ideal.span {(x : R)}
  have hxI : (x : R) ∈ I := Ideal.mem_span_singleton_self _
  have hI : IsAtom I := by
    refine ⟨fun h => hx (by simpa [h] using hxI), fun J hJ => ?_⟩
    by_contra hJ0
    obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hJ.le hyJ)
    obtain ⟨a, ha⟩ := hpre b (hb ▸ hy0)
    have hxJ : (x : R) ∈ J := ha ▸ hb.symm ▸ J.mul_mem_left a hyJ
    exact hJ.ne (le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hxJ))
  intro h
  have hI' : I ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hI)
  exact hx (by simpa [h] using hI' hxI)

/-- The opposite-ring form of the simple socle rule. -/
theorem T_101716_mirror : P_70.right R ∧ P_98.left R → P_100.right R := by
  rintro ⟨h70, h98⟩
  exact T_101716 (R := Rᵐᵒᵖ) ⟨h70, RingProperty.right_op_of_left R h98⟩

end DartLean
