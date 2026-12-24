module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

/-! # Left FI-injective NI rings are left McCoy

For disjoint isomorphic cyclic left ideals, project onto the second ideal along a
maximal complement containing the first. The projected generator acts by an element
whose principal left ideal misses that complement. A second projection then gives an
exact square-zero multiplier carrying the first generator to the second. If all
square-zero elements lie in the Jacobson radical, principal injectivity forces both
generators to vanish. The square-free criterion then gives the McCoy property.

The proof is this project's own. No published source is known for the full FI-injective NI
implication.
-/

namespace DartLean

namespace FIInjectiveSquareFree

open QCTypes

variable {R : Type*} [Ring R]

/-- Disjoint cyclic left ideals with matched generators in a left FI-injective ring
admit a square-zero right multiplier carrying the first generator to the second. -/
theorem exists_square_zero_mul_eq_of_disjoint_span_of_P_108_left (hfi : P_108.left R)
    {u v d : R} (hdisj : Disjoint (Ideal.span {u}) (Ideal.span {v})) (hd : u * d = v) :
    ∃ p : R, p * p = 0 ∧ u * p = v := by
  let U : Ideal R := Ideal.span {u}
  let V : Ideal R := Ideal.span {v}
  obtain ⟨K, hUK, hK⟩ := exists_maximal_disjoint_of_le (a := U) (b := V) hdisj.symm
  obtain ⟨e, heK, heV⟩ := FIInjective.exists_mul_of_disjoint hfi hK.1.symm
    (Submodule.fg_span_singleton v)
  have he2 : leftAnnihilator {e * e} ≤ K := by
    refine hK.2 ?_ ?_
    · change Disjoint V (leftAnnihilator {e * e})
      rw [Submodule.disjoint_def]
      intro x hx hz
      have hh := mem_leftAnnihilator_singleton.mp hz
      rwa [← mul_assoc, heV x hx, heV x hx] at hh
    · intro x hx
      exact mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, heK x hx, zero_mul])
  have he_disjoint : Disjoint (Ideal.span {e}) K := by
    rw [Submodule.disjoint_def]
    intro x hxe hxK
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxe
    have hr : r ∈ K := he2 (mem_leftAnnihilator_singleton.mpr
      (by rw [← mul_assoc, heK _ hxK]))
    exact heK r hr
  obtain ⟨a, haE, haU⟩ := FIInjective.exists_mul_of_disjoint hfi
    (he_disjoint.mono_right hUK) (Submodule.fg_span_singleton u)
  have hea : e * a = 0 := haE e (Ideal.mem_span_singleton_self e)
  refine ⟨a * d * e, ?_, ?_⟩
  · calc (a * d * e) * (a * d * e) = a * d * (e * a) * d * e := by noncomm_ring
      _ = 0 := by rw [hea]; simp
  · calc u * (a * d * e) = u * a * d * e := by simp only [mul_assoc]
      _ = v := by rw [haU u (Ideal.mem_span_singleton_self u), hd,
        heV v (Ideal.mem_span_singleton_self v)]

/-- Left FI-injectivity and containment of square-zero elements in the radical
force the left regular module to be square free. -/
theorem sqFree_top_of_P_108_left_of_square_zero_mem_jacobson (hfi : P_108.left R)
    (hJ : ∀ p : R, p * p = 0 → p ∈ Ring.jacobson R) : SqFree (⊤ : Submodule R R) := by
  have hpi : P_95.left R := T_160 hfi
  rintro U V - - hUV ⟨θ⟩
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  let v : R := θ ⟨u, hu⟩
  have hvV : v ∈ V := (θ ⟨u, hu⟩).property
  have huv : ∀ x : R, x * u = 0 → x * v = 0 := by
    intro x hx
    have h0 : (x • ⟨u, hu⟩ : U) = 0 := Subtype.ext (by simpa using hx)
    have h := congrArg Subtype.val (map_smul θ x ⟨u, hu⟩)
    rw [h0, map_zero] at h
    simpa [v] using h.symm
  have hvu : ∀ x : R, x * v = 0 → x * u = 0 := by
    intro x hx
    have h0 : (x • θ ⟨u, hu⟩ : V) = 0 := Subtype.ext (by simpa [v] using hx)
    have h := congrArg Subtype.val (map_smul θ.symm x (θ ⟨u, hu⟩))
    rw [h0, map_zero, LinearEquiv.symm_apply_apply] at h
    simpa using h.symm
  obtain ⟨d, hd⟩ := (P_95_iff R).mp hpi u v huv
  obtain ⟨b, hb⟩ := (P_95_iff R).mp hpi v u hvu
  have hs : Disjoint (Ideal.span {u}) (Ideal.span {v}) :=
    hUV.mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
  obtain ⟨p, hp, hup⟩ := exists_square_zero_mul_eq_of_disjoint_span_of_P_108_left hfi hs hd.symm
  have hu0 : u * (1 - p * b) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hup, ← hb, sub_self]
  have hunit := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_right b _ (hJ p hp))
  exact hunit.mul_left_eq_zero.mp hu0

end FIInjectiveSquareFree

variable {R : Type*} [Ring R]

/-- Left FI-injective NI rings are left McCoy. -/
@[dart_ring_theorem]
theorem T_102304 : P_108.left R ∧ P_33 R → P_156.left R := by
  rintro ⟨hfi, hNI⟩
  exact SquareFreeMcCoy.P_156_left_of_sqFree
    (FIInjectiveSquareFree.sqFree_top_of_P_108_left_of_square_zero_mem_jacobson hfi
      (SquareFreeMcCoy.mem_jacobson_of_P_33 hNI))

/-- Right FI-injective NI rings are right McCoy. -/
theorem T_102304_right : P_108.right R ∧ P_33 R → P_156.right R := by
  rintro ⟨hfi, hNI⟩
  exact T_102304 (R := Rᵐᵒᵖ) ⟨hfi, P_33.symmetric hNI⟩

end DartLean
