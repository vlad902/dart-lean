module

public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.FPF.FPFSimpleTop
public import DartLean.Slop.RingProperties.P_72.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

namespace DartLean

/-! # Left Rickart and right coherent rings are right Rickart

The annihilator of a finite set on the left has an idempotent generator. Its complementary
idempotent generates the right annihilator of an element when the finite set generates that
right annihilator. Right coherence supplies such a finite set.

This implication follows from Dauns and Fuchs, *Torsion-freeness for rings with zero-divisors*,
Lemma 4.2 and Theorem 4.5.
-/

open MulOpposite

variable {R : Type*} [Ring R]

private theorem finite_left_annihilator (h : P_72.left R) (F : Finset R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ y : R, (∀ a ∈ F, y * a = 0) ↔ y * e = y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, IsIdempotentElem.one, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨e, he, hfix⟩ := ih
    obtain ⟨K, hK⟩ := h (e * a)
    obtain ⟨g, hgIdem, hg⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hK
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply] at hg
    have hge : g * e * a = 0 := by
      rw [mul_assoc, (hg g).mpr hgIdem.eq]
    have hefix : g * e * e = g * e := by rw [mul_assoc, he.eq]
    have hgg : g * e * g = g * e := (hg _).mp (by rwa [← mul_assoc, hefix])
    refine ⟨g * e, by rw [IsIdempotentElem, ← mul_assoc, hgg, hefix], fun y => ?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨hya, hyF⟩
      have hyfix := (hfix y).mp hyF
      have hyg := (hg y).mp (by rwa [← mul_assoc, hyfix])
      rwa [← mul_assoc, hyg]
    · intro hy
      refine ⟨?_, (hfix y).mpr ?_⟩
      · rw [← hy, mul_assoc, hge, mul_zero]
      · calc
          y * e = (y * (g * e)) * e := congrArg (· * e) hy.symm
          _ = y * (g * e) := by rw [mul_assoc, hefix]
          _ = y := hy

/-- Left Rickart and right coherent rings are right Rickart. -/
@[dart_ring_theorem]
theorem T_101773 : P_72.left R ∧ P_87.right R → P_72.right R := by
  classical
  rintro ⟨hRickart, hCoherent⟩ x
  obtain ⟨F, hF⟩ := DartLean.R_223.P87.fg_ker_mulRight_of_coherent hCoherent x
  let K := LinearMap.ker (LinearMap.mulRight Rᵐᵒᵖ x)
  change Submodule.span _ (F : Set Rᵐᵒᵖ) = K at hF
  change ∃ p, IsCompl K p
  obtain ⟨e, he, hfix⟩ := finite_left_annihilator hRickart (F.image unop)
  have hxe : x.unop * e = x.unop := (hfix _).mp (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hbK : b ∈ K := hF ▸ Submodule.subset_span hb
    exact congrArg unop (LinearMap.mem_ker.mp hbK))
  have hg : IsIdempotentElem (1 - op e) := (show IsIdempotentElem (op e) from
    congrArg op he.eq).one_sub
  have hgen : K = Ideal.span {1 - op e} := by
    refine le_antisymm ?_ ?_
    · rw [← hF, Submodule.span_le]
      intro b hb
      have hef : e * b.unop = 0 :=
        (hfix e).mpr he.eq _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      exact Ideal.mem_span_singleton'.mpr ⟨b, by
        apply unop_injective
        change ((b * (1 - op e)).unop) = b.unop
        simp [sub_mul, hef]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply LinearMap.mem_ker.mpr
      apply unop_injective
      change ((1 - op e) * x).unop = (0 : R)
      simp [mul_sub, hxe]
  rw [hgen]
  exact ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hg⟩

/-- Right Rickart and left coherent rings are left Rickart. -/
theorem T_101773_mirror : P_72.right R ∧ P_87.left R → P_72.left R :=
  fun ⟨hRickart, hCoherent⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101773 (R := Rᵐᵒᵖ) ⟨hRickart, RingProperty.right_op_of_left R hCoherent⟩)

end DartLean
