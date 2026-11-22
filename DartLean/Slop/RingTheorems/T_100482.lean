module

public import DartLean.Slop.RingTheorems.T_100180
public import DartLean.Slop.Duo.YuQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100482` — a PI ring that is quasi-duo on one side is quasi-duo on both sides

**No citation.** The rule is not stated in the literature as far as we know; it is the "PI rings"
case of Lam–Dugas Question 7.7 (T. Y. Lam & A. S. Dugas, *Quasi-duo rings and stable range
descent*, J. Pure Appl. Algebra 195 (2005)). Its key ingredient is Kaplansky's theorem
(a primitive PI ring is simple Artinian), via `T_100015`.

Proof: let `I` be a maximal left ideal and `P = ann_R(R ⧸ I)`, a two-sided ideal inside `I`.
`A = R ⧸ P` is left primitive and PI, so simple Artinian (Kaplansky, `T_100015`). It is also right
quasi-duo, hence a division ring (`T_100013`). An element of `I` acts on the faithful module
`R ⧸ I` by killing its generator, so its image in the division ring `A` is not a unit, hence `0`.
So `I = P` is two-sided. -/

variable {R : Type u} [Ring R]

/-- Core: PI + right quasi-duo ⟹ left quasi-duo. -/
theorem P_96_left_of_P_51_of_P_96_right (h51 : P_51 R) (hr : P_96.right R) : P_96.left R := by
  intro I hI x hx r
  let P := Module.annihilator R (R ⧸ I)
  let A := R ⧸ P
  let _ : Module A (R ⧸ I) := Module.quotientAnnihilator
  have hPI : P ≤ I := fun z hz => by
    have := Module.mem_annihilator.mp hz (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
    exact this
  -- `A` is left primitive and PI, hence simple Artinian.
  have hsR : IsSimpleModule R (R ⧸ I) := (isSimpleModule_iff_isCoatom).mpr hI.out
  have hs : IsSimpleModule A (R ⧸ I) := by
    have : RingHomSurjective (Ideal.Quotient.mk P) := ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator R (R ⧸ I)).semilinearMap Function.bijective_id).mp hsR
  have hfaith : FaithfulSMul A (R ⧸ I) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have := hab m
    change a • m = b • m at this
    rw [sub_smul, this, sub_self]
  have h74 : P_74.left A := ⟨R ⧸ I, inferInstance, inferInstance, hs, hfaith⟩
  have h4 : P_4 A := Kaplansky.P_4_of_P_74_of_P_51 h74
    (P_51_of_surjective _ Ideal.Quotient.mk_surjective h51)
  -- `A` is right quasi-duo, so it is a division ring.
  have hrA : P_96.right A :=
    YuQD.P_96_left_of_surjective (Ideal.Quotient.mk P).op
      (fun a => ⟨MulOpposite.op (Ideal.Quotient.mk_surjective a.unop).choose, by
        simp [(Ideal.Quotient.mk_surjective a.unop).choose_spec]⟩) hr
  have hdiv : IsDivisionRing A := (T_100013 (R := A)).mp ⟨h4.1, Or.inr hrA⟩
  -- The image of `x` in `A` is zero, i.e. `x ∈ P`.
  have hxP : x ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    by_contra hne
    obtain ⟨u, hu⟩ := hdiv.forall_isUnit _ hne
    have h0 : (Ideal.Quotient.mk P x) • (Submodule.Quotient.mk 1 : R ⧸ I) = 0 := by
      change x • (Submodule.Quotient.mk 1 : R ⧸ I) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hx
    have h1 : (Submodule.Quotient.mk 1 : R ⧸ I) = 0 := by
      rw [← hu] at h0
      have := congrArg (fun m => (↑u⁻¹ : A) • m) h0
      simpa [smul_smul] using this
    exact hI.ne_top ((Submodule.Quotient.mk_eq_zero I).mp h1 |>
      fun h => (Ideal.eq_top_iff_one I).mpr h)
  exact hPI (Ideal.mul_mem_right r P hxP)

/-- **T_100482** (DaRT side codes `0, 4 ⟹ 1`): a PI ring that is quasi-duo on the left or on the right
is quasi-duo on both sides. -/
@[dart_ring_theorem]
theorem T_100482 :
    P_51 R ∧ (P_96.left R ∨ P_96.right R) → P_96.left R ∧ P_96.right R :=
  fun ⟨h51, h⟩ => by
  have h51op : P_51 Rᵐᵒᵖ := (P_51.symmetric_iff R).mp h51
  rcases h with hl | hr
  · exact ⟨hl, P_96_left_of_P_51_of_P_96_right (R := Rᵐᵒᵖ) h51op
      ((RingProperty.left_iff_right_op R).mp hl)⟩
  · exact ⟨P_96_left_of_P_51_of_P_96_right h51 hr, hr⟩

end DartLean
