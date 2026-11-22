module

public import DartLean.Slop.Idealization.TrivialExtension

@[expose] public section

/-! # Faith–Menal: trivial extensions that are right Johns rings

C. Faith, P. Menal, *A counter example to a conjecture of Johns*, Proc. Amer. Math. Soc. **116**
(1992) 21–26, **Theorem 2.1** ("if" part).  Let `A` be a right Noetherian ring and `W` an
`A`-bimodule such that `W_A` is simple, injective, and (up to isomorphism) the unique simple right
`A`-module — e.g. `A` a right V-ring with a unique simple right module `W` (FM additionally
assume `A` is a domain, which the argument does not need).  Then the trivial extension
`A ⋉ W = TrivSqZeroExt A W` is a **right Johns ring**: right Noetherian, and every right ideal is
a right annihilator.

The ring-theoretic core (N&Y Theorem 8.15 (2)⇒(1)) is `isRightDualRing_trivSqZeroExt` in
`DartLean/Slop/Idealization/TrivialExtension.lean`, which additionally assumes `W` is a faithful left
`A`-module.  FM obtain faithfulness from simplicity of `A`; here it is derived directly
(`faithfulSMul_of_cogenerator`) from the hypotheses:

* `W` is a faithful *right* module: the cogenerator step (`exists_smul_eq_zero_smul_ne_zero`,
  which uses injectivity and uniqueness of `W`) applied to the zero right ideal;
* if `a • W = 0` then the right ideal `R a R` kills `W` on the left, so it is proper, and the
  cogenerator step gives `w ≠ 0` with `w · R a = 0`; since `W = w · R`, `W · a = 0`, so `a = 0`.
-/

namespace DartLean

universe u

open TrivSqZeroExt MulOpposite

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

omit [SMulCommClass R Rᵐᵒᵖ W] in
/-- If `W_R` is simple, Baer-injective and the unique simple right `R`-module, then `W` is a
faithful left `R`-module. -/
theorem faithfulSMul_of_cogenerator (hW : IsSimpleModule Rᵐᵒᵖ W) (hBaer : Module.Baer Rᵐᵒᵖ W)
    (huniq : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
      Nonempty (M ≃ₗ[Rᵐᵒᵖ] W)) : FaithfulSMul R W := by
  have : Nontrivial W := IsSimpleModule.nontrivial Rᵐᵒᵖ W
  -- right faithfulness
  have hright : ∀ b : R, (∀ w : W, op b • w = 0) → b = 0 := by
    intro b hb
    by_contra hb0
    obtain ⟨w, -, hw⟩ := exists_smul_eq_zero_smul_ne_zero (T := (⊥ : Ideal Rᵐᵒᵖ)) hBaer huniq
      (c := op b) (by simpa using hb0)
    exact hw (hb w)
  refine ⟨fun {a b} hab => ?_⟩
  rw [← sub_eq_zero]
  set c := a - b
  have hc : ∀ w : W, c • w = 0 := fun w => by rw [sub_smul, hab, sub_self]
  -- the right ideal `R c R`, as a left ideal of `Rᵐᵒᵖ`
  let T : Ideal Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ (Set.range fun r : R => op (r * c))
  have hT : ∀ z ∈ T, ∀ w : W, unop z • w = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy => obtain ⟨r, rfl⟩ := hy; intro w; rw [unop_op, mul_smul, hc, smul_zero]
    | zero => intro w; simp
    | add y z _ _ hy hz => intro w; rw [unop_add, add_smul, hy, hz, add_zero]
    | smul y z _ hz =>
      intro w
      rw [smul_eq_mul, unop_mul, mul_smul, hz]
  have h1 : (1 : Rᵐᵒᵖ) ∉ T := by
    intro h1
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (by simpa using hT 1 h1 w)
  obtain ⟨w, hwT, hw1⟩ := exists_smul_eq_zero_smul_ne_zero hBaer huniq h1
  rw [one_smul] at hw1
  have hspan : Submodule.span Rᵐᵒᵖ {w} = ⊤ :=
    (hW.eq_bot_or_eq_top _).resolve_left fun h => hw1 (Submodule.span_singleton_eq_bot.mp h)
  apply hright
  intro w'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := w'))
  rw [smul_smul, show op c * r = op (unop r * c) by rw [op_mul, op_unop]]
  exact hwT _ (Submodule.subset_span ⟨unop r, rfl⟩)

/-- **Faith–Menal Theorem 2.1 ("if")**: if `R` is right Noetherian and `W_R` is simple,
Baer-injective and the unique simple right `R`-module, then `T(R, W)` is a **right Johns ring**:
right Noetherian and right dual. -/
theorem isRightJohns_trivSqZeroExt [IsNoetherianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W)
    (hBaer : Module.Baer Rᵐᵒᵖ W)
    (huniq : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
      Nonempty (M ≃ₗ[Rᵐᵒᵖ] W)) :
    IsNoetherianRing (TrivSqZeroExt R W)ᵐᵒᵖ ∧ IsRightDualRing (TrivSqZeroExt R W) := by
  have := faithfulSMul_of_cogenerator hW hBaer huniq
  exact ⟨isNoetherianRing_op_trivSqZeroExt hW, isRightDualRing_trivSqZeroExt hW hBaer huniq⟩

/-- **Faith–Menal Theorem 2.1 ("if")**, V-ring form: `R` right Noetherian, every simple right
`R`-module injective (right V-ring), and `W_R` simple and the unique simple right module. -/
theorem isRightJohns_trivSqZeroExt_of_vRing [IsNoetherianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W)
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
      Module.Injective Rᵐᵒᵖ M)
    (huniq : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
      Nonempty (M ≃ₗ[Rᵐᵒᵖ] W)) :
    IsNoetherianRing (TrivSqZeroExt R W)ᵐᵒᵖ ∧ IsRightDualRing (TrivSqZeroExt R W) :=
  isRightJohns_trivSqZeroExt hW (Module.Baer.of_injective (hV W hW)) huniq

end DartLean
