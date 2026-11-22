module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace DartLean

universe u

open TrivSqZeroExt

/-! # Faith's lemma, sufficiency: when a trivial extension is left self-injective

C. Faith, *Self-injective rings*, Proc. Amer. Math. Soc. **77** (1979), no. 2, 157–164, **Lemma 1** / **(2.2)**
(pp. 157–158), in its left-handed form (invoked by Faith as "the right-left symmetry of Lemma 1",
p. 159): the trivial extension `R = B ⋉ E` of a `B`-bimodule `E` is **left self-injective** as
soon as `ᵦE` is injective and `B = End(ᵦE)` canonically (every left `B`-endomorphism of `E` is
right multiplication by an element of `B`, and `E_B` is faithful).

The necessity half, on the right, is `DartLean/Slop/Idealization/TrivSqZeroExtInjective.lean`.

**The argument** (Baer's criterion; no injective hulls).  Let `I ⊴ R` be a left ideal and
`g : I → R` left `R`-linear.  The second projection `π : R → E` is left `B`-linear, so `π ∘ g` is a
`B`-linear map out of `I` (with `B` acting through `inl`); injectivity of `ᵦE` extends it to a
`B`-linear `h : R → E`.  Then `e ↦ h (inr e)` is a left `B`-endomorphism of `E`, hence right
multiplication by some `b`, and `r := (b, h 1)` satisfies `π (y * r) = h y` for every `y ∈ R`.
For `x ∈ I` put `z := g x - x * r`; then `π (y * z) = h (y * x) - h (y * x) = 0` for all `y`.
Taking `y = 1` gives `z.snd = 0`, and `y = inr e` gives `e · z.fst = 0` for all `e`, so
`z.fst = 0` by faithfulness.  So `g` is right multiplication by `r`. -/

namespace TrivSqZeroExt

variable {B : Type u} [Ring B] {E : Type u} [AddCommGroup E]
  [Module B E] [Module Bᵐᵒᵖ E] [SMulCommClass B Bᵐᵒᵖ E]

/-- `B` acting on `B ⋉ E` through `inl` is a scalar tower over left multiplication. -/
theorem isScalarTower_inl : IsScalarTower B (TrivSqZeroExt B E) (TrivSqZeroExt B E) :=
  ⟨fun b x y => by
    simp only [smul_eq_mul, ← inl_mul_eq_smul, mul_assoc]⟩

/-- **Faith, Lemma 1 / (2.2), sufficiency, left-handed** (*Self-injective rings*, Proc. Amer.
Math. Soc. **77** (1979), 157–164): if `ᵦE` is injective, every left `B`-endomorphism of `E` is
right multiplication by an element of `B`, and `E_B` is faithful, then the trivial extension
`B ⋉ E` is left self-injective. -/
theorem injective_self_of_injective_of_end
    (hE : Module.Injective B E)
    (hend : ∀ φ : E →ₗ[B] E, ∃ b : B, ∀ e, φ e = MulOpposite.op b • e)
    (hfaith : ∀ b : B, (∀ e : E, MulOpposite.op b • e = 0) → b = 0) :
    Module.Injective (TrivSqZeroExt B E) (TrivSqZeroExt B E) := by
  have := isScalarTower_inl (B := B) (E := E)
  refine Module.Baer.injective ?_
  intro I g
  let J : Submodule B (TrivSqZeroExt B E) := I.restrictScalars B
  let g0 : J →ₗ[B] E :=
    { toFun := fun x => (g ⟨x.val, x.property⟩).snd
      map_add' := fun x y => by
        have : (⟨(x + y).val, (x + y).property⟩ : I) = ⟨x.val, x.property⟩ + ⟨y.val, y.property⟩ := rfl
        simp only [this, map_add, snd_add]
      map_smul' := fun b x => by
        have : (⟨(b • x).val, (b • x).property⟩ : I) = (inl b : TrivSqZeroExt B E) • ⟨x.val, x.property⟩ :=
          Subtype.ext (by
            change b • x.val = inl b * x.val
            rw [inl_mul_eq_smul])
        simp only [this, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [inl_mul_eq_smul, snd_smul] }
  obtain ⟨h, hh⟩ := hE.out J.subtype Subtype.val_injective g0
  let φ : E →ₗ[B] E :=
    { toFun := fun e => h (inr e)
      map_add' := fun e e' => by rw [inr_add, map_add]
      map_smul' := fun b e => by rw [RingHom.id_apply, ← map_smul, inr_smul] }
  obtain ⟨b0, hb0⟩ := hend φ
  set r : TrivSqZeroExt B E := inl b0 + inr (h 1) with hr
  have key : ∀ y : TrivSqZeroExt B E, (y * r).snd = h y := by
    intro y
    have hy : y = y.fst • (1 : TrivSqZeroExt B E) + inr y.snd := by
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp
    have h1 : h y = y.fst • h 1 + MulOpposite.op b0 • y.snd := by
      conv_lhs => rw [hy]
      rw [map_add, map_smul]
      congr 1
      exact hb0 y.snd
    rw [h1, snd_mul]
    simp [hr]
  refine ⟨LinearMap.toSpanSingleton _ _ r, fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set z : TrivSqZeroExt B E := g ⟨x, hx⟩ - x * r with hz
  have hzero : ∀ y : TrivSqZeroExt B E, (y * z).snd = 0 := by
    intro y
    have hyx : y * x ∈ I := I.smul_mem y hx
    have e1 : (y * g ⟨x, hx⟩).snd = h (y * x) := by
      have : y * g ⟨x, hx⟩ = g ⟨y * x, hyx⟩ := by
        rw [← smul_eq_mul, ← map_smul]
        rfl
      rw [this]
      exact (hh ⟨y * x, hyx⟩).symm
    rw [hz, mul_sub, snd_sub, e1, ← mul_assoc, key, sub_self]
  have hsnd : z.snd = 0 := by simpa using hzero 1
  have hfst : z.fst = 0 := hfaith _ fun e => by
    have := hzero (inr e)
    simpa [snd_mul] using this
  have : z = 0 := TrivSqZeroExt.ext hfst hsnd
  rw [hz, sub_eq_zero] at this
  exact this.symm

end TrivSqZeroExt

end DartLean
