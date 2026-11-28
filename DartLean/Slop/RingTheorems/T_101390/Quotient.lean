module

public import DartLean.Slop.RingTheorems.T_100738.FaticoniQF
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_417
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

/-! # Annihilator chain conditions and the classical right quotient of an FPF ring

Once all elements with zero left annihilator are regular, the classical right quotient ring
is left self-injective. Its right annihilators contract to right annihilators in the source.
Thus ACC on left annihilators passes to the quotient, making it right Artinian by Rutter.
ACC on right annihilators then descends to the source.
-/

namespace DartLean.FPFRegularity

open MulOpposite FaticoniQF

universe u

variable {R Q : Type u} [Ring R] [Ring Q] {ι : R →+* Q}

private theorem P_90_right_quot (hQ : IsRightQuot ι) (h90 : P_90.right R)
    (hclear : ∀ x z : Q, (∀ r : R, (∃ y, ι r * x = ι y) → ι r * z = 0) → z = 0) :
    P_90.right Q := by
  intro f hf hmono
  let g (n : ℕ) := (RingHom.op ι) ⁻¹' f n
  have hg (n : ℕ) : ∃ X : Set Rᵐᵒᵖ, g n = {b | ∀ x ∈ X, b * x = 0} := by
    obtain ⟨Y, hY⟩ := hf n
    let X : Set Rᵐᵒᵖ := {x | ∃ y ∈ Y, ∃ r : R, ι r * y.unop = ι x.unop}
    refine ⟨X, Set.ext fun b => ?_⟩
    change op (ι b.unop) ∈ f n ↔ _
    rw [hY]
    constructor
    · rintro hb x ⟨y, hy, r, hr⟩
      have h : y.unop * ι b.unop = 0 := by
        simpa only [unop_mul, unop_op, unop_zero] using congrArg unop (hb y hy)
      apply unop_injective
      change x.unop * b.unop = 0
      exact hQ.inj (by rw [map_mul, ← hr, mul_assoc, h, mul_zero, map_zero])
    · intro hb y hy
      apply unop_injective
      change y.unop * ι b.unop = 0
      refine hclear y.unop _ fun r ⟨x, hx⟩ => ?_
      have h : op x ∈ X := ⟨y, hy, r, hx⟩
      have he := congrArg unop (hb _ h)
      change x * b.unop = 0 at he
      rw [← mul_assoc, hx, ← map_mul, he, map_zero]
  obtain ⟨n, hn⟩ := h90 g hg (fun n _ ha => hmono n ha)
  refine ⟨n, fun q hq => ?_⟩
  obtain ⟨a, s, hs, hqs⟩ := hQ.frac q.unop
  obtain ⟨Y, hY⟩ := hf n
  have ha : op a ∈ g n := by
    change op (ι a) ∈ f n
    rw [← hqs, op_mul, op_unop, hY]
    intro y hy
    have h := show q ∈ ({b | ∀ x ∈ Y, b * x = 0} : Set Qᵐᵒᵖ) from hY ▸ hq
    rw [mul_assoc, h y hy, mul_zero]
  have ha' : op (ι a) ∈ f (n + 1) := hn ha
  obtain ⟨Y', hY'⟩ := hf (n + 1)
  rw [hY'] at ha' ⊢
  intro y hy
  have h := congrArg unop (ha' y hy)
  change y.unop * ι a = 0 at h
  apply unop_injective
  change y.unop * q.unop = 0
  exact (hQ.isUnit s hs).mul_right_cancel (by rw [mul_assoc, hqs, h, zero_mul])

private theorem P_89_right_of_quot (hQ : IsRightQuot ι) (h89 : P_89.right Q) :
    P_89.right R := by
  intro f hf hmono
  -- Annihilating the larger testing set given by the right-annihilator Galois connection
  -- lets us use the same witnesses for the inclusions over the quotient.
  let T (n : ℕ) := {y : Rᵐᵒᵖ | ∀ x ∈ f n, x * y = 0}
  have hT (n : ℕ) : f n = {x | ∀ y ∈ T n, x * y = 0} := by
    obtain ⟨X, hX⟩ := hf n
    refine Set.ext fun x => ⟨fun hx _ hy => hy x hx, fun hx => ?_⟩
    rw [hX]
    exact fun y hy => hx y fun a ha =>
      (show a ∈ ({b | ∀ b' ∈ X, b * b' = 0} : Set Rᵐᵒᵖ) from hX ▸ ha) y hy
  let g (n : ℕ) := {x : Qᵐᵒᵖ | ∀ y ∈ (RingHom.op ι) '' T n, x * y = 0}
  obtain ⟨n, hn⟩ := h89 g (fun n => ⟨_, rfl⟩) (by
    rintro n x hx _ ⟨y, hy, rfl⟩
    exact hx _ ⟨y, fun b hb => hy b (hmono n hb), rfl⟩)
  have hpre (k : ℕ) (x : Rᵐᵒᵖ) : (RingHom.op ι) x ∈ g k ↔ x ∈ f k := by
    rw [hT]
    refine ⟨fun hx y hy => ?_, ?_⟩
    · apply unop_injective
      apply hQ.inj
      have h := congrArg unop (hx _ ⟨y, hy, rfl⟩)
      change ι y.unop * ι x.unop = 0 at h
      simpa only [unop_mul, unop_zero, map_mul, map_zero] using h
    · rintro hx _ ⟨y, hy, rfl⟩
      rw [← map_mul, hx y hy, map_zero]
  exact ⟨n, fun x hx => (hpre n x).mp (hn ((hpre (n + 1) x).mpr hx))⟩

/-- Same-side ACC on annihilators transfers to the opposite side for a left FPF ring of finite
left uniform dimension, provided every element with zero left annihilator is regular. -/
theorem P_89_right_of_regular (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.left R)
    (hreg : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R) :
    P_89.right R := by
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_regular h79 h85 hreg
  let _ := inst
  let Q := (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ
  let _ : Module R Q := Module.compHom Q (ιQ (R := R))
  have hsmul : ∀ (r : R) (q : Q), r • q = ιQ r * q := fun _ _ => rfl
  have hQ := isRightQuot_ιQ (R := R)
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨Φ, hΦ⟩ := exists_Φ hQ hsmul hE
  have hbij : Function.Bijective Φ :=
    ⟨Φ_injective h85 hQ hsmul hE hΦ, Φ_surjective_of_regular h79 h85 hreg hQ hsmul hE hΦ⟩
  have hinj : Module.Injective Q Q := injective_self hQ hsmul
    (injective_of_linearEquiv (LinearEquiv.ofBijective Φ hbij).symm hE.injective_module)
  have h90 : P_90.right Q := P_90_right_quot hQ (T_120_mirror.mp h89)
    (eq_zero_of_forall_mul h79 h85 hQ hsmul hE)
  have : IsArtinianRing Qᵐᵒᵖ := T_417_core (T_120_mirror.mpr h90) (pInjective_of_injective hinj)
  exact P_89_right_of_quot hQ (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance)

end DartLean.FPFRegularity
