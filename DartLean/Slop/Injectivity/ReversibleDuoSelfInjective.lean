module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.RingTheorems.T_100610
public import DartLean.Slop.RingTheorems.T_100706
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.Socle.DuoSocleMirror

@[expose] public section

/-! # Duo self-injectivity transfers across sides in a reversible ring

In a reversible ring, being right duo and right self-injective is equivalent to being left duo
and left self-injective (`ReversibleDuoInjective.right_iff_left`).
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

namespace ReversibleDuoInjective

private theorem commute_mul_eq (hrev : P_35 R) {x c d : R} :
    x * c = x * d ↔ c * x = d * x := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [← sub_mul]
    exact hrev _ _ (by rw [mul_sub, h, sub_self])
  · intro h
    apply sub_eq_zero.mp
    rw [← mul_sub]
    exact hrev _ _ (by rw [sub_mul, h, sub_self])

/-- Reversibility identifies the two annihilator conditions in the principal injectivity test. -/
private theorem left_principal (hrev : P_35 R) (hduo : P_84.right R) (hinj : P_80.right R) :
    P_95.left R := by
  apply (P_95_iff R).mpr
  intro a b hab
  obtain ⟨d, hd⟩ := (P_95_iff Rᵐᵒᵖ).mp (pInjective_of_injective hinj) (op a) (op b)
    (fun x hx => unop_injective (hrev _ _ (hab (unop x) (hrev _ _ (congrArg unop hx)))))
  let I : Ideal Rᵐᵒᵖ := Ideal.span {op a}
  have := hduo I
  have hb : op b ∈ I := hd ▸ Ideal.mul_mem_right d I (Ideal.mem_span_singleton_self (op a))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
  exact ⟨unop c, (congrArg unop hc).symm⟩

/-- For a reversible duo ring the right Ikeda–Nakayama identity also holds on the left. -/
private theorem left_IN (hrev : P_35 R) (hL : P_84.left R) (hR : P_84.right R)
    (hinj : P_80.right R) : P_106.left R := by
  let Ω := DuoSocle.opIdealOrderIso hL hR
  have hIN : P_106.left Rᵐᵒᵖ := P_106_left_of_injective hinj
  intro I J a
  constructor
  · intro h
    obtain ⟨b, c, hb, hc, hbc⟩ := (hIN (Ω I) (Ω J) (op a)).mp fun y hy =>
      unop_injective (hrev _ _ (h (unop y) ⟨hy.1, hy.2⟩))
    exact ⟨unop b, unop c,
      fun x hx => hrev _ _ (congrArg unop (hb (op x) hx)),
      fun x hx => hrev _ _ (congrArg unop (hc (op x) hx)),
      congrArg unop hbc⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- Principal injectivity and the Ikeda–Nakayama identity give common right multipliers
on finite subsets of the domain. -/
private theorem finite_agreement (hp : P_95.left R) (hIN : P_106.left R) {I : Ideal R}
    (f : I →ₗ[R] R) (t : Finset I) : ∃ c : R, ∀ x ∈ t, f x = (x : R) * c := by
  classical
  let J : Ideal R := Ideal.span (Subtype.val '' (t : Set I))
  have hJ : J ≤ I := Ideal.span_le.mpr (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  let g := f.comp (Submodule.inclusion hJ)
  have hJfg : J.FG := ⟨t.image Subtype.val, by simp [J]⟩
  have : Module.Finite R ↥J := Module.Finite.of_fg hJfg
  have hg : g.range.FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map g
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul g).mp
    (PInjINFI.P_108_left_of_P_95_of_P_106 hp hIN J g hg)
  exact ⟨c, fun x hx => hc x.val (Ideal.subset_span ⟨x, hx, rfl⟩)⟩

/-- Reverse each coefficient equation. Finite solvability makes the resulting prescribed
values right-linear on the opposite ideal, so one right Baer extension solves all equations. -/
private theorem left_duo_and_self_injective (hrev : P_35 R) (hR : P_84.right R)
    (hinj : P_80.right R) : P_84.left R ∧ P_80.left R := by
  classical
  have hL := T_100706 ⟨T_179 hrev, pInjective_of_injective hinj⟩
  refine ⟨hL, ?_⟩
  have hp := left_principal hrev hR hinj
  have hIN := left_IN hrev hL hR hinj
  apply Module.Baer.injective
  intro I f
  let J := DuoSocle.opIdealOrderIso hL hR I
  let back (x : J) : I := ⟨unop x.val, x.property⟩
  have hs (x : I) : ∃ c : R, f x = (x : R) * c := by
    obtain ⟨c, hc⟩ := finite_agreement hp hIN f {x}
    exact ⟨c, hc x (Finset.mem_singleton_self x)⟩
  choose c hc using hs
  let F (x : J) : Rᵐᵒᵖ := op (c (back x) * unop x.val)
  have hF (t : Finset J) : ∃ d : Rᵐᵒᵖ, ∀ x ∈ t, F x = x.val * d := by
    obtain ⟨d, hd⟩ := finite_agreement hp hIN f (t.image back)
    refine ⟨op d, fun x hx => unop_injective ?_⟩
    exact (commute_mul_eq hrev).mp ((hc (back x)).symm.trans (hd _ (Finset.mem_image_of_mem back hx)))
  let G : J →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := F
      map_add' x y := by
        obtain ⟨d, hd⟩ := hF {x + y, x, y}
        rw [hd (x + y) (by simp), hd x (by simp), hd y (by simp)]
        exact add_mul _ _ _
      map_smul' r x := by
        obtain ⟨d, hd⟩ := hF {r • x, x}
        change F (r • x) = r * F x
        rw [hd (r • x) (by simp), hd x (by simp)]
        exact mul_assoc _ _ _ }
  obtain ⟨g, hg⟩ := Module.Baer.of_injective hinj J G
  refine ⟨LinearMap.mulRight R (unop (g 1)), fun x hx => ?_⟩
  let y : J := ⟨op x, hx⟩
  have heq : unop (g 1) * x = c ⟨x, hx⟩ * x := by
    have h := hg y.val y.property
    rw [eq_mulRight_one g] at h
    exact congrArg unop h
  change x * unop (g 1) = _
  exact ((commute_mul_eq hrev).mpr heq).trans (hc ⟨x, hx⟩).symm

end ReversibleDuoInjective

/-- In a reversible ring, being right duo and right self-injective is equivalent to being
left duo and left self-injective. The missing duo condition follows from semicommutativity
and principal injectivity. The annihilator identity for intersections then gives finite
agreement, which transfers across reversibility and is solved by one Baer extension.
No published source is known for this equivalence. -/
theorem ReversibleDuoInjective.right_iff_left :
    (P_35 R ∧ P_84.right R ∧ P_80.right R) ↔ (P_35 R ∧ P_84.left R ∧ P_80.left R) := by
  constructor
  · rintro ⟨hrev, hduo, hinj⟩
    exact ⟨hrev, ReversibleDuoInjective.left_duo_and_self_injective hrev hduo hinj⟩
  · rintro ⟨hrev, hduo, hinj⟩
    exact ⟨hrev, ReversibleDuoInjective.left_duo_and_self_injective (R := Rᵐᵒᵖ)
      (P_35.symmetric hrev) (RingProperty.right_op_of_left R hduo)
      (RingProperty.right_op_of_left R hinj)⟩

end DartLean
