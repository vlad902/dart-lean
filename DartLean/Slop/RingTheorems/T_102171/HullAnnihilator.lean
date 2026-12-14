module

public import DartLean.Slop.RingTheorems.T_102170.Hull
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.NCAdicCompletion.Op

@[expose] public section

/-! # Cancellation modulo ideal annihilators in an FPF ring -/

namespace DartLean.FPFCrossed

open MulOpposite QuasiContIC

universe u

variable {R : Type u} [Ring R]

private theorem dedekindFinite_of_retract {E F : Type u} [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] [IsDedekindFiniteMonoid (Module.End R E)]
    (i : F →ₗ[R] E) (p : E →ₗ[R] F) (hp : ∀ x, p (i x) = x) :
    IsDedekindFiniteMonoid (Module.End R F) := by
  let L : Module.End R F → Module.End R E := fun f => i ∘ₗ f ∘ₗ p
  have hL (f g : Module.End R F) : L f * L g = L (f * g) := by
    ext x
    change i (f (p (i (g (p x))))) = i (f (g (p x)))
    rw [hp]
  let C := 1 - L 1
  have hC₁ (f : Module.End R F) : L f * C = 0 := by
    change L f * (1 - L 1) = 0
    rw [mul_sub, mul_one, hL, mul_one, sub_self]
  have hC₂ (f : Module.End R F) : C * L f = 0 := by
    change (1 - L 1) * L f = 0
    rw [sub_mul, one_mul, hL, one_mul, sub_self]
  have hCC : C * C = C := by
    change C * (1 - L 1) = C
    rw [mul_sub, mul_one, hC₂, sub_zero]
  have hprod (f g : Module.End R F) : (L f + C) * (L g + C) = L (f * g) + C := by
    rw [add_mul, mul_add, mul_add, hC₁, hC₂, hCC, add_zero, zero_add, hL]
  refine ⟨fun {a b} hab => ?_⟩
  have hone : (L a + C) * (L b + C) = 1 := by rw [hprod, hab]; dsimp [C]; abel
  have hrev := mul_eq_one_comm.mp hone
  rw [hprod] at hrev
  have hrev' : L (b * a) = L 1 := add_right_cancel (hrev.trans (by dsimp [C]; abel))
  ext x
  have h := congrArg p (LinearMap.congr_fun hrev' (i x))
  change p (i ((b * a) (p (i x)))) = p (i (p (i x))) at h
  simpa only [hp, one_apply_eq_self] using h

/-- An injective hull of a left ideal inherits direct finiteness from the hull of the ring. -/
private theorem exists_idealHull_dedekindFinite (h79 : P_79.left R) (I : Ideal R) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (ι : I →ₗ[R] E),
      IsInjectiveHull ι ∧ IsDedekindFiniteMonoid (Module.End R E) := by
  obtain ⟨F, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) I
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := R) R
  let := FPFHullInvariant.hull_dedekindFinite hj h79
  obtain ⟨i, hi⟩ := hj.injective_module.out ι hι.injective_map (j ∘ₗ I.subtype)
  have hii : Function.Injective i := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hne
    obtain ⟨x, ⟨⟨y, rfl⟩, hx⟩, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hι.essential_range _ hne)
    have hz : j (y : R) = 0 := (hi y).symm.trans hx
    have hy : y = 0 := Subtype.ext (hj.injective_map (by simpa using hz))
    exact hx0 (by rw [hy, map_zero])
  obtain ⟨p, hp⟩ := hι.injective_module.out i hii (LinearMap.id : Module.End R F)
  exact ⟨F, ‹_›, ‹_›, ι, hι, dedekindFinite_of_retract i p hp⟩

private theorem reverse_comp_fixes_range {M E : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {ι : M →ₗ[R] E}
    (hι : IsInjectiveHull ι) [IsDedekindFiniteMonoid (Module.End R E)]
    {A B : Module.End R E} (hBA : ∀ x, B (A (ι x)) = ι x)
    (hB : ∀ x, ∃ y, B (ι x) = ι y) (x : M) : A (B (ι x)) = ι x := by
  have hi : Function.Injective (B * A) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hne
    obtain ⟨z, ⟨⟨y, rfl⟩, hz⟩, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hι.essential_range _ hne)
    exact hz0 ((hBA y).symm.trans hz)
  obtain ⟨C, hC⟩ := hι.injective_module.out (B * A) hi (LinearMap.id : Module.End R E)
  have hleft : C * (B * A) = 1 := by ext y; exact hC y
  have hright : B * (A * C) = 1 := by
    rw [← mul_assoc, mul_eq_one_comm.mp hleft]
  have hB_inj : Function.Injective B := by
    have hl := mul_eq_one_comm.mp hright
    exact (show Function.LeftInverse (A * C) B from fun y => LinearMap.congr_fun hl y).injective
  obtain ⟨y, hy⟩ := hB x
  exact hB_inj (by rw [hy, hBA y])

/-- In a left FPF ring, right multipliers on a two-sided ideal are directly finite. -/
theorem cancel_on_ideal (h79 : P_79.left R) (I : Ideal R) [I.IsTwoSided]
    {a b : R} (hab : ∀ x ∈ I, x * (a * b) = x) : ∀ x ∈ I, x * (b * a) = x := by
  obtain ⟨E, _, _, ι, hι, hdf⟩ := exists_idealHull_dedekindFinite h79 I
  let mul (r : R) : Module.End R I :=
    (LinearMap.mulRight R r ∘ₗ I.subtype).codRestrict I
      (fun x => I.mul_mem_right r x.property)
  obtain ⟨A, hA⟩ := hι.injective_module.out ι hι.injective_map (ι ∘ₗ mul a)
  obtain ⟨B, hB⟩ := hι.injective_module.out ι hι.injective_map (ι ∘ₗ mul b)
  have hBA (x : I) : B (A (ι x)) = ι x := by
    rw [hA x]
    change B (ι (mul a x)) = ι x
    rw [hB (mul a x)]
    change ι (mul b (mul a x)) = ι x
    congr 1
    exact Subtype.ext (by change ((x : R) * a) * b = x; rw [mul_assoc, hab _ x.property])
  intro x hx
  have hAB := reverse_comp_fixes_range hι hBA
    (fun z => ⟨mul b z, hB z⟩) (⟨x, hx⟩ : I)
  rw [hB _] at hAB
  change A (ι (mul b ⟨x, hx⟩)) = ι ⟨x, hx⟩ at hAB
  rw [hA _] at hAB
  have hz : mul a (mul b ⟨x, hx⟩) = ⟨x, hx⟩ := hι.injective_map hAB
  exact (mul_assoc x b a).symm.trans (congrArg Subtype.val hz)

/-- In a right FPF ring, left multipliers on a two-sided ideal are directly finite. -/
theorem cancel_on_ideal_right (h79 : P_79.right R) (I : Ideal R) [I.IsTwoSided]
    {a b : R} (hab : ∀ x ∈ I, (a * b) * x = x) : ∀ x ∈ I, (b * a) * x = x := by
  let J := NCAdicCompletion.opIdeal' I
  have h (x : Rᵐᵒᵖ) (hx : x ∈ J) : x * (op b * op a) = x :=
    unop_injective (by simpa using hab x.unop hx)
  intro x hx
  exact congrArg unop (cancel_on_ideal h79 J h (op x) hx)

end DartLean.FPFCrossed
