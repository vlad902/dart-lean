module

public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Distributive.NoetherianSerial

@[expose] public section

namespace DartLean

/-! # Hereditary von Neumann regular rings with a semisimple "socle" ideal

In a von Neumann regular ring `R`:

* `projective_of_isSimpleModule_of_injective` — a simple module embedding in `R` is projective
  (it is `R t ≅ R (y t)` for `t = t y t`);
* `projective_of_isSemisimpleModule_ideal` — hence every left ideal that is semisimple as a module
  is projective (a direct sum of projective simples);
* `projective_of_idempotent_split` — `L = R f ⊕ {l ∈ L | l f = 0}` for an idempotent `f ∈ L`;
* `forall_projective_of_semisimple_socle` — if some left ideal `X` is a semisimple module and every
  left ideal `L ⊄ X` contains an idempotent `f` with `{l ∈ L | l f = 0} ⊆ X`, then `R` is left
  hereditary.  This is the shape of `R_93 = ℚ·1 + Soc(End V)` on either side. -/

namespace RegularSocleHereditary

universe u

variable {R : Type u} [Ring R]

/-- **A simple module embedded in a von Neumann regular ring is projective.** -/
theorem projective_of_isSimpleModule_of_injective (hreg : IsVonNeumannRegular R)
    {N : Type u} [AddCommGroup N] [Module R N] [IsSimpleModule R N] (j : N →ₗ[R] R)
    (hj : Function.Injective j) : Module.Projective R N := by
  have := IsSimpleModule.nontrivial R N
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  set t := j n
  have ht : t ≠ 0 := fun h => hn (hj (by rw [map_zero]; exact h))
  obtain ⟨y, hy⟩ := hreg t
  set f := y * t
  have hf : IsIdempotentElem f := by
    change y * t * (y * t) = y * t
    calc y * t * (y * t) = y * (t * y * t) := by simp only [mul_assoc]
      _ = y * t := by rw [← hy]
  set g : N →ₗ[R] R := LinearMap.mulRight R f ∘ₗ j
  have hgn : g n = t := by
    change t * (y * t) = t
    rw [← mul_assoc, ← hy]
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker g) with h | h
    · exact h
    · exfalso
      have : n ∈ LinearMap.ker g := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, hgn] at this
      exact ht this
  have hrange : LinearMap.range g = Ideal.span {f} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine ⟨y • n, ?_⟩
      change j (y • n) * f = f
      rw [map_smul, smul_eq_mul]
      exact hf.eq
  have : Module.Projective R (Ideal.span {f}) := NoethSerial.projective_span_idem hf
  have e : N ≃ₗ[R] ↥(Ideal.span {f}) :=
    (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq _ _ hrange)
  exact Module.Projective.of_equiv e.symm

/-- **A left ideal that is a semisimple module is projective** (von Neumann regular `R`). -/
theorem projective_of_isSemisimpleModule_ideal (hreg : IsVonNeumannRegular R) (L : Ideal R)
    [IsSemisimpleModule R L] : Module.Projective R L := by
  obtain ⟨s, e, -, hsimple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R L
  have hproj : ∀ m : s, Module.Projective R m.val := fun m => by
    have := hsimple m
    exact projective_of_isSimpleModule_of_injective hreg (L.subtype ∘ₗ m.val.subtype)
      (L.injective_subtype.comp m.val.injective_subtype)
  exact Module.Projective.of_equiv e.symm

/-- The left ideal `{l ∈ L | l f = 0}`. -/
def annRight (L : Ideal R) (f : R) : Ideal R where
  carrier := {l | l ∈ L ∧ l * f = 0}
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [add_mul, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨L.zero_mem, zero_mul f⟩
  smul_mem' c _ ha := ⟨L.smul_mem c ha.1, by rw [smul_eq_mul, mul_assoc, ha.2, mul_zero]⟩

/-- **`L = R f ⊕ {l ∈ L | l f = 0}`** for an idempotent `f ∈ L`. -/
theorem projective_of_idempotent_split (L : Ideal R) {f : R} (hfL : f ∈ L)
    (hf : IsIdempotentElem f) (h' : Module.Projective R (annRight L f)) :
    Module.Projective R L := by
  have hspan : Ideal.span {f} ≤ L := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfL))
  have : Module.Projective R (Ideal.span {f}) := NoethSerial.projective_span_idem hf
  let toFun : L →ₗ[R] (↥(Ideal.span {f}) × ↥(annRight L f)) :=
    LinearMap.prod
      ((LinearMap.mulRight R f ∘ₗ L.subtype).codRestrict _ fun x =>
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      ((L.subtype - LinearMap.mulRight R f ∘ₗ L.subtype).codRestrict _ fun x =>
        ⟨L.sub_mem x.property (L.mul_mem_left _ hfL), by
          change ((x : R) - x * f) * f = 0
          rw [sub_mul, mul_assoc, hf.eq, sub_self]⟩)
  let invFun : (↥(Ideal.span {f}) × ↥(annRight L f)) →ₗ[R] L :=
    LinearMap.coprod (Submodule.inclusion hspan)
      (Submodule.inclusion fun _ hx => hx.1)
  have e : L ≃ₗ[R] (↥(Ideal.span {f}) × ↥(annRight L f)) :=
    { toFun with
      invFun := invFun
      left_inv := fun x => by
        refine Subtype.ext ?_
        change (x : R) * f + ((x : R) - x * f) = x
        abel
      right_inv := fun p => by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        have hb2 : b * f = 0 := hb.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (r * f + b) * f = r * f
          rw [add_mul, mul_assoc, hf.eq, hb2, add_zero]
        · change (r * f + b) - (r * f + b) * f = b
          rw [add_mul, mul_assoc, hf.eq, hb2, add_zero, add_sub_cancel_left] }
  exact Module.Projective.of_equiv e.symm

/-- **Left hereditary from a semisimple socle-like ideal.** -/
theorem forall_projective_of_semisimple_socle (hreg : IsVonNeumannRegular R) (X : Ideal R)
    [IsSemisimpleModule R X]
    (hsplit : ∀ L : Ideal R, ¬ L ≤ X →
      ∃ f ∈ L, IsIdempotentElem f ∧ ∀ l ∈ L, l * f = 0 → l ∈ X)
    (L : Ideal R) : Module.Projective R L := by
  have hsub : ∀ L' : Ideal R, L' ≤ X → Module.Projective R L' := by
    intro L' hle
    have : IsSemisimpleModule R L' :=
      IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact projective_of_isSemisimpleModule_ideal hreg L'
  by_cases hL : L ≤ X
  · exact hsub L hL
  · obtain ⟨f, hfL, hf, hX⟩ := hsplit L hL
    exact projective_of_idempotent_split L hfL hf
      (hsub _ fun l hl => hX l hl.1 hl.2)

end RegularSocleHereditary

end DartLean
