module

public import DartLean.Slop.RingTheorems.T_101989

@[expose] public section

/-! # Essential principal ideals of FPF rings -/

namespace DartLean.FPFCrossed

open QuasiContIC

universe u

variable {R : Type u} [Ring R]

/-- An endomorphism of an essential submodule that is injective extends to an automorphism
of a directly finite injective hull. -/
private theorem exists_equiv_extending {M E : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {ι : M →ₗ[R] E}
    (hι : IsInjectiveHull ι) [IsDedekindFiniteMonoid (Module.End R E)]
    (f : Module.End R M) (hf : Function.Injective f) :
    ∃ T : E ≃ₗ[R] E, ∀ x, T (ι x) = ι (f x) := by
  obtain ⟨A, hA⟩ := hι.injective_module.out ι hι.injective_map (ι ∘ₗ f)
  have hAi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hne
    obtain ⟨z, ⟨⟨x, rfl⟩, hz⟩, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hι.essential_range _ hne)
    have hfx : ι (f x) = 0 := (hA x).symm.trans hz
    exact hz0 (by rw [show x = 0 from hf (hι.injective_map (by simpa using hfx)), map_zero])
  obtain ⟨B, hB⟩ := hι.injective_module.out A hAi (LinearMap.id : Module.End R E)
  have hBA : B * A = 1 := by ext x; exact hB x
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have hAs : Function.Surjective A := fun x => ⟨B x, LinearMap.congr_fun hAB x⟩
  exact ⟨LinearEquiv.ofBijective A ⟨hAi, hAs⟩, hA⟩

/-- An element with injective right multiplication generates an essential left ideal in a left FPF ring. -/
theorem essential_span_of_cancel (h79 : P_79.left R) {s : R}
    (hs : ∀ x : R, x * s = 0 → x = 0) : IsEssential (Ideal.span {s}) := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let := FPFHullInvariant.hull_dedekindFinite hι h79
  let f : Module.End R R := LinearMap.mulRight R s
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    ext x
    exact ⟨fun hx => hs x hx, fun hx => by
      rw [(show x = 0 by simpa using hx)]; exact LinearMap.map_zero f⟩
  obtain ⟨T, hT⟩ := exists_equiv_extending hι f hf
  have hess := hι.essential_range.orderIso (Submodule.orderIsoMapComap T)
  have heq : Submodule.orderIsoMapComap T (LinearMap.range ι) = Submodule.map ι (Ideal.span {s}) := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a * s, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩, (hT a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      exact ⟨ι b, ⟨b, rfl⟩, hT b⟩
  rw [heq] at hess
  simpa only [Submodule.comap_map_eq_of_injective hι.injective_map] using
    essential_comap ι hess

end DartLean.FPFCrossed
