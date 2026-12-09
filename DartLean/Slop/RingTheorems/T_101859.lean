module

public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Socle.MaxRingFreeIdeal
public import DartLean.Slop.Socle.MaxRingPrincipal

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-!
# `T_101859` — prime left PIR and right max ⟹ simple

Suppose `R` is prime and left principal, and let `J` be a two-sided ideal.  If `J` is
nonzero, write `J = R d`.  Two-sidedness makes `d` normalize (`dR ⊆ Rd`), and
`MaxRingPrincipal.lann_eq_zero` shows that `d` has zero left annihilator: primeness and the
Noetherian chain condition on left ideals imply this.  Thus `R → J`, `r ↦ r d`, is an
isomorphism of left modules.  The zero ideal and `R` are free as well, so every two-sided ideal
is left-free.  `MaxRingPRU.isSimpleRing_of_free_left` then applies the **right** max hypothesis.

The zero ring satisfies the three property hypotheses vacuously, so `[Nontrivial R]` is necessary
for `IsSimpleRing`.  Tuganbaev, *Rings Close to Regular*, Proposition 26.13 (p. 218), assumes
matching handedness for its max and principal-right-ideal hypotheses, so it does not give this
crossed-handed rule; this result uses the project's free-ideal/max-ring argument instead.
-/

private theorem free_twoSidedIdeal_of_prime_leftPIR
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hPIR : IsPrincipalIdealRing R) (J : TwoSidedIdeal R) :
    Module.Free R J.asIdeal := by
  classical
  have : IsPrincipalIdealRing R := hPIR
  by_cases hJ0 : J = ⊥
  · subst J
    rw [TwoSidedIdeal.bot_asIdeal]
    exact Module.Free.of_subsingleton R _
  by_cases hJtop : J = ⊤
  · subst J
    exact Module.Free.of_equiv (Submodule.topEquiv (R := R) (M := R)).symm
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal J.asIdeal
  have hd_mem : d ∈ J := by
    rw [← TwoSidedIdeal.mem_asIdeal, hd]
    exact Submodule.mem_span_singleton_self d
  have hd0 : d ≠ 0 := by
    intro hdz
    apply hJ0
    ext x
    rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, hd,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ => by simpa [hdz] using ha.symm,
      fun hx => ⟨0, by simp [hdz, hx]⟩⟩
  have hnorm : ∀ a : R, ∃ b : R, d * a = b * d := by
    intro a
    have hmem : d * a ∈ J.asIdeal :=
      TwoSidedIdeal.mem_asIdeal.2 (J.mul_mem_right d a hd_mem)
    rw [hd, Submodule.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, by rw [← hb, smul_eq_mul]⟩
  have hreg : ∀ z : R, z * d = 0 → z = 0 := by
    intro z hz
    exact MaxRingPrincipal.lann_eq_zero hprime hd0 hnorm hz
  let g : R →ₗ[R] R := LinearMap.toSpanSingleton R R d
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hreg x (by simpa [g, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hx)
  have hrange : LinearMap.range g = J.asIdeal := by
    rw [LinearMap.range_toSpanSingleton, ← hd]
  exact Module.Free.of_equiv
    ((LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hrange))

@[dart_ring_theorem]
theorem T_101859 [Nontrivial R] :
    P_148.right R ∧ P_9 R ∧ P_66.left R → P_3 R := by
  dsimp [P_148, P_9, P_66, P_3]
  rintro ⟨hmax, hprime, hPIR⟩
  exact MaxRingPRU.isSimpleRing_of_free_left
    (fun J => free_twoSidedIdeal_of_prime_leftPIR hprime hPIR J)
    (Or.inr hmax)

end DartLean
