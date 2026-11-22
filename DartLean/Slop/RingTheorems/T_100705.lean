module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.QuasiFrobenius.CogeneratorSemilocal
public import DartLean.Slop.QuasiFrobenius.PFRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100705` — Abelian ∧ left cogenerator ⟹ left pseudo-Frobenius

**Proof.**  This project's own (no source found: Kasch, *Modules and Rings* 12.5.2 and
Faith–Walker 1967 need "semilocal" in place of "Abelian").  It reuses the Faith–Walker proof of
`CogeneratorSemilocal.lean`.  For every maximal left ideal `m`, the injective hull `E(R ⧸ m)`
embeds in `R` because `R` cogenerates it (`exists_hullData`): an injective left ideal `R f_m`,
`f_m² = f_m`, containing `u_m` with `ann u_m = m`.  In an Abelian ring `f_m` is central, so
`f_m u_m = u_m f_m = u_m ≠ 0`, i.e. `f_m ∉ m`.  So no maximal left ideal contains all the `f_m`,
`1 ∈ Σ_m R f_m R`, and `R` is a retract of a finite product of the injective `R f_m`: `R` is
left self-injective.  A left cogenerator ring is left Kasch, and left self-injective ∧ left Kasch
is left PF (`p78_left_iff_injective_and_kasch`).

The original proof also shows `R` is a finite product of local rings; that is not needed
for the conclusion.  Abelian cannot be dropped: a ring cogenerator need not be self-injective (B. L. Osofsky,
*A generalization of quasi-Frobenius rings*, J. Algebra 4 (1966) 373–387, Example 2), hence need
not be PF.
-/

namespace AbelianCogenerator

open CogenSemilocal

variable {R : Type u} [Ring R]

/-- **An Abelian left cogenerator ring is left self-injective.** -/
theorem injective (h40 : P_40 R) (hcog : P_102.{u}.left R) : Module.Injective R R := by
  classical
  choose I f u hD using fun (m : Ideal R) (hm : m.IsMaximal) => exists_hullData hcog hm
  have hfm : ∀ (m : Ideal R) (hm : m.IsMaximal), f m hm ∉ m := by
    intro m hm hfm
    have hfu : f m hm * u m hm = u m hm := by
      rw [h40 _ (hD m hm).idem (u m hm), (hD m hm).mul_f _ (hD m hm).u_mem]
    have hu : u m hm = 0 := by rw [← hfu]; exact ((hD m hm).ann _).mpr hfm
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (((hD m hm).ann 1).1 (by rw [hu, mul_zero])))
  set S : Set R := {z | ∃ (m : Ideal R) (hm : m.IsMaximal) (r : R), z = f m hm * r} with hS
  have h1 : (1 : R) ∈ Ideal.span S := by
    by_contra h1
    obtain ⟨n₀, hn₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span S)
      (by rwa [Ne, Ideal.eq_top_iff_one])
    exact hfm n₀ hn₀ (hle (Ideal.subset_span ⟨n₀, hn₀, 1, (mul_one _).symm⟩))
  obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  choose mm hmm rr hrr using fun i => (g i).property
  have hmemI : ∀ i (x : R), x * (c i * f (mm i) (hmm i)) ∈ I (mm i) (hmm i) := fun i x => by
    rw [← mul_assoc]; exact Submodule.smul_mem _ _ (hD _ _).f_mem
  let σ : R →ₗ[R] (∀ i, I (mm i) (hmm i)) := LinearMap.pi fun i =>
    (LinearMap.toSpanSingleton R R (c i * f (mm i) (hmm i))).codRestrict _ (hmemI i)
  let θ : (∀ i, I (mm i) (hmm i)) →ₗ[R] R :=
    ∑ i, LinearMap.toSpanSingleton R R (rr i) ∘ₗ (I (mm i) (hmm i)).subtype ∘ₗ LinearMap.proj i
  have hsplit : ∀ x, θ (σ x) = x := by
    intro x
    have hval : θ (σ x) = ∑ i, x * (c i * f (mm i) (hmm i)) * rr i := by
      simp [θ, σ, LinearMap.toSpanSingleton]
    rw [hval]
    calc ∑ i, x * (c i * f (mm i) (hmm i)) * rr i = x * ∑ i, c i • (g i : R) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrr i, smul_eq_mul]; noncomm_ring
      _ = x := by rw [hsum, mul_one]
  have : ∀ i, Module.Injective R (I (mm i) (hmm i)) := fun i => (hD _ _).injective
  exact injective_of_retract (Module.Injective.pi R _) σ θ hsplit

end AbelianCogenerator

variable {R : Type u} [Ring R]

/-- **T_100705** (matching `T_100705/LOG.yaml`, side codes `0:40 ∧ 2:102 ⟹ 2:78`):
*Abelian ∧ left cogenerator ⟹ left PF.* -/
@[dart_ring_theorem]
theorem T_100705 : P_40 R ∧ P_102.{u}.left R → P_78.left R := fun ⟨h40, hcog⟩ =>
  p78_left_iff_injective_and_kasch.2
    ⟨AbelianCogenerator.injective h40 hcog, p81_left_of_p102 hcog⟩

/-- **T_100705, mirror** (`0:40 ∧ 3:102 ⟹ 3:78`). -/
theorem T_100705_right : P_40 R ∧ P_102.{u}.right R → P_78.right R := fun ⟨h40, hcog⟩ =>
  T_100705 (R := Rᵐᵒᵖ) ⟨P_40.symmetric h40, hcog⟩

end DartLean
