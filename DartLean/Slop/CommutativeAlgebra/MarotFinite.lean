module

public import DartLean.Slop.Completion.CohenFiniteSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

/-! # Finiteness over a complete base from finiteness of prime quotients

This file holds the module-theoretic heart of J. Marot, *Sur les anneaux universellement
japonais*, Bull. Soc. Math. France **103** (1975) 103–111, **Proposition 2.1**, (2) ⟹ (1).

* `finite_quotient_of_forall_isPrime`: let `C` be a Noetherian `B`-algebra and `J` an ideal of
  `C`. If `C ⧸ P` is a finite `B`-module for every prime `P ⊇ J`, then so is `C ⧸ J`.  This is
  Noetherian induction on ideals: a maximal counterexample is prime, via the exact sequence
  `0 → C ⧸ (I : a) → C ⧸ I → C ⧸ (I + aC) → 0`.  It replaces Marot's argument through the radical
  of `𝔞 A'` and its minimal primes.
* `finite_of_isPrecomplete_of_forall_isPrime`: let `C` be a Noetherian `B`-algebra, integral over
  `B`, and let `B` be `𝔟`-adically precomplete with `𝔟 ≤ Jac(B)`. If `C ⧸ P` is a finite
  `B`-module for every prime `P ⊇ 𝔟C`, then `C` is a finite `B`-module.  Proof:
  - `C ⧸ 𝔟C` is finite by the previous lemma;
  - `𝔟C ≤ Jac(C)`, since maximal ideals of `C` contract to maximal ideals of `B`, so `C` is
    `𝔟`-adically Hausdorff by Krull's intersection theorem;
  - complete Nakayama (`Module.Finite.of_finite_quotient_smul_top`, Stacks
    [031D](https://stacks.math.columbia.edu/tag/031D)) finishes.

Marot applies this with `C = A'` the integral closure of a complete Noetherian domain `A` in a
finite extension of its fraction field, once `A'` is known to be Noetherian (his Lemma 1.2).
-/

namespace DartLean

universe u

section NoetherianInduction

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

/-- The exact-sequence step: if `C ⧸ (I : a)` and `C ⧸ (I + aC)` are finite `B`-modules, then so
is `C ⧸ I`.  (`0 → C ⧸ (I : a) --(a·)--> C ⧸ I → C ⧸ (I + aC) → 0`.) -/
theorem finite_quotient_of_colon_of_sup (I : Ideal C) (a : C)
    (h1 : Module.Finite B (C ⧸ I.colon {a})) (h2 : Module.Finite B (C ⧸ (I ⊔ Ideal.span {a}))) :
    Module.Finite B (C ⧸ I) := by
  have hle : I ≤ I ⊔ Ideal.span {a} := le_sup_left
  -- the surjection `C ⧸ I → C ⧸ (I + aC)`
  let f : (C ⧸ I) →ₗ[B] C ⧸ (I ⊔ Ideal.span {a}) :=
    (Ideal.Quotient.factorₐ B hle).toLinearMap
  have hf : Function.Surjective f :=
    Ideal.Quotient.factor_surjective hle
  -- multiplication by `a`, `C ⧸ (I : a) → C ⧸ I`
  let μ₀ : C →ₗ[B] C ⧸ I := (Ideal.Quotient.mkₐ B I).toLinearMap ∘ₗ
    (LinearMap.mulLeft B a)
  have hker : ∀ x ∈ (I.colon {a} : Ideal C).restrictScalars B, μ₀ x = 0 := by
    intro x hx
    have hx' : x • a ∈ I := Submodule.mem_colon_singleton.mp hx
    simp only [μ₀, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    simpa [smul_eq_mul, mul_comm] using hx'
  let μ : (C ⧸ (I.colon {a} : Ideal C)) →ₗ[B] C ⧸ I :=
    ((I.colon {a} : Ideal C).restrictScalars B).liftQ μ₀ (fun x hx => by
      rw [LinearMap.mem_ker]; exact hker x hx) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv B (I.colon {a} : Ideal C)).symm.toLinearMap
  have hrange : LinearMap.ker f ≤ LinearMap.range μ := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx : x ∈ I ⊔ Ideal.span {a} := by
      rw [LinearMap.mem_ker] at hz
      change Ideal.Quotient.factor hle (Ideal.Quotient.mk I x) = 0 at hz
      rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    refine ⟨Ideal.Quotient.mk _ c, ?_⟩
    change μ₀ c = _
    simp only [μ₀, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq]
    have : a * c - (i + c * a) = -i := by ring
    rw [this]
    exact I.neg_mem hi
  have hfg : (⊤ : Submodule B (C ⧸ I)).FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_
    · rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
      exact Module.Finite.fg_top
    · rw [top_inf_eq]
      have hfgr : (LinearMap.range μ).FG := by
        rw [LinearMap.range_eq_map]
        exact Module.Finite.fg_top.map μ
      have heq : LinearMap.ker f = LinearMap.range μ := by
        refine le_antisymm hrange ?_
        rintro _ ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.factor hle (μ₀ x) = 0
        simp only [μ₀, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factor_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))
      rw [heq]
      exact hfgr
  exact ⟨hfg⟩

variable [IsNoetherianRing C]

/-- **Finiteness of `C ⧸ J` from finiteness of its prime quotients.**  If `C` is a Noetherian
`B`-algebra and `C ⧸ P` is a finite `B`-module for every prime `P ⊇ J`, then `C ⧸ J` is a finite
`B`-module.  Noetherian induction: a maximal ideal `I ⊇ J` with `C ⧸ I` not finite is prime, by
`finite_quotient_of_colon_of_sup`. -/
theorem finite_quotient_of_forall_isPrime (J : Ideal C)
    (hP : ∀ P : Ideal C, P.IsPrime → J ≤ P → Module.Finite B (C ⧸ P)) :
    Module.Finite B (C ⧸ J) := by
  suffices H : ∀ I : Ideal C, J ≤ I → Module.Finite B (C ⧸ I) from H J le_rfl
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  intro hJI
  by_cases htop : I = ⊤
  · subst htop
    have : Subsingleton (C ⧸ (⊤ : Ideal C)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.Finite.of_finite
  by_cases hprime : I.IsPrime
  · exact hP I hprime hJI
  -- `I` is not prime: find `a, b ∉ I` with `a * b ∈ I`
  have : ∃ a b : C, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hprime ⟨htop, fun {a b} hab => by
      by_contra h
      push Not at h
      exact h.2 (hcon a b hab h.1)⟩
  obtain ⟨a, b, hab, ha, hb⟩ := this
  refine finite_quotient_of_colon_of_sup I a ?_ ?_
  · refine ih _ ?_ (hJI.trans ?_)
    · refine lt_of_le_of_ne (fun x hx => ?_) fun h => hb ?_
      · exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_right a hx)
      · rw [h]; exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact hab)
    · intro x hx
      exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_right a hx)
  · refine ih _ ?_ (hJI.trans le_sup_left)
    refine lt_of_le_of_ne le_sup_left fun h => ha ?_
    rw [h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)

end NoetherianInduction

section Complete

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

/-- If `C` is integral over `B`, then `𝔟 ≤ Jac(B)` implies `𝔟 C ≤ Jac(C)`: every maximal ideal of
`C` contracts to a maximal ideal of `B`. -/
theorem map_le_jacobson_of_isIntegral [Algebra.IsIntegral B C] (𝔟 : Ideal B)
    (h : 𝔟 ≤ (⊥ : Ideal B).jacobson) : 𝔟.map (algebraMap B C) ≤ (⊥ : Ideal C).jacobson := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.jacobson, Submodule.mem_sInf]
  rintro M ⟨-, hM⟩
  have hc : (Ideal.comap (algebraMap B C) M).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap B C)
      (fun y => Algebra.IsIntegral.isIntegral y) M
  have := h hx
  rw [Ideal.jacobson, Submodule.mem_sInf] at this
  exact this _ ⟨bot_le, hc⟩

/-- **Marot's Proposition 2.1, (2) ⟹ (1), in module form.**  Let `B` be `𝔟`-adically precomplete
with `𝔟 ≤ Jac(B)`, and let `C` be a Noetherian `B`-algebra which is integral over `B`.  If
`C ⧸ P` is a finite `B`-module for every prime `P ⊇ 𝔟 C`, then `C` is a finite `B`-module. -/
theorem finite_of_isPrecomplete_of_forall_isPrime [IsNoetherianRing C] [Algebra.IsIntegral B C]
    (𝔟 : Ideal B) [IsPrecomplete 𝔟 B] (hjac : 𝔟 ≤ (⊥ : Ideal B).jacobson)
    (hP : ∀ P : Ideal C, P.IsPrime → 𝔟.map (algebraMap B C) ≤ P → Module.Finite B (C ⧸ P)) :
    Module.Finite B C := by
  have hJ : Module.Finite B (C ⧸ 𝔟.map (algebraMap B C)) :=
    finite_quotient_of_forall_isPrime _ hP
  -- `C` is `𝔟`-adically Hausdorff, by Krull's intersection theorem in `C`
  have hhausC : IsHausdorff (𝔟.map (algebraMap B C)) C :=
    IsHausdorff.of_le_jacobson _ C ((map_le_jacobson_of_isIntegral 𝔟 hjac).trans Ideal.jacobson_bot.le)
  have : IsHausdorff 𝔟 C := IsHausdorff.map_algebraMap_iff.mp hhausC
  have heq : (𝔟 • ⊤ : Submodule B C) = (𝔟.map (algebraMap B C)).restrictScalars B :=
    Ideal.smul_top_eq_map 𝔟
  have hfinquot : Module.Finite B (C ⧸ (𝔟 • ⊤ : Submodule B C)) := by
    rw [heq]
    exact Module.Finite.equiv
      (Submodule.Quotient.restrictScalarsEquiv B (𝔟.map (algebraMap B C))).symm
  exact Module.Finite.of_finite_quotient_smul_top 𝔟 C

end Complete

end DartLean
