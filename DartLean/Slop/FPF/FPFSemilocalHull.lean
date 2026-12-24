module

public import DartLean.Slop.FPF.SemilocalFPF.FreeSummand
public import DartLean.Slop.ChainConditions.ReducedRank
public import DartLean.Slop.FPF.SemilocalFPF.UniformDimension

@[expose] public section

/-! # Free cyclic hull submodules over semilocal left FPF rings

Let `R` be semilocal and left FPF, and let `E` be an injective hull of the left regular
module. Then `R` has finite left uniform dimension (`SemilocalFPF.P_85_left`), and so does `E`,
with the same value, since `R` is essential in `E`.

* `exists_equiv_of_udim_le`: a finitely generated module `M` containing a copy of `R`
  with `udim M ≤ udim R` is isomorphic to `R`. The amplification argument
  (`SemilocalFPF.exists_surjective_of_embedding`) gives a split surjection `M → R`;
  its kernel is a complement of `R` in `M`, which has uniform dimension zero.
* `exists_generator`: for every `x ∈ E`, the span of `ι 1` and `x` is free cyclic. This is
  the hypothesis of `FPFExchangeHull.isCSRing_of_cyclic_hull`, the semilocal sibling of
  `FPFBezoutHull.exists_generator`.

This is the same dimension argument as in `T_102221` (right Ore half), applied to an
arbitrary vector of the hull. No published source is known; the argument is this project's own.
-/

namespace DartLean.FPFSemilocalHull

open Function

universe u

variable {R : Type u} [Ring R]

/-- Over a semilocal left FPF ring of finite left uniform dimension, a finitely generated
module containing a copy of `R` and of uniform dimension at most that of `R` is free cyclic. -/
theorem exists_equiv_of_udim_le {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h24 : P_24 R) (h79 : P_79.left R)
    (hdim : HasFiniteUniformDimension R R)
    (j : R →ₗ[R] M) (hj : Injective j) (hle : udim R M ≤ udim R R) :
    Nonempty (M ≃ₗ[R] R) := by
  obtain ⟨f, hf⟩ := SemilocalFPF.exists_surjective_of_embedding h24 h79 hdim j hj
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let N := LinearMap.ker f
  let e : (R × N) →ₗ[R] M := s.coprod N.subtype
  have he : Injective e := by
    intro a b hab
    have hcomp (v : R × N) : f (e v) = v.1 := by
      change f (s v.1 + (v.2 : M)) = v.1
      rw [map_add, LinearMap.mem_ker.mp v.2.property, add_zero]
      exact LinearMap.congr_fun hs v.1
    have h₁ : a.1 = b.1 := by rw [← hcomp a, hab, hcomp]
    have h₂ : a.2 = b.2 := by
      change s a.1 + (a.2 : M) = s b.1 + (b.2 : M) at hab
      rw [h₁] at hab
      exact Subtype.ext (add_left_cancel hab)
    exact Prod.ext h₁ h₂
  have hdimM : HasFiniteUniformDimension R M :=
    udim_lt_top_iff.mp (hle.trans_lt (udim_lt_top_iff.mpr hdim))
  have hdimN := PIRules.hasFiniteUniformDimension_of_injective N.subtype N.subtype_injective hdimM
  have h := (udim_le_of_injective he).trans hle
  rw [udim_prod hdim hdimN] at h
  have hn := ENat.toNat_le_toNat h (udim_ne_top hdim)
  rw [ENat.toNat_add (udim_ne_top hdim) (udim_ne_top hdimN)] at hn
  have hz : (udim R N).toNat = 0 := by omega
  have hbot : (⊤ : Submodule R N) = ⊥ := udim_eq_zero_iff.mp (by
    rw [udim_eq_toNat hdimN, hz, Nat.cast_zero])
  refine ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_), hf⟩⟩
  intro x hx
  have hzero : (⟨x, hx⟩ : N) ∈ (⊥ : Submodule R N) := hbot ▸ Submodule.mem_top
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hzero))

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- Over a semilocal left FPF ring, the embedded unit and any vector of the injective hull
span a free cyclic submodule. -/
theorem exists_generator {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h24 : P_24 R)
    (h79 : P_79.left R) (x : E) :
    ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v} := by
  have hdim := SemilocalFPF.P_85_left h79 h24
  let M := Submodule.span R ({ι 1, x} : Set E)
  have : Module.Finite R M := Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))
  have hιM (a : R) : ι a ∈ M := Submodule.mem_span_pair.mpr
    ⟨a, 0, by rw [← map_smul, smul_eq_mul, mul_one, zero_smul, add_zero]⟩
  let j := ι.codRestrict M hιM
  have hj : Injective j := fun _ _ h => hι.injective_map (congrArg Subtype.val h)
  have hdimE := FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hdim
    hι.injective_map hι.essential_range
  have heq : udim R E = udim R R := by
    rw [udim_def, ← udimIn_eq_of_isEssentialIn hdimE
      (isEssentialIn_top_iff.mpr hι.essential_range), udimIn_eq_udim_coe]
    exact (udim_congr (LinearEquiv.ofInjective ι hι.injective_map)).symm
  obtain ⟨F⟩ := exists_equiv_of_udim_le h24 h79 hdim j hj
    ((udim_le_of_injective M.subtype_injective).trans heq.le)
  refine ⟨(F.symm 1 : E), fun a ha => ?_, le_antisymm ?_ ?_⟩
  · have h : a • F.symm 1 = 0 := Subtype.ext ha
    simpa using congrArg F h
  · intro m hm
    have hdec : (⟨m, hm⟩ : M) = F ⟨m, hm⟩ • F.symm 1 := by
      rw [← F.symm.map_smul, smul_eq_mul, mul_one, F.symm_apply_apply]
    rw [show m = ((⟨m, hm⟩ : M) : E) from rfl, hdec, Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (F.symm 1).property

end DartLean.FPFSemilocalHull
