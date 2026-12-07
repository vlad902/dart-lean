module

public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_100630
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # Local left FPF non-domains with right ACCP

In a local left FPF ring the left regular module is uniform. By Page's theorem
on finitely generated essential extensions of semiperfect FPF rings, the
singular part of the injective hull lies in the ring. Right multiplication by
an element with zero left annihilator then gives an automorphism of the hull
and is surjective on this singular part. If the element were a nonunit, a
nonzero singular element and its successive preimages would give a strictly
ascending chain of principal right ideals. Thus the ring is left co-Hopfian,
hence left self-injective.

The ingredient about singular elements is the local case of Faticoni's
*Semi-perfect FPF rings and applications*, Lemma 2.1(a).
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem uniform_top_of_local_fpf [IsLocalRing R] (hf : P_79.{u}.left R) :
    IsUniformSubmodule (⊤ : Submodule R R) := by
  obtain ⟨n, e, he, hl, hu⟩ := PageFPF.exists_decomposition (T_96 ‹IsLocalRing R›) hf
  have hn : Nonempty (Fin n) := by
    by_contra h
    let : IsEmpty (Fin n) := not_nonempty_iff.mp h
    exact (zero_ne_one : (0 : R) ≠ 1) (by simpa using he.complete)
  obtain ⟨i⟩ := hn
  have h1 := ((hl i).isIdempotentElem.eq_zero_or_eq_one_of_isLocalRing).resolve_left (hl i).ne_zero
  simpa only [h1, Ideal.span_singleton_one] using hu i

private theorem singular_hull_le_range [IsLocalRing R] (hf : P_79.{u}.left R)
    {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
    (hι : IsInjectiveHull ι) : singularSubmodule R E ≤ LinearMap.range ι := by
  intro q hq
  let N := LinearMap.range ι ⊔ Submodule.span R {q}
  have hN : N.FG := by
    dsimp only [N]
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top.map ι).sup (Submodule.fg_span_singleton q)
  obtain ⟨d, hd, heq, hreg⟩ := PageFPF.exists_eq_span_singleton
    (T_96 ‹IsLocalRing R›) hf hι.injective_map hι.essential_range hN le_sup_left
  obtain ⟨z, ⟨r, rfl⟩, w, hw, hsum⟩ := Submodule.mem_sup.mp hd
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hrange : ι r ∈ Submodule.span R {d} :=
    heq ▸ Submodule.mem_sup_left ⟨r, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hrange
  have hsing : s • q ∈ singularSubmodule R E := (singularSubmodule R E).smul_mem s hq
  have hsing' : (1 - a) • d ∈ singularSubmodule R E := by
    rwa [sub_smul, one_smul, ha, ← hsum, add_sub_cancel_left]
  have hnu : ¬ IsUnit (1 - a) := by
    intro h
    have hbot : elemAnnihilator R ((1 - a) • d) = ⊥ := by
      refine le_bot_iff.mp fun t ht => (Submodule.mem_bot R).mpr ?_
      have hzero : (t * (1 - a)) • d = 0 := by
        simpa only [mem_elemAnnihilator, smul_smul] using ht
      exact h.mul_right_cancel (by rw [hreg _ hzero, zero_mul])
    have hess := mem_singularSubmodule.mp hsing'
    rw [hbot] at hess
    exact hess ⊤ top_ne_bot (bot_inf_eq _)
  have hau : IsUnit a := (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show a + (1 - a) = 1 by abel)).resolve_right hnu
  obtain ⟨v, hv⟩ := hau
  have hd' : d ∈ LinearMap.range ι := by
    have hmem : (↑v⁻¹ : R) • ι r ∈ LinearMap.range ι :=
      (LinearMap.range ι).smul_mem _ ⟨r, rfl⟩
    rwa [← ha, ← hv, smul_smul, Units.inv_mul, one_smul] at hmem
  exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd'))
    (heq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q) : q ∈ N))

private theorem singular_divides [IsLocalRing R] (hf : P_79.{u}.left R)
    (hu : IsUniformSubmodule (⊤ : Submodule R R))
    (d : R) (hd : ∀ x : R, x * d = 0 → x = 0) :
    ∀ z ∈ singularSubmodule R R, ∃ w ∈ singularSubmodule R R, w * d = z := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let g := LinearMap.mulRight R d
  have hg : Function.Injective g := (LinearMap.ker_eq_bot).mp <| by
    rw [LinearMap.ker_eq_bot']
    exact hd
  have hge : IsEssentialIn (LinearMap.range g) (⊤ : Submodule R R) :=
    hu.isEssentialIn le_top ((LinearMap.range_eq_map g ▸ (map_ne_bot_iff hg)).mpr hu.ne_bot)
  have hge' : IsEssentialIn (LinearMap.range (ι ∘ₗ g)) (LinearMap.range ι) := by
    rw [LinearMap.range_comp, LinearMap.range_eq_map ι]
    exact hge.map hι.injective_map
  have hj : IsInjectiveHull (ι ∘ₗ g) :=
    ⟨hι.injective_map.comp hg, hι.injective_module,
      isEssentialIn_top_iff.mp (hge'.trans (isEssentialIn_top_iff.mpr hι.essential_range))⟩
  obtain ⟨e, he⟩ := hι.linearEquiv hj
  intro z hz
  have hmem : e.symm (ι z) ∈ singularSubmodule R E := by
    rw [mem_singularSubmodule] at hz ⊢
    apply hz.mono
    intro x hx
    simp only [mem_elemAnnihilator] at hx ⊢
    rw [← map_smul, ← map_smul, hx, map_zero, map_zero]
  obtain ⟨w, hw⟩ := singular_hull_le_range hf hι hmem
  refine ⟨w, ?_, ?_⟩
  · rw [← hw, mem_singularSubmodule] at hmem
    apply hmem.mono
    intro x hx
    exact hι.injective_map (by simpa only [mem_elemAnnihilator, map_smul, map_zero] using hx)
  · apply hι.injective_map
    have h := congrArg e hw
    simpa only [g, he, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearEquiv.apply_symm_apply] using h

private theorem cohopfian_of_local_fpf [IsLocalRing R] (hf : P_79.{u}.left R)
    (hnd : ¬ P_8 R) (ha : P_88.right R) : P_83.left R := by
  have hu := uniform_top_of_local_fpf hf
  have hz : ∃ z ∈ singularSubmodule R R, z ≠ 0 := by
    have hn : ¬ NoZeroDivisors R := by
      intro h
      apply hnd
      change IsDomain R
      rw [isDomain_iff_noZeroDivisors_and_nontrivial]
      exact ⟨h, inferInstance⟩
    by_contra! h
    refine hn ⟨fun {x y} hxy => or_iff_not_imp_left.mpr fun hx => h y ?_⟩
    rw [mem_singularSubmodule]
    exact isEssentialIn_top_iff.mp (hu.isEssentialIn le_top fun hbot =>
      hx ((Submodule.mem_bot R).mp (hbot ▸ (show x ∈ elemAnnihilator R y from hxy))))
  intro d hd
  by_contra hnu
  have hJ := IsLocalRing.mem_jacobson_of_not_isUnit hnu
  obtain ⟨z₀, hz₀, hz₀ne⟩ := hz
  obtain ⟨z, ⟨hz, hzne⟩, hmax⟩ := BezoutACCP.exists_max_right ha
    (fun z => z ∈ singularSubmodule R R ∧ z ≠ 0) ⟨hz₀, hz₀ne⟩
  obtain ⟨w, hw, hwd⟩ := singular_divides hf hu d hd z hz
  have hwne : w ≠ 0 := fun h => hzne (by rw [← hwd, h, zero_mul])
  obtain ⟨r, hr⟩ := hmax w ⟨hw, hwne⟩ ⟨d, hwd.symm⟩
  have hdiff : w * (1 - d * r) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hwd, ← hr, sub_self]
  exact hwne ((TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
    ((Ring.jacobson R).mul_mem_right _ hJ)).mul_right_cancel (by simpa using hdiff))

/-- A local left FPF non-domain with right ACCP is left self-injective and left co-Hopfian. -/
@[dart_ring_theorem]
theorem T_101694 : P_23 R ∧ ¬ P_8 R ∧ P_79.{u}.left R ∧ P_88.right R →
    P_80.left R ∧ P_83.left R := by
  rintro ⟨hl, hd, hf, ha⟩
  have : IsLocalRing R := hl
  have h83 := cohopfian_of_local_fpf hf hd ha
  exact ⟨T_100630_left ⟨hf, InjectivityRules.P_85_left_of_semiperfect_fpf (T_96 hl) hf, h83⟩,
    h83⟩

/-- The opposite-ring form. -/
theorem T_101694_mirror : P_23 R ∧ ¬ P_8 R ∧ P_79.{u}.right R ∧ P_88.left R →
    P_80.right R ∧ P_83.right R := by
  rintro ⟨hl, hd, hf, ha⟩
  exact T_101694 (R := Rᵐᵒᵖ)
    ⟨P_23.symmetric hl, fun h => hd ((P_8.symmetric_iff R).mpr h), hf,
      (RingProperty.left_iff_right_op R).mp ha⟩

end DartLean
