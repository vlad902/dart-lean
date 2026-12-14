module

public import DartLean.Slop.FPF.FPFHullDimension
public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

/-! # Right FPF and right Kasch imply right duality

The socle is finite semisimple. A simple quotient of a suitable submodule containing
the socle detects an element outside the given ideal. Use the graphs of its maps into
the corresponding isotypic component to form a faithful finite quotient. The generator
trace forces at least one of the resulting maps to separate the element from the ideal.

The argument is an original proof. The published results checked on semiperfect FPF rings
and on dual rings did not give this implication.
-/

open LinearMap Submodule

namespace DartLean

universe u

variable {R : Type u} [Ring R]

private theorem simple_quotient_of_generator {M : Type u} [AddCommGroup M] [Module R M]
    {x : M} (hx : x ≠ 0) (hgen : R ∙ x = ⊤) :
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
      IsSimpleModule R S ∧ ∃ g : M →ₗ[R] S, g x ≠ 0 := by
  have : Nontrivial M := nontrivial_of_ne x 0 hx
  have : Module.Finite R M := ⟨hgen ▸ fg_span_singleton x⟩
  obtain ⟨m, hm, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  refine ⟨M ⧸ m, inferInstance, inferInstance, isSimpleModule_iff_isCoatom.mpr hm, m.mkQ, ?_⟩
  intro h
  apply hm.ne_top (top_unique _)
  rw [← hgen, Submodule.span_le, Set.singleton_subset_iff]
  exact (Quotient.mk_eq_zero m).mp h

private theorem simple_quotient_of_semisimple {M : Type u} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] {x : M} (hx : x ≠ 0) :
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
      IsSimpleModule R S ∧ ∃ g : M →ₗ[R] S, g x ≠ 0 := by
  let P := R ∙ x
  let z : P := ⟨x, mem_span_singleton_self x⟩
  have hz : z ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hgen : R ∙ z = ⊤ := by
    rw [span_singleton_eq_top_iff]
    intro y
    obtain ⟨r, hr⟩ := mem_span_singleton.mp y.property
    exact ⟨r, Subtype.ext hr⟩
  obtain ⟨S, _, _, hS, g, hg⟩ := simple_quotient_of_generator hz hgen
  obtain ⟨Q, hQ⟩ := exists_isCompl P
  exact ⟨S, inferInstance, inferInstance, hS, g ∘ₗ P.projectionOnto Q hQ,
    by rwa [comp_apply, projectionOnto_apply_of_mem_left hQ z.property]⟩

private theorem simple_detection (B : Ideal R) {x : R} (hx : x ∉ B) :
    ∃ (Y : Ideal R) (hxY : x ∈ Y) (_ : B ⊔ Ring.socle R ≤ Y)
      (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
        IsSimpleModule R S ∧ ∃ g : Y →ₗ[R] S,
          g ⟨x, hxY⟩ ≠ 0 ∧ ∀ (b : Y), (b : R) ∈ B → g b = 0 := by
  -- Use the semisimple image of the socle when it contains the class of x.
  by_cases hxH : x ∈ B ⊔ Ring.socle R
  · let Y := B ⊔ Ring.socle R
    let π : Y →ₗ[R] R ⧸ B := B.mkQ ∘ₗ Y.subtype
    let p : Y →ₗ[R] π.range := π.rangeRestrict
    have hr : π.range = Submodule.map B.mkQ (Ring.socle R) := by
      rw [show π = B.mkQ ∘ₗ Y.subtype from rfl, range_comp, range_subtype,
        show Y = B ⊔ Ring.socle R from rfl, Submodule.map_sup, mkQ_map_self, bot_sup_eq]
    have : IsSemisimpleModule R π.range := by
      rw [hr, ← (Ring.socle R).range_subtype, ← range_comp]
      exact IsSemisimpleModule.range _
    have hp : p ⟨x, hxH⟩ ≠ 0 := fun h => hx ((Quotient.mk_eq_zero B).mp (congrArg Subtype.val h))
    obtain ⟨S, _, _, hS, g, hg⟩ := simple_quotient_of_semisimple (R := R) hp
    refine ⟨Y, hxH, le_rfl, S, inferInstance, inferInstance, hS, g ∘ₗ p, hg, ?_⟩
    intro b hb
    have hpb : p b = 0 := Subtype.ext ((Quotient.mk_eq_zero B).mpr hb)
    simp [hpb]
  · -- Otherwise x generates a nonzero cyclic module modulo the socle and B.
    let H := B ⊔ Ring.socle R
    let Y := H ⊔ R ∙ x
    have hxY : x ∈ Y := Submodule.mem_sup_right (mem_span_singleton_self x)
    let π : Y →ₗ[R] R ⧸ H := H.mkQ ∘ₗ Y.subtype
    let p : Y →ₗ[R] π.range := π.rangeRestrict
    let z := p ⟨x, hxY⟩
    have hz : z ≠ 0 := fun h => hxH ((Quotient.mk_eq_zero H).mp (congrArg Subtype.val h))
    have hgen : R ∙ z = ⊤ := by
      rw [span_singleton_eq_top_iff]
      intro y
      obtain ⟨v, hv⟩ := y.property
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp v.property
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hb
      refine ⟨r, Subtype.ext ?_⟩
      change r • H.mkQ x = y.val
      rw [← hv, show π v = H.mkQ v.val from rfl, ← hab, map_add,
        show H.mkQ a = 0 from (Quotient.mk_eq_zero H).mpr ha, zero_add, map_smul]
    obtain ⟨S, _, _, hS, g, hg⟩ := simple_quotient_of_generator hz hgen
    refine ⟨Y, hxY, le_sup_left, S, inferInstance, inferInstance, hS, g ∘ₗ p, hg, ?_⟩
    intro b hb
    have hpb : p b = 0 := Subtype.ext ((Quotient.mk_eq_zero H).mpr (Submodule.mem_sup_left hb))
    simp [hpb]

private theorem separates_left_ideals (hfpf : P_79.left R) (hK : P_81.left R)
    (B : Ideal R) {x : R} (hx : x ∉ B) :
    ∃ a : R, (∀ b ∈ B, b * a = 0) ∧ x * a ≠ 0 := by
  classical
  obtain ⟨Y, hxY, hY, S, _, _, hS, g, hg, hgB⟩ := simple_detection B hx
  have : IsSimpleModule R S := hS
  let C := isotypicComponent R R S
  have hCH : C ≤ Ring.socle R := by
    refine sSup_le fun A ⟨e⟩ => ?_
    have : IsSimpleModule R A := IsSimpleModule.congr e
    rw [socle_eq_sSup_atoms]
    exact le_sSup (isSimpleModule_iff_isAtom.mp inferInstance)
  obtain ⟨t, ht, hsup⟩ := SPFPF.exists_finset_atoms_sup_eq_socle
    (FPFHullDimension.P_85_left_of_P_81_left hfpf hK)
  have hfg : (Ring.socle R).FG := by
    rw [← hsup]
    apply Submodule.fg_finset_sup
    intro A hA
    have : IsSimpleModule R A := isSimpleModule_iff_isAtom.mpr (ht A hA)
    change A.FG
    exact Module.Finite.iff_fg.mp inferInstance
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr hfg
  have : IsNoetherian R (Ring.socle R) := inferInstance
  have : Module.Finite R C := by
    let j : C →ₗ[R] Ring.socle R := Submodule.inclusion hCH
    have : IsNoetherian R C := isNoetherian_of_injective j (Submodule.inclusion_injective hCH)
    infer_instance
  obtain ⟨n, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent R R S).linearEquiv_fun
  let u : Fin n → S →ₗ[R] R := fun i =>
    C.subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single R (fun _ => S) i
  -- The right annihilator of the isotypic component is a proper left ideal.
  let D : Ideal R :=
    { carrier := {a | ∀ c ∈ C, c * a = 0}
      zero_mem' := fun c _ => mul_zero c
      add_mem' := fun ha hb c hc => by rw [mul_add, ha c hc, hb c hc, add_zero]
      smul_mem' := fun r a ha c hc => by
        rw [smul_eq_mul, ← mul_assoc]
        exact ha (c * r) (Submodule.IsFullyInvariant.isotypicComponent R R S
          (LinearMap.toSpanSingleton R R r) hc) }
  have hD : (1 : R) ∉ D := by
    obtain ⟨A, _, ⟨iso⟩⟩ := hK S hS
    have hAC : A ≤ C := le_sSup ⟨iso.symm⟩
    intro h
    have hm := (show ∀ c ∈ C, c * 1 = 0 from h) (iso (g ⟨x, hxY⟩))
      (hAC (iso (g ⟨x, hxY⟩)).property)
    rw [mul_one] at hm
    exact hg (iso.injective (Subtype.ext (by simpa using hm)))
  -- Impose one graph relation on each copy of Y, with a shared last coordinate.
  let v : (Fin n → Y) →ₗ[R] (Fin n → R) :=
    LinearMap.pi fun i => Y.subtype ∘ₗ LinearMap.proj i
  let q : (Fin n → Y) →ₗ[R] R :=
    ∑ i, u i ∘ₗ g ∘ₗ LinearMap.proj i
  let L := LinearMap.range (v.prod (-q))
  let U := ((Fin n → R) × R) ⧸ L
  let π : ((Fin n → R) × R) →ₗ[R] U := L.mkQ
  let j : R →ₗ[R] U := π ∘ₗ LinearMap.inr R (Fin n → R) R
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨f, hf⟩ := (Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp ha)
    have hv : f = 0 := by
      funext i
      apply Subtype.ext
      change (f i : R) = 0
      exact congrFun (congrArg Prod.fst hf) i
    simpa [hv, v, q] using (congrArg Prod.snd hf).symm
  have : FaithfulSMul R U := ⟨fun h => hj (by
    simpa only [← map_smul, smul_eq_mul, mul_one] using h (j 1))⟩
  have : Module.Finite R U := inferInstance
  by_contra! hsep
  have htrace (h : U →ₗ[R] R) : ∀ w, h w ∈ D := by
    let a : Fin n → R →ₗ[R] R := fun i =>
      h ∘ₗ π ∘ₗ LinearMap.inl R (Fin n → R) R ∘ₗ LinearMap.single R (fun _ => R) i
    let b := h (j 1)
    have hb (r : R) : h (j r) = r * b := by
      conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, smul_eq_mul]
    have ha (i : Fin n) (r : R) : a i r = r * a i 1 := by
      conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, smul_eq_mul]
    have hrel (i : Fin n) (y : Y) : a i y = u i (g y) * b := by
      rw [← hb]
      apply congrArg h
      change π (Pi.single i (y : R), 0) = π (0, u i (g y))
      rw [← sub_eq_zero, ← map_sub]
      apply (Quotient.mk_eq_zero L).mpr
      refine ⟨Pi.single i y, ?_⟩
      have hv : v (Pi.single i y) = Pi.single i (y : R) := by
        ext k
        by_cases hk : k = i
        · subst k; simp [v, LinearMap.pi_apply]
        · simp [v, LinearMap.pi_apply, Pi.single_eq_of_ne hk]
      have hq : q (Pi.single i y) = u i (g y) := by
        simp only [q, LinearMap.sum_apply, comp_apply, LinearMap.proj_apply]
        exact Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
          (fun hk => (hk (Finset.mem_univ _)).elim) |>.trans (by simp)
      change (v (Pi.single i y), -q (Pi.single i y)) =
        (Pi.single i (y : R), 0) - (0, u i (g y))
      rw [hv, hq]
      simp
    -- A nonzero restriction of right multiplication by b to a copy of S detects g(x).
    have hu (i : Fin n) (s : S) : u i s * b = 0 := by
      let f := LinearMap.toSpanSingleton R R b ∘ₗ u i
      suffices f = 0 by exact LinearMap.congr_fun this s
      refine f.injective_or_eq_zero.resolve_left fun hinj => hg (hinj ?_)
      change u i (g ⟨x, hxY⟩) * b = f 0
      rw [map_zero, ← hrel, ha]
      exact hsep _ (fun y hy => by rw [← ha, hrel i ⟨y, hY (Submodule.mem_sup_left hy)⟩,
        hgB _ hy, map_zero, zero_mul])
    have hbD : b ∈ D := by
      intro c hc
      let z : Fin n → S := e ⟨c, hc⟩
      have he : c = ∑ i, u i (z i) := by
        simp only [u, comp_apply]
        have hzsum := Finset.univ_sum_single z
        rw [← map_sum, ← map_sum]
        simp_rw [LinearMap.single_apply]
        rw [hzsum]
        exact (congrArg Subtype.val (e.symm_apply_apply ⟨c, hc⟩)).symm
      rw [he, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => hu i _
    have haD (i : Fin n) : a i 1 ∈ D := fun c hc => by
      rw [← ha, hrel i ⟨c, hY (Submodule.mem_sup_right (hCH hc))⟩]
      exact hu i _
    intro w
    obtain ⟨⟨f, r⟩, rfl⟩ := L.mkQ_surjective w
    have hsplit : ((f, r) : (Fin n → R) × R) =
        (∑ i, LinearMap.inl R (Fin n → R) R (Pi.single i (f i))) +
          LinearMap.inr R (Fin n → R) R r := by
      rw [← map_sum, ← (Finset.univ_sum_single f).symm]
      simp
    change h (π (f, r)) ∈ D
    rw [hsplit, map_add, map_add, map_sum, map_sum]
    exact D.add_mem (D.sum_mem fun i _ => by
      change a i (f i) ∈ D
      rw [ha]
      exact D.mul_mem_left _ (haD i)) (by
      change h (j r) ∈ D
      rw [hb]
      exact D.mul_mem_left _ hbD)
  exact hD (FPFKasch.one_mem_of_trace hfpf D htrace)

private theorem dual_left_of_fpf_kasch (hfpf : P_79.left R) (hK : P_81.left R) : P_91.left R := by
  intro B
  ext x
  constructor
  · intro hx
    by_contra hxB
    obtain ⟨a, haB, hxa⟩ := separates_left_ideals hfpf hK B hxB
    exact hxa (hx a haB)
  · exact fun hx y hy => hy x hx

@[dart_ring_theorem]
theorem T_102206 : P_79.right R ∧ P_81.right R → P_91.right R :=
  fun ⟨hfpf, hK⟩ => dual_left_of_fpf_kasch (R := Rᵐᵒᵖ) hfpf hK

/-- The left-handed form of the FPF–Kasch duality rule. -/
theorem T_102206_left : P_79.left R ∧ P_81.left R → P_91.left R :=
  fun ⟨hfpf, hK⟩ => dual_left_of_fpf_kasch hfpf hK

end DartLean
