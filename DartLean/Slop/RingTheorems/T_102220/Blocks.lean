module

public import DartLean.Slop.RingTheorems.T_101533
public import DartLean.Slop.RingTheorems.T_101161
public import DartLean.Slop.RingProperties.P_39.Meta
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.Regular.ContinuousRegularUnitRegular
public import DartLean.Slop.Socle.VRingSimpleInjective
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Simple radical quotients of the directly irreducible Johns blocks -/

namespace DartLean.T102220

universe u

variable {R : Type u} [Ring R]

private theorem baer_of_cyclic_radical_zero {R : Type u} [Ring R]
    (h : ∀ I : Ideal R, sInf {N : Submodule R (R ⧸ I) | IsCoatom N} = ⊥)
    {Q : Type*} [AddCommGroup Q] [Module R Q] [IsSimpleModule R Q] : Module.Baer R Q := by
  intro I g
  by_cases hg : g = 0
  · exact ⟨0, fun x hx => by simp [hg]⟩
  obtain ⟨y, hy⟩ : ∃ y : I, g y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (LinearMap.ext hcon)
  have hgs : Function.Surjective g := LinearMap.surjective_of_ne_zero hg
  set K : Submodule R I := LinearMap.ker g with hK
  set K' : Submodule R R := K.map I.subtype with hK'
  have hyK' : (Submodule.Quotient.mk (y : R) : R ⧸ K') ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, hK', Submodule.mem_map]
    rintro ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    subst this
    exact hy hz
  have hrad := h K'
  obtain ⟨L', hL', hyL'⟩ : ∃ L' : Submodule R (R ⧸ K'), IsCoatom L' ∧
      (Submodule.Quotient.mk (y : R) : R ⧸ K') ∉ L' := by
    by_contra hcon
    push Not at hcon
    apply hyK'
    have hmem : (Submodule.Quotient.mk (y : R) : R ⧸ K') ∈ sInf {N : Submodule R (R ⧸ K') |
        IsCoatom N} := Submodule.mem_sInf.mpr fun N hN => hcon N hN
    rw [hrad] at hmem
    exact (Submodule.mem_bot R).mp hmem
  have : IsSimpleModule R ((R ⧸ K') ⧸ L') := isSimpleModule_iff_isCoatom.mpr hL'
  set φ : R →ₗ[R] (R ⧸ K') ⧸ L' := L'.mkQ ∘ₗ K'.mkQ with hφ
  set φI : I →ₗ[R] (R ⧸ K') ⧸ L' := φ ∘ₗ I.subtype with hφI
  have hφIy : φI y ≠ 0 := by
    simp only [hφI, hφ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hyL'
  have hφI0 : φI ≠ 0 := fun h0 => hφIy (by rw [h0]; rfl)
  have hφIs : Function.Surjective φI := LinearMap.surjective_of_ne_zero hφI0
  have hKle : K ≤ LinearMap.ker φI := by
    intro z hz
    simp only [LinearMap.mem_ker, hφI, hφ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply]
    have : (Submodule.Quotient.mk (z : R) : R ⧸ K') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hz)
    rw [this]
    rfl
  have hKc : IsCoatom K := LinearMap.isCoatom_ker_of_surjective hgs
  have hle : LinearMap.ker φI ≤ LinearMap.ker g := by
    rcases hKc.le_iff.mp hKle with htop | heq
    · exact absurd (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker φI))
        hφIy
    · exact heq.le
  set ψ : ((R ⧸ K') ⧸ L') →ₗ[R] Q :=
    (LinearMap.ker φI).liftQ g hle ∘ₗ (φI.quotKerEquivOfSurjective hφIs).symm.toLinearMap
    with hψ
  refine ⟨ψ ∘ₗ φ, fun x hx => ?_⟩
  have hx' : φ x = φI ⟨x, hx⟩ := rfl
  rw [LinearMap.comp_apply, hx', hψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

private theorem exists_coatom_avoiding_of_semisimple {M : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] {x : M} (hx : x ≠ 0) :
    ∃ K : Submodule R M, IsCoatom K ∧ x ∉ K := by
  obtain ⟨K, hK⟩ := exists_isCompl (Submodule.span R {x})
  have hxK : x ∉ K := fun h =>
    hx ((Submodule.disjoint_def.mp hK.disjoint) x (Submodule.mem_span_singleton_self x) h)
  obtain ⟨L, hL, hKL⟩ := (eq_top_or_exists_le_coatom K).resolve_left (fun h => hxK (h ▸ Submodule.mem_top))
  have hLx : x ∉ L := fun h => hL.ne_top (top_le_iff.mp (by
    rw [← hK.sup_eq_top]
    exact sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr h) hKL))
  exact ⟨L, hL, hLx⟩

private theorem cyclic_radical_zero [IsNoetherianRing R] (hd : IsLeftDualRing R)
    (I : Ideal (R ⧸ Ring.jacobson R)) :
    sInf {N : Submodule (R ⧸ Ring.jacobson R) ((R ⧸ Ring.jacobson R) ⧸ I) |
      IsCoatom N} = ⊥ := by
  let A := R ⧸ Ring.jacobson R
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hp : Function.Surjective π := Ideal.Quotient.mk_surjective
  let I' := I.comap π
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := I.mkQ_surjective x
  obtain ⟨r, rfl⟩ := hp a
  by_contra hn
  have hr : r ∉ I' := fun h => hn ((Submodule.Quotient.mk_eq_zero I).mpr h)
  obtain ⟨y, hy, hry⟩ : ∃ y : R, (∀ a ∈ I', a * y = 0) ∧ r * y ≠ 0 := by
    by_contra! h
    exact hr (IsLeftDualRing.mem_of_forall hd I' h)
  let S := Ring.socle R
  have hSy : y ∈ S := by
    change y ∈ Ring.socle R
    rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd]
    exact fun j hj => hy j (show π j ∈ I from
      (Ideal.Quotient.eq_zero_iff_mem.mpr hj).symm ▸ I.zero_mem)
  let g : R →ₗ[R] S := (LinearMap.mulRight R y).codRestrict S
    (fun r => S.smul_mem r hSy)
  have hgr : g r ≠ 0 := fun h => hry (congrArg Subtype.val h)
  obtain ⟨K, hK, hrK⟩ := exists_coatom_avoiding_of_semisimple (R := R) hgr
  let : IsSimpleModule R (S ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  let φ := K.mkQ ∘ₗ g
  have hφr : φ r ≠ 0 := fun h => hrK ((Submodule.Quotient.mk_eq_zero K).mp h)
  let M : Ideal R := LinearMap.ker φ
  have hM : IsCoatom M := LinearMap.isCoatom_ker_of_surjective
    (LinearMap.surjective_of_ne_zero (show φ ≠ 0 from fun h => hφr (by rw [h]; rfl)))
  have hIM : I' ≤ M := fun a ha => by
    have hg : g a = 0 := Subtype.ext (hy a ha)
    change K.mkQ (g a) = 0
    rw [hg, map_zero]
  let N := M.map π
  have hrec : N.comap π = M := by
    rw [Ideal.comap_map_of_surjective π hp, sup_eq_left.mpr]
    intro x hx
    exact hIM (show π x ∈ I from (show π x = 0 from hx).symm ▸ I.zero_mem)
  have hnN : π r ∉ N := fun h => hφr (show r ∈ M from hrec ▸ (show r ∈ N.comap π from h))
  have hNtop : N ≠ ⊤ := fun h => hnN (h ▸ Submodule.mem_top)
  have hN : IsCoatom N := Ideal.isMaximal_def.mp
    ((Ideal.map_eq_top_or_isMaximal_of_surjective π hp (Ideal.isMaximal_def.mpr hM)).resolve_left
      hNtop)
  have hIN : I ≤ N := by
    rw [← Ideal.map_comap_of_surjective π hp I]
    exact Ideal.map_mono hIM
  let Q := Submodule.comapMkQRelIso I
  have hc : IsCoatom (⟨N, hIN⟩ : Set.Ici I) := by
    refine ⟨fun h => hN.ne_top (congrArg Subtype.val h), ?_⟩
    intro b hb
    exact Subtype.ext (hN.2 b.val hb)
  have hc' : IsCoatom (Q.symm ⟨N, hIN⟩) := (Q.symm.isCoatom_iff _).mpr hc
  have hm := Submodule.mem_sInf.mp hx _ hc'
  have he : (Q (Q.symm ⟨N, hIN⟩)).val = N := congrArg Subtype.val (Q.apply_symm_apply ⟨N, hIN⟩)
  exact hnN (he ▸ (show π r ∈ (Q (Q.symm ⟨N, hIN⟩)).val from hm))

/-- The radical quotient of a left Johns ring is a left V ring. -/
theorem radical_quotient_v [IsNoetherianRing R] (hd : IsLeftDualRing R) :
    P_75.left (R ⧸ Ring.jacobson R) := by
  intro M _ _
  exact sInf_coatoms_eq_bot_of_baer_quotient
    (fun J hJ => by
      let : IsSimpleModule (R ⧸ Ring.jacobson R) ((R ⧸ Ring.jacobson R) ⧸ J) :=
        isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
      exact baer_of_cyclic_radical_zero (cyclic_radical_zero hd)) M


private theorem radical_quotient_directly_irreducible [IsPrincipalIdealRing R]
    (hd : IsLeftDualRing R) (hdi : P_38 R) : P_38 (R ⧸ Ring.jacobson R) := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hp : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ := isNilpotent_jacobson_of_johns hd
  have hnil (a : R) (ha : a ∈ RingHom.ker π) : IsNilpotent a := by
    refine ⟨n, (Submodule.mem_bot R).mp ?_⟩
    rw [← Ideal.zero_eq_bot, ← hn]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp ha) _
  intro e he hec
  obtain ⟨f, hf, rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hnil e (hp e) he
  rcases hdi f hf (T101533.central_lift hf hec) with rfl | rfl
  · exact Or.inl (map_zero π)
  · exact Or.inr (map_one π)

/-- Directly irreducible nonzero left principal left dual rings have simple radical quotient. -/
theorem radical_quotient_simple [Nontrivial R] [IsPrincipalIdealRing R]
    (hd : IsLeftDualRing R) (hdi : P_38 R) : IsSimpleRing (R ⧸ Ring.jacobson R) := by
  let A := R ⧸ Ring.jacobson R
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  let : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hsemi : ∀ a : A, (∀ r : A, a * r * a = 0) → a = 0 :=
    Goldie.semiprime_of_jacobson_eq_bot (Ring.jacobson_quotient_jacobson R)
  let _ : OreLocalization.OreSet (nonZeroDivisors A) := GoldieQuotient.oreSet hsemi
  have : IsSemisimpleRing (OreLocalization (nonZeroDivisors A) A) :=
    GoldieQuotient.isSemisimpleRing hsemi
  have h89 : P_89.right A := by
    refine LeftPIRCoherent.P_89_left_of_injective (RingHom.op GoldieQuotient.ι) (fun x y h => ?_)
      (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance)
    exact MulOpposite.unop_injective (GoldieQuotient.ι_injective (MulOpposite.op_injective h))
  exact T_101161 ⟨radical_quotient_directly_irreducible hd hdi, radical_quotient_v hd, h89⟩

private theorem leftDual_factor {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : IsLeftDualRing (∀ i, B i)) (i : ι) : IsLeftDualRing (B i) := by
  classical
  rw [← isLeftDualRing_iff]
  intro L
  let π : (∀ i, B i) →+* B i := Pi.evalRingHom B i
  let K := L.comap π
  ext x
  constructor
  · intro hx
    have hc : Pi.single i x ∈ K := by
      apply IsLeftDualRing.mem_of_forall h K
      intro z hz
      have hz' : ∀ a ∈ L, a * z i = 0 := by
        intro a ha
        have hma : Pi.single i a ∈ K := by
          change (Pi.single i a i) ∈ L
          simpa using ha
        simpa using congrFun (hz (Pi.single i a) hma) i
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hx (z i) hz'
      · simp [Pi.single_eq_of_ne hj]
    change (Pi.single i x i) ∈ L at hc
    simpa using hc
  · intro hx y hy
    exact hy x hx

/-- It suffices to prove left CS for left principal left dual rings whose radical quotient is
simple. Primitive idempotents of the center split the original ring into such blocks. -/
theorem leftCS_of_simple_radical_quotients [IsPrincipalIdealRing R] (hd : IsLeftDualRing R)
    (h : ∀ (S : Type u) [Ring S] [IsPrincipalIdealRing S], IsLeftDualRing S →
      IsSimpleRing (S ⧸ Ring.jacobson S) → P_110.left S) : P_110.left R := by
  classical
  let Z := Subring.center R
  have hz : P_39 Z := MP_3_P_39 Z (orthogonallyFinite_of_isNoetherianRing inferInstance)
  obtain ⟨l, hp, ho, _, hs⟩ := exists_splitsIntoPrimitives_one (R := Z) hz
  let C := ULift.{u} (Fin l.length)
  let e (i : C) : R := (l.get i.down).val
  have hec (i : C) : e i ∈ Set.center R := (l.get i.down).property
  have hco : CompleteOrthogonalIdempotents e := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
    · intro i j hij
      have hne : i.down ≠ j.down := fun he => hij (ULift.ext he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact congrArg Subtype.val ((List.pairwise_iff_get.mp ho _ _ hlt).1)
      · exact congrArg Subtype.val ((List.pairwise_iff_get.mp ho _ _ hgt).2)
    · rw [← Equiv.sum_comp Equiv.ulift.symm e]
      change ∑ i : Fin l.length, (l.get i).val = 1
      have hsum : ∑ i : Fin l.length, l.get i = 1 :=
        (Fin.sum_univ_getElem l).trans hs
      change ∑ i : Fin l.length, Z.subtype (l.get i) = 1
      simpa only [map_sum, map_one] using congrArg Z.subtype hsum
  let B (i : C) := (hco.idem i).Corner
  let φ : R ≃+* (∀ i, B i) :=
    hco.ringEquivOfIsMulCentral (fun i => Set.mem_center_iff.mp (hec i))
  have hdual : IsLeftDualRing (∀ i, B i) :=
    isLeftDualRing_iff.mp (P_91.well_defined φ (isLeftDualRing_iff.mpr hd))
  have hB (i : C) : P_110.left (B i) := by
    let ψ : R →+* B i := (Pi.evalRingHom B i).comp φ.toRingHom
    have hψ : Function.Surjective ψ := by
      intro x
      exact ⟨φ.symm (Pi.single i x), by simp [ψ]⟩
    let : IsPrincipalIdealRing (B i) := IsPrincipalIdealRing.of_surjective ψ hψ
    let hei := hco.idem i
    have hp' : TauCeti.IsPrimitiveIdempotent (l.get i.down) :=
      hp _ (List.get_mem _ _)
    have hne : (0 : B i) ≠ 1 := fun hh =>
      hp'.ne_zero (Subtype.ext (show e i = 0 from (congrArg Subtype.val hh).symm))
    let : Nontrivial (B i) := ⟨⟨0, 1, hne⟩⟩
    have hdi : P_38 (B i) := by
      intro f hf hfc
      have hfcenter : f.val ∈ Set.center R := Corner.val_mem_center_of_central hei
        (fun r => (Semigroup.mem_center_iff.mp (hec i) r).symm) (Semigroup.mem_center_iff.mpr fun x => (hfc x).symm)
      let f' : Z := ⟨f.val, hfcenter⟩
      have hid : IsIdempotentElem f' := Subtype.ext (congrArg (fun z : B i => z.val) hf.eq)
      obtain ⟨hleft, hright⟩ := (Subsemigroup.mem_corner_iff hei).mp f.property
      rcases hp'.eq_zero_or_eq hid (Subtype.ext hleft) (Subtype.ext hright) with h0 | h1
      · exact Or.inl (Subtype.ext (congrArg (fun z : Z => z.val) h0))
      · exact Or.inr (Subtype.ext (congrArg (fun z : Z => z.val) h1))
    have hdu := leftDual_factor hdual i
    exact h (B i) hdu (radical_quotient_simple hdu hdi)
  exact P_110.well_defined φ.symm (P_110_of_isCSRing (PiCont.isCSRing_pi fun i => isCSRing_of_P_110 (hB i)))

end DartLean.T102220
