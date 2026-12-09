module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers
public import DartLean.Slop.QuasiFrobenius.DualSubdirectlyIrreducible
public import DartLean.Slop.NCAdicCompletion.Op
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

universe u

namespace DartLean

open DualHeart
open MulOpposite

variable {R : Type u} [Ring R]

/-! # T_101802 — top simple ∧ left dual ∧ left CS ⟹ subdirectly irreducible

In a top-simple left-dual ring, if all simple left modules have one isomorphism type, then the
heart supplied by `DualHeart.exists_heart` is contained in every nonzero two-sided ideal.

The left CS property prevents disjoint nonzero two-sided ideals. Distinct simple
left-module types would give such ideals from their isotypic socle components, so there is only one
type.
-/

private theorem hcomponent_le_isotypic (M : Ideal R) (hM : IsCoatom M) :
    H M ≤ isotypicComponent R R (R ⧸ M) := by
  classical
  apply Ideal.span_le.mpr
  intro v hv
  by_cases hv0 : v = 0
  · subst v
    exact Submodule.zero_mem _
  · let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R v
    have hker : LinearMap.ker f = M := by
      ext a
      simp only [LinearMap.mem_ker, f, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact DualHeart.mul_eq_zero_iff hM hv hv0
    have hequiv : Nonempty ((R ⧸ M) ≃ₗ[R] LinearMap.range f) := by
      rw [← hker]
      exact ⟨LinearMap.quotKerEquivRange f⟩
    have hS : LinearMap.range f ≤ isotypicComponent R R (R ⧸ M) := by
      have h := Submodule.le_isotypicComponent (R := R) (M := R) (LinearMap.range f)
      rwa [← LinearEquiv.isotypicComponent_eq (R := R) (M := R) hequiv.some] at h
    have hvS : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
    exact hS hvS

private theorem hcomponent_disjoint (M N : Ideal R) (hM : IsCoatom M) (hN : IsCoatom N)
    (hne : ¬ Nonempty ((R ⧸ M) ≃ₗ[R] (R ⧸ N))) : Disjoint (H M) (H N) := by
  classical
  let X : Submodule R R := H M ⊓ H N
  let CM : Submodule R R := isotypicComponent R R (R ⧸ M)
  let CN : Submodule R R := isotypicComponent R R (R ⧸ N)
  let _ : IsSimpleModule R (R ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM
  let _ : IsSimpleModule R (R ⧸ N) := (isSimpleModule_iff_isCoatom).mpr hN
  have hXM : X ≤ CM := inf_le_left.trans (hcomponent_le_isotypic M hM)
  have hXN : X ≤ CN := inf_le_right.trans (hcomponent_le_isotypic N hN)
  have hCMiso : IsIsotypicOfType R CM (R ⧸ M) :=
    IsIsotypicOfType.isotypicComponent R R (R ⧸ M)
  have hCNiso : IsIsotypicOfType R CN (R ⧸ N) :=
    IsIsotypicOfType.isotypicComponent R R (R ⧸ N)
  have hXisoM : IsIsotypicOfType R X (R ⧸ M) :=
    hCMiso.of_injective (Submodule.inclusion hXM) (Submodule.inclusion_injective hXM)
  have hXisoN : IsIsotypicOfType R X (R ⧸ N) :=
    hCNiso.of_injective (Submodule.inclusion hXN) (Submodule.inclusion_injective hXN)
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  by_contra hx0
  have hXne : X ≠ ⊥ := by
    intro h
    exact hx0 (by
      have hx' : x ∈ X := ⟨hx.1, hx.2⟩
      simpa [h] using hx')
  let _ : Nontrivial X := (Submodule.nontrivial_iff_ne_bot).mpr hXne
  have : IsSemisimpleModule R X := by
    let f : X →ₗ[R] CM := Submodule.inclusion hXM
    exact IsSemisimpleModule.of_injective f (Submodule.inclusion_injective hXM)
  let _ : IsSemisimpleModule R X := this
  obtain ⟨A, hA⟩ := IsSemisimpleModule.exists_simple_submodule R X
  let _ : IsSimpleModule R A := hA
  have hAeqM : Nonempty (A ≃ₗ[R] R ⧸ M) := hXisoM A
  have hAeqN : Nonempty (A ≃ₗ[R] R ⧸ N) := hXisoN A
  exact hne ⟨hAeqM.some.symm.trans hAeqN.some⟩

/-- In a left dual ring, the heart `H M` of a maximal left ideal `M` is nonzero. -/
theorem DualHeart.H_ne_bot (h91 : P_91.left R) (M : Ideal R)
    (hM : IsCoatom M) : H M ≠ ⊥ := by
  have hnot : (1 : R) ∉ M := by
    intro hone
    exact hM.1 ((Ideal.eq_top_iff_one M).mpr hone)
  obtain ⟨a, ha, h1a⟩ := DualHeart.exists_mul_ne_zero h91 hnot
  intro hbot
  have haH : a ∈ H M := mem_H_of_mem_V ha
  have ha0 : a = 0 := by simpa [hbot] using haH
  exact h1a (by simp [ha0])

private theorem exists_nonzero_mem_heart (h91 : P_91.left R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) (M : Ideal R) (hM : IsCoatom M)
    (hunique : ∀ N : Ideal R, IsCoatom N → Nonempty ((R ⧸ N) ≃ₗ[R] (R ⧸ M))) :
    ∃ s ∈ H M, s ≠ 0 ∧ s ∈ I.asIdeal := by
  classical
  have hIne : I.asIdeal ≠ ⊥ := fun h => hI (by
    ext x
    rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, h, Submodule.mem_bot])
  obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R c
  let L : Ideal R := LinearMap.ker f
  have hL : L ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ L := by rw [htop]; exact Submodule.mem_top
    exact hc0 (by simpa [L, f, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] using h1)
  obtain ⟨N, hNmax, hLN⟩ := Ideal.exists_le_maximal L hL
  have hNc : IsCoatom N := Ideal.isMaximal_def.mp hNmax
  let Mc : Ideal R := Submodule.map f N
  have hcMc : c ∉ Mc := by
    intro hc
    obtain ⟨a, haN, hac⟩ := Submodule.mem_map.mp hc
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hac
    have h1 : 1 - a ∈ L := by
      change (1 - a) * c = 0
      rw [sub_mul, one_mul, hac, sub_self]
    have h1N : (1 : R) ∈ N := by
      have := N.add_mem (hLN h1) haN
      simpa [sub_add_cancel] using this
    exact hNc.1 ((Ideal.eq_top_iff_one N).mpr h1N)
  obtain ⟨b, hb, hcb⟩ := DualHeart.exists_mul_ne_zero h91 hcMc
  have hMcb : ∀ a ∈ N, a * (c * b) = 0 := by
    intro a ha
    rw [← mul_assoc]
    exact hb _ (Submodule.mem_map_of_mem (f := f) ha)
  let g : R →ₗ[R] R := LinearMap.toSpanSingleton R R (c * b)
  have hsimpleN : IsSimpleModule R (R ⧸ N) := (isSimpleModule_iff_isCoatom).mpr hNc
  have hker : LinearMap.ker g = N := by
    refine (hNc.le_iff.mp ?_).resolve_left ?_
    · intro a ha
      change a * (c * b) = 0
      exact hMcb a ha
    · intro htop
      have h1 : (1 : R) ∈ LinearMap.ker g := by rw [htop]; exact Submodule.mem_top
      exact hcb (by simpa [g, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] using h1)
  have hsimpleRange : IsSimpleModule R (LinearMap.range g) := by
    rw [← hker] at hsimpleN
    exact IsSimpleModule.congr (LinearMap.quotKerEquivRange g).symm
  have hequivN : Nonempty ((R ⧸ N) ≃ₗ[R] LinearMap.range g) := by
    rw [← hker]
    exact ⟨LinearMap.quotKerEquivRange g⟩
  let e : (R ⧸ M) ≃ₗ[R] LinearMap.range g :=
    (hunique N hNc).some.symm.trans hequivN.some
  let d : LinearMap.range g := e (Submodule.Quotient.mk (1 : R))
  have hd0 : d ≠ 0 := by
    intro hd
    have h1M : (Submodule.Quotient.mk (1 : R) : R ⧸ M) = 0 :=
      e.injective (by simpa [d] using hd)
    exact hM.1 ((Ideal.eq_top_iff_one M).mpr
      ((Submodule.Quotient.mk_eq_zero M).mp h1M))
  have hdinI : (d : R) ∈ I.asIdeal := by
    obtain ⟨a, ha⟩ := d.property
    rw [← ha]
    simp only [g, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hcbI : c * b ∈ I.asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right c b hcI)
    exact I.mul_mem_left a (c * b) hcbI
  have hdV : (d : R) ∈ V M := by
    intro m hm
    have hq : (m • (Submodule.Quotient.mk (1 : R) : R ⧸ M)) = 0 := by
      change (Submodule.Quotient.mk (m * (1 : R)) : R ⧸ M) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      simpa using hm
    have hmap := e.map_smul m (Submodule.Quotient.mk (1 : R))
    change e (m • (Submodule.Quotient.mk (1 : R) : R ⧸ M)) = m • d at hmap
    rw [hq, map_zero] at hmap
    change m * (d : R) = 0
    exact congrArg Subtype.val hmap.symm
  refine ⟨(d : R), mem_H_of_mem_V hdV, ?_, hdinI⟩
  exact fun h => hd0 (Subtype.ext h)

private theorem P178_of_unique_simple_type (_h29 : P_29 R) (h91 : P_91.left R)
    (M : Ideal R) (hM : IsCoatom M)
    (hunique : ∀ N : Ideal R, IsCoatom N → Nonempty ((R ⧸ N) ≃ₗ[R] (R ⧸ M))) :
    P_178 R := by
  classical
  have hH := DualHeart.H_ne_bot h91 M hM
  obtain ⟨U, hU, hUH, hUright, hUmin⟩ := DualHeart.exists_heart h91 hM hH
  have hI : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → U ≤ I.asIdeal := by
    intro I hI
    obtain ⟨s, hsH, hs0, hsI⟩ := exists_nonzero_mem_heart h91 hI M hM hunique
    exact hUmin s hsH hs0 I.asIdeal
      (fun x hx r => TwoSidedIdeal.mem_asIdeal.mpr
        (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hx))) hsI
  let _ : U.IsTwoSided := ⟨fun b hb => hUright _ hb b⟩
  let I₀ : TwoSidedIdeal R := U.toTwoSided
  have hmem : ∀ x, x ∈ I₀ ↔ x ∈ U := fun x => Ideal.mem_toTwoSided
  refine ⟨I₀, ?_, ?_⟩
  · intro h
    exact hU (by simpa [I₀] using congrArg TwoSidedIdeal.asIdeal h)
  · intro J hJ x hx
    exact TwoSidedIdeal.mem_asIdeal.mp (hI J hJ ((hmem x).mp hx))

private theorem no_disjoint_nonzero_ideals (h29 : P_29 R) (hcs : P_110.left R)
    {I K : TwoSidedIdeal R} (hI : I ≠ ⊥) (hK : K ≠ ⊥)
    (hIK : Disjoint I.asIdeal K.asIdeal) : False := by
  classical
  have hIne : I.asIdeal ≠ ⊥ := fun h => hI (by
    ext x
    rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, h, Submodule.mem_bot])
  obtain ⟨D, ⟨D', hcompl⟩, hID⟩ := hcs I.asIdeal hIne
  obtain ⟨e, he, hD⟩ := exists_isIdempotentElem_span_eq_of_isCompl hcompl
  have hess : IsEssentialIn I.asIdeal (Ideal.span {e}) := by rw [← hD]; exact hID
  have hKD : Disjoint K.asIdeal (Ideal.span {e}) := by
    rw [disjoint_iff]
    by_contra hne
    have hessne : I.asIdeal ⊓ (K.asIdeal ⊓ Ideal.span {e}) ≠ ⊥ :=
      hess.2 _ inf_le_right hne
    apply hessne
    exact eq_bot_iff.mpr (fun x hx => hIK.le_bot ⟨hx.1, hx.2.1⟩)
  have heK : ∀ k ∈ K, k * e = 0 := by
    intro k hk
    have hke : k * e ∈ K.asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (K.mul_mem_right _ _ hk)
    have hkeD : k * e ∈ Ideal.span {e} :=
      Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul]⟩
    exact (Submodule.mem_bot R).mp (hKD.le_bot ⟨hke, hkeD⟩)
  have heJ : e ∈ Ring.jacobson R :=
    DualSI.mem_jacobson_of_rightAnn h29 hK (fun k hk => heK k
      (TwoSidedIdeal.mem_asIdeal.mpr hk))
  have he0 : e = 0 := eq_zero_of_isIdempotentElem_of_mem_jacobson he heJ
  have hI0 : I.asIdeal = ⊥ := by
    have hle : I.asIdeal ≤ ⊥ := by simpa [he0] using hess.1
    exact le_bot_iff.mp hle
  apply hI
  ext x
  rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, hI0, Submodule.mem_bot]

@[dart_ring_theorem]
theorem T_101802 : P_29 R ∧ P_91.left R ∧ P_110.left R → P_178 R := by
  classical
  rintro ⟨h29, h91, hcs⟩
  have htop : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hnontrivial : Nontrivial R :=
    (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).nontrivial
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal R
  have hM : IsCoatom M := hMmax.out
  have hMtop := DualHeart.H_ne_bot h91 M hM
  have htypes : ∀ N : Ideal R, IsCoatom N →
      Nonempty ((R ⧸ N) ≃ₗ[R] (R ⧸ M)) := by
    intro N hN
    by_contra hne
    have hne' : ¬ Nonempty ((R ⧸ M) ≃ₗ[R] (R ⧸ N)) := by
      intro he
      exact hne ⟨he.some.symm⟩
    have hdisj := hcomponent_disjoint M N hM hN hne'
    let _ : (H M).IsTwoSided := ⟨fun b hb => rightClosed_H M _ hb b⟩
    let _ : (H N).IsTwoSided := ⟨fun b hb => rightClosed_H N _ hb b⟩
    let IM : TwoSidedIdeal R := (H M).toTwoSided
    let IN : TwoSidedIdeal R := (H N).toTwoSided
    have hIM : IM.asIdeal = H M := Ideal.asIdeal_toTwoSided _
    have hIN : IN.asIdeal = H N := Ideal.asIdeal_toTwoSided _
    have hdisj' : Disjoint IM.asIdeal IN.asIdeal := by
      rw [hIM, hIN]
      exact hdisj
    have hfalse := no_disjoint_nonzero_ideals h29 hcs
      (by
        intro h
        have hbot : IM.asIdeal = ⊥ := by ext x; simp [h]
        exact hMtop (hIM.symm.trans hbot))
      (by
        intro h
        have hbot : IN.asIdeal = ⊥ := by ext x; simp [h]
        exact DualHeart.H_ne_bot h91 N hN (hIN.symm.trans hbot))
      hdisj'
    exact hfalse
  exact P178_of_unique_simple_type h29 h91 M hM htypes

end DartLean
