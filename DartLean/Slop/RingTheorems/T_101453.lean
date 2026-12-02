module

public import DartLean.Slop.FPF.DistributiveFPFColon
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

/-! # Semilocal distributive FPF rings with coherence on the FPF side

Coherence makes the syzygy module of a two-generated left ideal finitely
generated. Its coefficient projection is the corresponding colon, and this
property passes to each central factor. In a uniform factor, one member of a
finite generating set has right annihilator contained in all the others.
Faithfulness of the ordered colon makes that member right regular. This
gives both opposite distributivity and opposite Bézout.

Faticoni (1988, Theorem 2.6) and Tuganbaev (1995,
Remark 1 and 2002, Lemma 2.1(3)) supply steps of the proof. No published source for the
full implication is known.
-/

namespace DartLean

open MulOpposite DistributiveFPFColon

variable {R : Type*} [Ring R]

private theorem fg_colon_of_coherent (h87 : P_87.left R) (u v : R) : (colon u v).FG := by
  let f : R × R →ₗ[R] R :=
    (LinearMap.mulRight R v).coprod (LinearMap.mulRight R (-u))
  have happly (x : R × R) : f x = x.1 * v - x.2 * u := by
    simp [f, sub_eq_add_neg]
  have hrange : LinearMap.range f = Ideal.span {v} ⊔ Ideal.span {u} := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a * v, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩,
        (-b) * u, Ideal.mem_span_singleton'.mpr ⟨-b, rfl⟩, by
          simp [happly, sub_eq_add_neg]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton'.mp hb
      exact ⟨(a', -b'), by simp [happly, sub_eq_add_neg]⟩
  let : Module.FinitePresentation R (LinearMap.range f) := h87 _
    (hrange.symm ▸ ((Submodule.fg_span_singleton v).sup (Submodule.fg_span_singleton u)))
  have hker : (LinearMap.ker f).FG := by
    simpa only [LinearMap.ker_rangeRestrict] using
      (Module.FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict)
  have hproj : (LinearMap.ker f).map (LinearMap.fst R R R) = colon u v := by
    ext b
    rw [Submodule.mem_map, mem_colon]
    constructor
    · rintro ⟨⟨b, c⟩, hbc, rfl⟩
      exact ⟨c, sub_eq_zero.mp (happly (b, c) ▸ LinearMap.mem_ker.mp hbc)⟩
    · rintro ⟨c, hc⟩
      exact ⟨(b, c), LinearMap.mem_ker.mpr (by rw [happly, sub_eq_zero, hc]), rfl⟩
  exact hproj ▸ hker.map _

private theorem fg_factor_colon {ι : Type*} (S : ι → Type*) [∀ i, Ring (S i)]
    (h87 : P_87.left (∀ i, S i)) (i : ι) (u v : S i) : (colon u v).FG := by
  classical
  have heq : (colon (Pi.single i u) (Pi.single i v)).map (Pi.evalRingHom S i) =
      colon u v := by
    ext b
    rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval i), mem_colon]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ := mem_colon.mp ha
      exact ⟨c i, by simpa using congrFun hc i⟩
    · rintro ⟨c, hc⟩
      refine ⟨Pi.single i b, mem_colon.mpr ⟨Pi.single i c, ?_⟩, by simp⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hc
      · simp [Pi.single_eq_of_ne hj]
  exact heq ▸ (fg_colon_of_coherent h87 _ _).map _

private theorem exists_regular_colon_of_fg (hd : P_104.right R) (hfpf : P_79.left R)
    (hu : P_105.right R) (h85 : P_85.left R) {u v : R} (h : rightAnn u ≤ rightAnn v)
    (hfg : (colon u v).FG) : ∃ b ∈ colon u v, ∀ x : R, b * x = 0 → x = 0 := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hmin (t : Finset R) (ht : ∀ a ∈ t, a ∈ colon u v) :
      ∃ b ∈ colon u v, ∀ a ∈ t, rightAnn b ≤ rightAnn a := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | insert a t _ ih =>
      obtain ⟨b, hb, hbt⟩ := ih (fun c hc => ht c (Finset.mem_insert_of_mem hc))
      rcases rightAnn_total hd hu a b with hab | hba
      · refine ⟨a, ht a (Finset.mem_insert_self _ _), fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact le_rfl
        · exact hab.trans (hbt c hc)
      · refine ⟨b, hb, fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hba
        · exact hbt c hc
  obtain ⟨b, hb, hbs⟩ := hmin s (fun a ha => hs ▸ Submodule.subset_span ha)
  refine ⟨b, hb, fun x hbx => ?_⟩
  by_contra hx
  obtain ⟨c, hc, hcx⟩ := colon_detects hfpf h85 h hx
  apply hcx
  have hle : colon u v ≤ LinearMap.ker (LinearMap.mulRight R x) := by
    rw [← hs]
    exact Submodule.span_le.mpr fun a ha =>
      LinearMap.mem_ker.mpr (mem_rightAnn.mp (hbs a ha (mem_rightAnn.mpr hbx)))
  exact LinearMap.mem_ker.mp (hle hc)

/-- The working orientation, with left FPF and right distributivity. -/
theorem T_101453_mirror [Nontrivial R] :
    P_24 R ∧ P_104.right R ∧ P_79.left R ∧ P_87.left R →
      P_104.left R ∧ P_67.left R := by
  rintro ⟨h24, hd, hfpf, h87⟩
  have hb := bezout_of_blocks h24 hd hfpf fun he hcent i h24' hd' hfpf' hu h85' => by
    let S j := (he.idem j).Corner
    have hprod : P_87.left (∀ j, S j) := P_87.well_defined (he.ringEquivOfIsMulCentral hcent) h87
    exact bezout_of_regular_colons h24' hd' hu fun u v h =>
      exists_regular_colon_of_fg hd' hfpf' hu h85' h (fg_factor_colon S hprod i u v)
  exact ⟨distrib_of_bezout hd hb, hb⟩

/-- A semilocal left distributive right FPF right coherent ring is right distributive and Bézout. -/
@[dart_ring_theorem]
theorem T_101453 [Nontrivial R] :
    P_24 R ∧ P_104.left R ∧ P_79.right R ∧ P_87.right R →
      P_104.right R ∧ P_67.right R := by
  rintro ⟨h24, hd, hfpf, h87⟩
  exact T_101453_mirror (R := Rᵐᵒᵖ) ⟨P_24.symmetric h24, RingProperty.right_op_of_left R hd,
    hfpf, h87⟩

end DartLean
