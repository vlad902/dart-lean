module

public import DartLean.Slop.RingTheorems.T_100264
public import DartLean.Slop.RingTheorems.T_100307
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_101077
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_204

@[expose] public section

universe u

namespace DartLean

/-! # `T_100881` — semiprime right Noetherian right distributive finite left udim ⟺ hereditary Noetherian distributive

**Citation** (`T_100881/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 9.16 (1)⟹(2),(6): a semiprime right distributive right Noetherian left
finite-dimensional ring is left distributive and a finite product of invariant hereditary
Noetherian domains.

**Strengthening.**  The rule is an equivalence.  The converse (⟸) is this project's proof:
left Noetherian (`T_101077`) and left hereditary (`T_263`, `T_204`) follow from the right-hand
side; left distributive + left hereditary ⟹ left duo (`duo_of_distrib_of_hereditary`) ⟹ reduced, so
semiprime; Noetherian on both sides gives finite uniform dimension on both sides, so
`P_104_right_of_findim` (T_100307, left-handed) gives right distributivity, and right Noetherian +
left distributive gives finite left uniform dimension.

**Proof of (⟹).**  `T_100307` gives left distributivity, `T_100264` duo and Noetherian on both
sides.  The ring is reduced, and for a maximal left ideal `M` the locally-zero ideal `H_M` is a
completely prime two-sided ideal; finitely many `H_M` meet in `0` and distinct ones are comaximal
(`DistributiveNoetherianDuo`).  So the left annihilator of `x` is `⋂ {H_M | x ∉ H_M}`, with
complement `⋂ {H_M | x ∈ H_M}` (Chinese remainder): `R` is left Rickart.  Left duo + right
distributive + left Rickart ⟹ left semihereditary (Tuganbaev 7.34), and left Noetherian makes it
left hereditary.  The same argument in `Rᵐᵒᵖ` gives right hereditary. -/

namespace T100881

open DistributiveNoetherianDuo MulOpposite

variable {R : Type u} [Ring R]

/-- Two-sided ideals: if `1 - f I ∈ I` and `f I ∈ J` for `I ∈ S`, `J ∈ T`, one element `e` has
`e ∈ J` for all `J ∈ T` and `1 - e ∈ I` for all `I ∈ S`. -/
theorem exists_sep (S T : Finset (Ideal R)) (hS : ∀ I ∈ S, I.IsTwoSided)
    (hT : ∀ J ∈ T, J.IsTwoSided)
    (hf : ∀ I ∈ S, ∃ f : R, (∀ J ∈ T, f ∈ J) ∧ 1 - f ∈ I) :
    ∃ e : R, (∀ J ∈ T, e ∈ J) ∧ ∀ I ∈ S, 1 - e ∈ I := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun J _ => J.zero_mem, by simp⟩
  | insert I S hI ih =>
    obtain ⟨e', he'1, he'2⟩ := ih (fun I' h => hS I' (Finset.mem_insert_of_mem h))
      (fun I' h => hf I' (Finset.mem_insert_of_mem h))
    obtain ⟨f, hf1, hf2⟩ := hf I (Finset.mem_insert_self I S)
    refine ⟨1 - (1 - e') * (1 - f), fun J hJ => ?_, fun I' hI' => ?_⟩
    · have := hT J hJ
      have : 1 - (1 - e') * (1 - f) = e' + f - e' * f := by noncomm_ring
      rw [this]
      exact J.sub_mem (J.add_mem (he'1 J hJ) (hf1 J hJ)) (J.mul_mem_left _ (hf1 J hJ))
    · rw [sub_sub_cancel]
      rcases Finset.mem_insert.mp hI' with rfl | hI'
      · exact I'.mul_mem_left _ hf2
      · have := hS I' (Finset.mem_insert_of_mem hI')
        exact Ideal.mul_mem_right _ I' (he'2 I' hI')

variable [IsReduced R]

/-- Finitely many locally-zero ideals `H_M` have zero intersection (left Noetherian). -/
theorem exists_finset_H (hN : IsNoetherianRing R) (hd : P_104.left R) :
    ∃ 𝓘 : Finset (Ideal R),
      (∀ I ∈ 𝓘, ∃ m : {M : Ideal R // M.IsMaximal}, I = H (good_of_distrib hd m.property)) ∧
      ∀ z : R, (∀ I ∈ 𝓘, z ∈ I) → z = 0 := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨∅, by simp, fun _ _ => Subsingleton.elim _ _⟩
  have : Nonempty {M : Ideal R // M.IsMaximal} :=
    let ⟨M, hM⟩ := Ideal.exists_maximal R; ⟨⟨M, hM⟩⟩
  have hann : ∀ m : {M : Ideal R // M.IsMaximal},
      ∃ t, t ∉ m.val ∧ ∀ z ∈ H (good_of_distrib hd m.property), t * z = 0 :=
    fun m => exists_annihilator_H hN _
  choose t ht htH using hann
  obtain ⟨F, hFsub, hFspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range t)).mp
    (IsNoetherian.noetherian (R := R) (M := R) _)
  have hFm : ∀ g ∈ F, ∃ m : {M : Ideal R // M.IsMaximal}, t m = g := fun g hg => hFsub hg
  choose! mF hmF using hFm
  refine ⟨F.image (fun g => H (good_of_distrib hd (mF g).property)), fun I hI => ?_, fun z hz => ?_⟩
  · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨mF g, rfl⟩
  have hgz : ∀ g ∈ F, g * z = 0 := fun g hg => by
    have := htH (mF g) z (hz _ (Finset.mem_image_of_mem _ hg)); rwa [hmF g hg] at this
  have hspan : ∀ y ∈ Submodule.span R (F : Set R), y * z = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hgz y hy
    | zero => exact zero_mul z
    | add y y' _ _ h1 h2 => rw [add_mul, h1, h2, add_zero]
    | smul c y _ h1 => rw [smul_eq_mul, mul_assoc, h1, mul_zero]
  have htz : ∀ m, t m * z = 0 := fun m =>
    hspan _ (hFspan ▸ Submodule.subset_span (Set.mem_range_self m))
  by_contra hz0
  let L : Ideal R := Submodule.comap (LinearMap.mulRight R z) ⊥
  have hL : L ≠ ⊤ := fun h => hz0 (by
    have : (1 : R) ∈ L := h ▸ Submodule.mem_top
    simpa [L] using this)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  exact ht ⟨M, hM⟩ (hLM (by simpa [L] using htz ⟨M, hM⟩))

/-- **Reduced left Noetherian left distributive ⟹ left Rickart**: the left annihilator of `x` is
the intersection of the `H_M` not containing `x`, and the intersection of those containing `x` is
a complement. -/
theorem P_72_left (hN : IsNoetherianRing R) (hd : P_104.left R) : P_72.left R := by
  classical
  intro x
  obtain ⟨𝓘, hmem, hzero⟩ := exists_finset_H hN hd
  have htwo : ∀ I ∈ 𝓘, I.IsTwoSided := fun I hI => by
    obtain ⟨m, rfl⟩ := hmem I hI; infer_instance
  set S := 𝓘.filter (fun I => x ∈ I)
  set T := 𝓘.filter (fun I => x ∉ I)
  have hker : ∀ y : R, y ∈ LinearMap.ker (LinearMap.mulRight R x) ↔ ∀ J ∈ T, y ∈ J := by
    intro y
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
    constructor
    · intro hy J hJ
      obtain ⟨hJ𝓘, hxJ⟩ := Finset.mem_filter.mp hJ
      obtain ⟨m, rfl⟩ := hmem J hJ𝓘
      exact (H_prime hd _ (hy ▸ (H _).zero_mem)).resolve_right hxJ
    · intro hy
      refine hzero _ fun I hI => ?_
      by_cases hxI : x ∈ I
      · exact I.mul_mem_left _ hxI
      · have := htwo I hI
        exact Ideal.mul_mem_right _ I (hy I (Finset.mem_filter.mpr ⟨hI, hxI⟩))
  refine ⟨⨅ I ∈ S, I, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    rw [hker] at hz
    refine hzero z fun I hI => ?_
    by_cases hxI : x ∈ I
    · exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz' I)
        (Finset.mem_filter.mpr ⟨hI, hxI⟩)
    · exact hz I (Finset.mem_filter.mpr ⟨hI, hxI⟩)
  · rw [codisjoint_iff, eq_top_iff]
    obtain ⟨e, he1, he2⟩ := exists_sep S T
      (fun I hI => htwo I (Finset.mem_filter.mp hI).1)
      (fun J hJ => htwo J (Finset.mem_filter.mp hJ).1) (fun I hI => by
        obtain ⟨hI𝓘, hxI⟩ := Finset.mem_filter.mp hI
        obtain ⟨m, rfl⟩ := hmem I hI𝓘
        refine exists_crt _ (fun J hJ => htwo J (Finset.mem_filter.mp hJ).1) (fun J hJ => ?_)
        obtain ⟨hJ𝓘, hxJ⟩ := Finset.mem_filter.mp hJ
        obtain ⟨m', rfl⟩ := hmem J hJ𝓘
        exact H_sup_eq_top hd m.property m'.property (fun h => hxJ (h ▸ hxI)))
    intro w _
    have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.mulRight R x) ⊔ ⨅ I ∈ S, I := by
      have : (1 : R) = e + (1 - e) := by abel
      rw [this]
      refine Submodule.add_mem_sup ((hker e).mpr he1) ?_
      exact (Submodule.mem_iInf _).mpr fun I => (Submodule.mem_iInf _).mpr fun hI => he2 I hI
    simpa using (LinearMap.ker (LinearMap.mulRight R x) ⊔ ⨅ I ∈ S, I).smul_mem w h1

/-- Left duo + right distributive + reduced left Noetherian left distributive ⟹ left hereditary. -/
theorem P_70_left (hN : IsNoetherianRing R) (hdl : P_104.left R) (hdr : P_104.right R)
    (hduo : P_84.left R) : P_70.left R := fun I =>
  DuoDistributive.semihereditary_of_duo_of_distrib_right hduo hdr (P_72_left hN hdl) I
    (IsNoetherian.noetherian I)

end T100881

variable {R : Type u} [Ring R]

open T100881 in
/-- **T_100881** (`T_100881/LOG.yaml`; Tuganbaev 9.16 (1)⟹(2),(6); converse this project's):
semiprime ∧ right distributive ∧ right Noetherian ∧ finite left uniform dimension ⟺ left
distributive ∧ right hereditary ∧ right Noetherian.  Tuganbaev's left Noetherian and left
hereditary conclusions are implied (`T_101077`, `T_263`, `T_204`). -/
@[dart_ring_theorem]
theorem T_100881 :
    P_11 R ∧ P_104.right R ∧ P_64.right R ∧ P_85.left R ↔
      P_104.left R ∧ P_70.right R ∧ P_64.right R := by
  constructor
  · rintro ⟨h11, hdr, hNr, hul⟩
    have hdl : P_104.left R := (T_100307.mp ⟨h11, hNr, hdr, hul⟩).2.2.1
    obtain ⟨⟨hduoL, hduoR⟩, hNl, -⟩ := T_100264 ⟨h11, ⟨hdl, hdr⟩, hNr⟩
    have : IsReduced R := DistributiveNoetherianDuo.isReduced_of_noetherian h11 hNl hdl
    exact ⟨hdl, P_70_left (R := Rᵐᵒᵖ) hNr hdr ((RingProperty.left_iff_right_op R).mp hdl)
      hduoR, hNr⟩
  · rintro ⟨hdl, hhr, hNr⟩
    have hNl : P_64.left R := (T_101077_mirror ⟨hdl, hNr⟩).2
    have hur : P_85.right R :=
      DistributiveNoetherianDuo.P_85_left_of_noetherian (R := Rᵐᵒᵖ) hNr
    have hhl : P_70.left R := T_204 ⟨hNl, T_263 ⟨.inr hur, T_58 (R := Rᵐᵒᵖ) hhr⟩⟩
    have hduo : P_84.left R := DuoDistributive.duo_of_distrib_of_hereditary hdl hhl
    have : IsReduced R := DuoDistributive.isReduced_of_duo hduo fun a => hhl _
    have h11 : P_11 R := fun a ha => IsReduced.eq_zero a ⟨2, by rw [sq]; simpa using ha 1⟩
    exact ⟨h11, DistributiveNoetherianDuo.P_104_right_of_findim h11 hNl hdl hur, hNr,
      DistributiveNoetherianDuo.P_85_left_of_noetherian_right hNr hdl⟩

end DartLean
