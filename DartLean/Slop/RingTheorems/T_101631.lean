module

public import DartLean.Slop.Excellence.J2NilradicalNilpotent
public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.RingTheorems.T_100656
public import DartLean.Slop.RingProperties.P_85.Def
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Noetherian.OfPrime

@[expose] public section

namespace DartLean

/-! # Coherent J-2 rings have finite uniform dimension

A minimal prime of a J-2 ring has a Noetherian principal neighbourhood. To
construct it, lift generators of the maximal ideal at the minimal prime to
a finitely generated nilpotent ideal, shrink to a regular neighbourhood
modulo this ideal, and lift Noetherianity through the nilpotent ideal.

For a finitely generated ideal `I`, use induction on its radical to prove
finite uniform dimension of its annihilator. On a Noetherian principal open
of `Spec (R/I)` this annihilator is a finite module. For the torsion killed by
powers of the defining element, use the induction hypothesis on the
annihilator killed by its first power. The J-2 property includes commutativity,
so coherence on either side suffices and the conclusion holds on both sides.
No published source for this argument was identified.
-/

namespace J2Coherent

universe u

variable {R : Type u} [CommRing R]

private theorem isNoetherianRing_of_fg_nilpotent {I : Ideal R} (hI : I.FG)
    (hn : IsNilpotent I) [IsNoetherianRing (R ⧸ I)] : IsNoetherianRing R := by
  apply IsNoetherianRing.of_prime
  intro P hP
  obtain ⟨n, hn⟩ := hn
  have hIP : I ≤ P := by
    intro x hx
    apply hP.mem_of_pow_mem n
    have hh := Ideal.pow_mem_pow hx n
    rw [hn, Ideal.zero_eq_bot] at hh
    exact (show (⊥ : Ideal R) ≤ P from bot_le) hh
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk I)
    (IsNoetherian.noetherian _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.mpr hIP]
  exact hI

private theorem exists_noetherian_away (hJ : IsJ2 R) (P : Ideal R) (hP : P ∈ minimalPrimes R) :
    ∃ s ∉ P, IsNoetherianRing (Localization.Away s) := by
  let : P.IsPrime := hP.1.1
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hmin : IsLocalRing.maximalIdeal A ∈ minimalPrimes A := by
    change _ ∈ (⊥ : Ideal A).minimalPrimes
    rw [← Ideal.map_bot (f := f), IsLocalization.minimalPrimes_map P.primeCompl A,
      Set.mem_preimage, Localization.AtPrime.under_maximalIdeal]
    exact hP
  have hnilA : nilradical A = IsLocalRing.maximalIdeal A := by
    apply le_antisymm (nilradical_le_prime _)
    rw [nilradical_eq_sInf]
    apply le_sInf
    intro Q hQ
    exact hmin.2 ⟨hQ, bot_le⟩ (IsLocalRing.le_maximalIdeal hQ.ne_top)
  have hnilMap : (nilradical R).map f = nilradical A := by
    simpa [f, nilradical] using IsLocalization.map_radical P.primeCompl A (⊥ : Ideal R)
  have hfg : ((nilradical R).map f).FG := by
    rw [hnilMap, hnilA]
    exact NotJ2.fg_maximalIdeal_of_isJ2 (hJ.of_isLocalization P.primeCompl A)
  obtain ⟨G, hGfg, hGnil, hmap⟩ :=
    J2Noetherian.exists_fg_le_map_eq P (nilradical R) hfg
  have hGP : G ≤ P := hGnil.trans (nilradical_le_prime P)
  have hkill : ∀ a ∈ P, ∃ t ∉ P, t * a ∈ G := by
    intro a ha
    have hm := Ideal.mem_map_of_mem f ha
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A, ← hnilA, ← hnilMap] at hm
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A G a).mp (hmap hm)
  obtain ⟨s, hsP, hreg⟩ := J2Noetherian.exists_regular_nbhd hJ P G hGP hkill
  set sb := Ideal.Quotient.mk G s
  have hJB : IsJ2 (R ⧸ G) := hJ.of_finiteType inferInstance
  have hJC : IsJ2 (Localization.Away sb) := hJB.of_isLocalization (Submonoid.powers sb) _
  have hnoeth : IsNoetherianRing (Localization.Away sb) := by
    refine J2Noetherian.isNoetherianRing_of_isJ2_of_locally hJC (fun Q _ => ?_)
      (fun Q _ => J2Krull.exists_fg_le_radical hJC Q)
    set Q' := Q.comap (algebraMap (R ⧸ G) (Localization.Away sb))
    have hsQ : sb ∉ Q' := fun hh =>
      Ideal.IsPrime.ne_top ‹Q.IsPrime›
        (Ideal.eq_top_of_isUnit_mem Q hh (IsLocalization.Away.algebraMap_isUnit sb))
    have : IsRegularLocalRing (Localization.AtPrime Q') := hreg ⟨Q', inferInstance⟩ hsQ
    exact isNoetherianRing_of_ringEquiv _
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers sb) Q).toRingEquiv
  have := J2Nilpotent.isNoetherianRing_away_quotient s hnoeth
  refine ⟨s, hsP, isNoetherianRing_of_fg_nilpotent (hGfg.map (algebraMap R (Localization.Away s))) ?_⟩
  obtain ⟨n, hn⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hGfg).mpr hGnil
  exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]⟩

private theorem wf_radical (hJ : IsJ2 R) : WellFoundedGT {I : Ideal R // I.IsRadical} := by
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  let g (n : ℕ) := (f n).val
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun n => hf n
  let A := ⨆ n, g n
  obtain ⟨F, hFfg, hFA, hAF⟩ := J2Krull.exists_fg_le_radical hJ A
  have hdir : DirectedOn (· ≤ ·) (Set.range g) := hg.monotone.directed_le.directedOn_range
  have hle : F ≤ sSup (Set.range g) := by simpa [A, sSup_range] using hFA
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (isCompactElement_iff_le_of_directed_sSup_le F).mp
    ((Submodule.fg_iff_compact F).mp hFfg) (Set.range g) (Set.range_nonempty g) hdir hle
  have hle : A ≤ g N := hAF.trans ((f N).property.radical_le_iff.mpr hN)
  exact (hg (Nat.lt_succ_self N)).not_ge ((le_iSup g (N + 1)).trans hle)

private theorem ann_span_fg (hc : P_87.left R) (I : Ideal R) (hI : I.FG) :
    (leftAnnihilator (I : Set R)).FG := by
  classical
  obtain ⟨S, hS⟩ := hI
  have heq : leftAnnihilator (I : Set R) = leftAnnihilator (S : Set R) := by
    ext x
    constructor
    · intro hx y hy
      exact hx _ (hS ▸ Ideal.subset_span hy)
    · intro hx y hy
      rw [← hS] at hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hx y hy
      | zero => exact mul_zero x
      | add a b _ _ ha hb => rw [mul_add, ha, hb, add_zero]
      | smul a b _ hab => rw [smul_eq_mul, mul_left_comm, hab, mul_zero]
  rw [heq]
  clear hS heq
  induction S using Finset.induction_on with
  | empty =>
    have : leftAnnihilator (∅ : Set R) = ⊤ := by ext; simp [leftAnnihilator]
    rw [Finset.coe_empty, this]
    exact Submodule.FG.of_finite
  | insert x S _ ih =>
    rw [Finset.coe_insert]
    have heq' : leftAnnihilator (insert x (S : Set R)) =
        leftAnnihilator {x} ⊓ leftAnnihilator (S : Set R) := by
      ext z
      change (∀ t ∈ insert x (S : Set R), z * t = 0) ↔
        (∀ t ∈ ({x} : Set R), z * t = 0) ∧ (∀ t ∈ S, z * t = 0)
      simp
    rw [heq']
    exact PrimaryCoherent.fg_inf hc (fg_leftAnnihilator_singleton_of_coherent hc x) ih

private def IndependentBelow (A : Ideal R) : Prop :=
  ∃ H : ℕ → Ideal R, (∀ n, H n ≤ A) ∧ (∀ n, H n ≠ ⊥) ∧ iSupIndep H

private theorem eq_bot_of_le_ann_top {K : Ideal R} (h : K ≤ leftAnnihilator (⊤ : Ideal R)) :
    K = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exact Ideal.mem_bot.mpr (by simpa using h hx 1 (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))

private theorem independent_frameHom {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    (f : FrameHom A B) {L : ℕ → A} (hL : iSupIndep L) : iSupIndep (f ∘ L) :=
  fun n => by simpa only [map_iSup, Function.comp_apply] using (hL n).map f

private theorem finite_surviving_localization {A M : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] {a : A} [IsNoetherianRing (Localization.Away a)]
    {L : ℕ → Submodule A M} (hL : iSupIndep L) :
    {n : ℕ | ∃ x ∈ L n, ∀ k : ℕ, a ^ k • x ≠ 0}.Finite := by
  classical
  let S := Submonoid.powers a
  let D := Localization.Away a
  let loc := LocalizedModule.mkLinearMap S M
  let F : FrameHom (Submodule A M) (Submodule D (LocalizedModule S M)) :=
    Submodule.localized'FrameHom D S loc
  let L' := F ∘ L
  have hiL' : iSupIndep L' := independent_frameHom F hL
  by_contra hfin
  let emb := Set.Infinite.natEmbedding _ hfin
  have hL' (n : ℕ) : L' (emb n) ≠ ⊥ := by
    obtain ⟨x, hx, hxreg⟩ := (emb n).property
    have hmem : loc x ∈ L' (emb n) := ⟨x, hx, 1, by simp [loc]⟩
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem
    obtain ⟨⟨q, k, hk⟩, hz⟩ := (IsLocalizedModule.eq_zero_iff S loc).mp hmem
    change a ^ k = q at hk
    change q • x = 0 at hz
    exact hxreg k (hk.symm ▸ hz)
  exact hasFiniteUniformDimension_of_isNoetherian
    ⟨L' ∘ (Subtype.val ∘ emb), hL', hiL'.comp (Subtype.val_injective.comp emb.injective)⟩

private theorem finite_surviving {I : Ideal R} (hc : P_87.left R) (hI : I.FG)
    {s : R} (hn : IsNoetherianRing (Localization.Away (Ideal.Quotient.mk I s)))
    {H : ℕ → Ideal R} (hH : ∀ n, H n ≤ leftAnnihilator (I : Set R)) (hi : iSupIndep H) :
    {n : ℕ | ∃ x ∈ H n, ∀ k : ℕ, s ^ k * x ≠ 0}.Finite := by
  classical
  let N := leftAnnihilator (I : Set R)
  have ht : Module.IsTorsionBySet R N I := fun x r =>
    Subtype.ext (by
      change (r : R) * x.val = 0
      rw [mul_comm]
      exact x.property _ r.property)
  let _ : Module (R ⧸ I) N := ht.module
  let f := ht.semilinearMap
  have hf : Function.Injective f := Function.injective_id
  have hf' : Function.Surjective f := Function.surjective_id
  let _ : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  have : Module.Finite R N := Module.Finite.iff_fg.mpr (ann_span_fg hc I hI)
  have : Module.Finite (R ⧸ I) N := Module.Finite.of_surjective f hf'
  let H' (n : ℕ) : Set.Iic N := ⟨H n, hH n⟩
  have hiH' : iSupIndep H' := iSupIndep.of_coe_Iic_comp (t := H') hi
  let K := (Submodule.mapIic N).symm ∘ H'
  have hiK : iSupIndep K := hiH'.map_orderIso (Submodule.mapIic N).symm
  let L (n : ℕ) : Submodule (R ⧸ I) N := (K n).map f
  have hiL : iSupIndep L := fun n => by
    have hh := Submodule.disjoint_map hf (hiK n)
    simpa only [Submodule.map_iSup] using hh
  refine (finite_surviving_localization (a := Ideal.Quotient.mk I s) hiL).subset ?_
  rintro n ⟨x, hx, hxreg⟩
  let x' : N := ⟨x, hH n hx⟩
  refine ⟨f x', ⟨x', hx, rfl⟩, fun k hz => hxreg k ?_⟩
  rw [← map_pow] at hz
  exact congrArg Subtype.val hz

private theorem exists_pow_torsion_generator {s x : R} {A : Ideal R} (hx : x ∈ A)
    (hx0 : x ≠ 0) {k : ℕ} (hkill : s ^ k * x = 0) :
    ∃ y ∈ A, y ≠ 0 ∧ s * y = 0 := by
  induction k with
  | zero => exact False.elim (hx0 (by simpa using hkill))
  | succ k ih =>
    by_cases h : s ^ k * x = 0
    · exact ih h
    · refine ⟨s ^ k * x, A.mul_mem_left _ hx, h, ?_⟩
      simpa only [pow_succ', mul_assoc] using hkill

private theorem finite_ann (hJ : IsJ2 R) (hc : P_87.left R) (I : Ideal R) (hI : I.FG) :
    ¬ IndependentBelow (leftAnnihilator (I : Set R)) := by
  classical
  let _ := wf_radical hJ
  suffices ∀ P : {J : Ideal R // J.IsRadical}, ∀ I : Ideal R, I.radical = P.val → I.FG →
      ¬ IndependentBelow (leftAnnihilator (I : Set R)) from
    this ⟨I.radical, Ideal.radical_isRadical _⟩ I rfl hI
  intro P
  induction P using WellFoundedGT.induction with
  | ind P ih =>
    intro I hIP hI ⟨H, hH, hnH, hiH⟩
    have hItop : I ≠ ⊤ := by
      intro htop
      exact hnH 0 (eq_bot_of_le_ann_top (htop ▸ hH 0))
    let A := R ⧸ I
    have hA : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
    let π := Ideal.Quotient.mk I
    obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes (show (⊥ : Ideal A) ≠ ⊤ from bot_ne_top)
    obtain ⟨a, haQ, hnoeth⟩ := exists_noetherian_away
      (hJ.of_finiteType (A := A) inferInstance) Q hQ
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hfin := finite_surviving hc hI hnoeth hH hiH
    let t := Set.Infinite.natEmbedding _ hfin.infinite_compl
    let G := I ⊔ Ideal.span {s}
    have hG : G.FG := Submodule.FG.sup hI (Submodule.fg_span_singleton s)
    have hlt : P.val < G.radical := by
      rw [← hIP]
      refine lt_of_le_of_ne (Ideal.radical_mono le_sup_left) fun heq => haQ ?_
      have hs : s ∈ I.radical := heq ▸ Ideal.le_radical (Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self s))
      have hQp : Q.IsPrime := hQ.1.1
      obtain ⟨k, hk⟩ := hs
      exact hQp.mem_of_pow_mem k (by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hk]
        exact Q.zero_mem)
    have hnG := ih ⟨G.radical, Ideal.radical_isRadical _⟩ hlt G rfl hG
    let F (n : ℕ) : Ideal R := H (t n) ⊓ leftAnnihilator (G : Set R)
    apply hnG
    refine ⟨F, fun n => inf_le_right, ?_, ?_⟩
    · intro n hf
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hnH (t n))
      have ht' := (t n).property
      change ¬ ∃ x ∈ H (t n), ∀ k : ℕ, s ^ k * x ≠ 0 at ht'
      obtain ⟨k, hk⟩ : ∃ k : ℕ, s ^ k * x = 0 := by
        by_contra! h
        exact ht' ⟨x, hx, h⟩
      obtain ⟨y, hy, hy0, hsy⟩ := exists_pow_torsion_generator hx hx0 hk
      have hyG : y ∈ leftAnnihilator (G : Set R) := by
        intro z hz
        obtain ⟨i, hi, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
        rw [mul_add, hH _ hy i hi, ← mul_assoc, mul_comm y r, mul_assoc, mul_comm y s, hsy,
          mul_zero, add_zero]
      exact hy0 (Ideal.mem_bot.mp (hf ▸ (show y ∈ F n from ⟨hy, hyG⟩)))
    · exact (hiH.comp (Subtype.val_injective.comp t.injective)).mono fun _ => inf_le_left

/-- Finite uniform dimension over a commutative coherent J-2 ring. -/
theorem finiteUniformDimension (hJ : IsJ2 R) (hc : P_87.left R) :
    P_85.left R := by
  rintro ⟨H, hnH, hiH⟩
  apply finite_ann hJ hc (⊥ : Ideal R) Submodule.fg_bot
  refine ⟨H, fun n x hx z hz => ?_, hnH, hiH⟩
  rw [Ideal.mem_bot.mp hz, mul_zero]

end J2Coherent

/-- Either side of coherence suffices for finite uniform dimension on both sides. -/
@[dart_ring_theorem]
theorem T_101631 {R : Type u} [Ring R] :
    P_134 R ∧ (P_87.left R ∨ P_87.right R) → P_85.left R ∧ P_85.right R := by
  rintro ⟨⟨hc, hJ⟩, h87⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h87l := h87.elim id (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  have h85 := J2Coherent.finiteUniformDimension hJ h87l
  exact ⟨h85, (RingProperty.left_iff_right_of_isMulCommutative hc).mp h85⟩

end DartLean
