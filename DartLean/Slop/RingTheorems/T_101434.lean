module

public import DartLean.Slop.Injectivity.PCIDuality
public import DartLean.Slop.Distributive.OreDomainDistributive
public import DartLean.Slop.RingTheorems.T_100701
public import DartLean.Slop.RingTheorems.T_274
public import DartLean.RingProperties.P_69.Def
public import Mathlib.Algebra.Module.FinitePresentation
public import DartLean.Slop.Products.PiIdealLattice

@[expose] public section

/-! # Semilocal hereditary Ore domains

The fractional-ideal pairing realizes torsion duality for cyclic modules.
It takes distinct left simple types to distinct finitely presented right simple types.
A Wedderburn decomposition of the semilocal quotient parametrizes both sets of
simple types by the same finite index, so all right simples are finitely presented.
The reverse order embedding of finitely generated right ideals into left ideals
then gives the chain argument of Camillo and Cozzens, *A theorem on Noetherian
hereditary rings*, Theorem 2, specialized to domains. Right semiheredity upgrades
to right heredity by Noetherianity, yielding the stated equivalence. The
semilocal implication is a direct proof, with no exact published source found.
-/

namespace DartLean
namespace SemilocalHereditaryOre

open MulOpposite PCIDuality

universe u v
section SimpleFamilies

universe w
variable {A : Type u} [Ring A] {ι : Type w} {B : ι → Type v} [∀ i, Ring (B i)]

private noncomputable def quotientComapEquiv {C : Type v} [Ring C]
    (g : A →+* C) (hg : Function.Surjective g) (N : Ideal C) :
    let := Module.compHom (C ⧸ N) g
    (A ⧸ N.comap g) ≃ₗ[A] (C ⧸ N) := by
  let := Module.compHom (C ⧸ N) g
  let f : A →ₗ[A] (C ⧸ N) :=
    { toFun := N.mkQ ∘ g
      map_add' := fun x y => by simp
      map_smul' := fun x y => by
        change N.mkQ (g (x * y)) = g x • N.mkQ (g y)
        rw [map_mul]
        exact N.mkQ.map_smul _ _ }
  have hker : LinearMap.ker f = N.comap g := by
    ext x
    exact Submodule.Quotient.mk_eq_zero N
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f (N.mkQ_surjective.comp hg))

private theorem coatom_comap_eval [Finite ι] (N : Ideal (∀ i, B i)) (hN : IsCoatom N) :
    ∃ (i : ι) (P : Ideal (B i)), IsCoatom P ∧ N = P.comap (Pi.evalRingHom B i) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, PiIdeal.proj N i ≠ ⊤ := by
    by_contra! h
    apply hN.1
    rw [← PiIdeal.pi_proj_eq N]
    ext x
    simp [Ideal.mem_pi, h]
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (PiIdeal.proj N i) hi
  have hPc := (Ideal.comap_isMaximal_of_surjective (Pi.evalRingHom B i)
    (PiIdeal.evalRingHom_surjective i) (H := hP)).out
  have hle' : N ≤ P.comap (Pi.evalRingHom B i) :=
    (Ideal.map_le_iff_le_comap).mp hle
  exact ⟨i, P, hP.out, ((hN.le_iff_eq hPc.1).mp hle').symm⟩

private theorem same_coordinate_iso {C : Type v} [Ring C] [IsSimpleRing C] [IsArtinianRing C]
    (g : A →+* C) (hg : Function.Surjective g) (M N : Ideal C)
    (hM : IsCoatom M) (hN : IsCoatom N) :
    Nonempty ((A ⧸ M.comap g) ≃ₗ[A] (A ⧸ N.comap g)) := by
  have : IsSimpleModule C (C ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM
  have : IsSimpleModule C (C ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule C (C ⧸ M) (C ⧸ N)
  let := Module.compHom (C ⧸ M) g
  let := Module.compHom (C ⧸ N) g
  let e' : (C ⧸ M) ≃ₗ[A] (C ⧸ N) :=
    { e.toAddEquiv with
      map_smul' := fun x y => e.map_smul (g x) y }
  exact ⟨(quotientComapEquiv g hg M).trans (e'.trans (quotientComapEquiv g hg N).symm)⟩

private theorem different_coordinate_not_iso (g : A →+* ∀ i, B i)
    (hg : Function.Surjective g) {i j : ι} (hij : i ≠ j)
    (M : Ideal (B i)) (N : Ideal (B j)) (hM : IsCoatom M) :
    ¬ Nonempty ((A ⧸ M.comap ((Pi.evalRingHom B i).comp g)) ≃ₗ[A]
      (A ⧸ N.comap ((Pi.evalRingHom B j).comp g))) := by
  classical
  let gi := (Pi.evalRingHom B i).comp g
  let gj := (Pi.evalRingHom B j).comp g
  let := Module.compHom (B i ⧸ M) gi
  let := Module.compHom (B j ⧸ N) gj
  let ei := quotientComapEquiv gi ((PiIdeal.evalRingHom_surjective i).comp hg) M
  let ej := quotientComapEquiv gj ((PiIdeal.evalRingHom_surjective j).comp hg) N
  rintro ⟨e⟩
  let v := ei.symm.trans (e.trans ej)
  obtain ⟨x, hx⟩ := hg (Pi.single i 1)
  have hi : gi x = 1 := by simp [gi, hx]
  have hj : gj x = 0 := by simp [gj, hx, Ne.symm hij]
  have hz := v.map_smul x (M.mkQ 1)
  change v (gi x • M.mkQ 1) = gj x • v (M.mkQ 1) at hz
  simp only [hi, hj, one_smul, zero_smul] at hz
  have h1 := (Submodule.Quotient.mk_eq_zero M).mp (v.map_eq_zero_iff.mp hz)
  exact hM.1 ((Ideal.eq_top_iff_one M).mpr h1)

/-- A finite product of simple Artinian factors indexes the simple types of any ring
surjecting onto it with Jacobson-radical kernel. -/
private theorem simple_family [Finite ι] [∀ i, IsSimpleRing (B i)] [∀ i, IsArtinianRing (B i)]
    (g : A →+* ∀ i, B i) (hg : Function.Surjective g) (hk : RingHom.ker g = Ring.jacobson A) :
    ∃ I : ι → Ideal A, (∀ i, IsCoatom (I i)) ∧
      (∀ {i j}, Nonempty ((A ⧸ I i) ≃ₗ[A] (A ⧸ I j)) → i = j) ∧
      (∀ J : Ideal A, IsCoatom J → ∃ i, Nonempty ((A ⧸ J) ≃ₗ[A] (A ⧸ I i))) := by
  classical
  have hex (i : ι) : ∃ N : Ideal (B i), N.IsMaximal := by
    obtain ⟨N, hN, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (B i)) bot_ne_top
    exact ⟨N, hN⟩
  choose N hN using hex
  let gi := fun i => (Pi.evalRingHom B i).comp g
  let I := fun i => (N i).comap (gi i)
  have hgi (i : ι) : Function.Surjective (gi i) := (PiIdeal.evalRingHom_surjective i).comp hg
  refine ⟨I, fun i => (Ideal.comap_isMaximal_of_surjective (gi i) (hgi i) (H := hN i)).out,
    fun {i j} e => by
      by_contra hn
      exact different_coordinate_not_iso g hg hn (N i) (N j) (hN i).out e, ?_⟩
  intro J hJ
  have hJm : J.IsMaximal := ⟨hJ⟩
  have hK : RingHom.ker g ≤ J := hk ▸ Ring.jacobson_le_of_isMaximal J
  have hJcomap : (J.map g).comap g = J := by
    rw [Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hK]
  have hmap : IsCoatom (J.map g) := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective g hg hJm with h | h
    · exact False.elim (hJ.1 (by rw [← hJcomap, h, Ideal.comap_top]))
    · exact h.out
  obtain ⟨i, P, hP, heq⟩ := coatom_comap_eval (J.map g) hmap
  have hJ' : J = P.comap (gi i) := hJcomap.symm.trans (by rw [heq, Ideal.comap_comap])
  exact ⟨i, hJ'.symm ▸ same_coordinate_iso (gi i) (hgi i) P (N i) hP (hN i).out⟩

end SimpleFamilies

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D]
variable {ι : R →+* D}

private theorem simple_as_cyclic {A : Type u} [Ring A] (X : Type u) [AddCommGroup X]
    [Module A X] [IsSimpleModule A X] :
    ∃ M : Ideal A, IsCoatom M ∧ Nonempty ((A ⧸ M) ≃ₗ[A] X) := by
  have := IsSimpleModule.nontrivial A X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f := LinearMap.toSpanSingleton A X x
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
    exact IsSimpleModule.span_singleton_eq_top _ hx
  exact ⟨LinearMap.ker f, LinearMap.isCoatom_ker_of_surjective hf,
    ⟨LinearMap.quotKerEquivOfSurjective f hf⟩⟩

/-- Once the simple right modules are finitely presented, the reverse order
embedding of finitely generated ideals rules out a maximal non-finitely
generated right ideal. -/
theorem rightNoetherian_of_simple_finitePresentation [IsDomain R] [IsNoetherianRing R]
    (hι : Function.Injective ι) (ho : LeftOre Rᵐᵒᵖ)
    (hproj : P_71.right R)
    (hsimple : ∀ (M : Ideal Rᵐᵒᵖ), IsCoatom M →
      Module.FinitePresentation Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ M)) :
    IsNoetherianRing Rᵐᵒᵖ := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_contra hI
  let S : Set (Ideal Rᵐᵒᵖ) := {K | ¬ K.FG}
  obtain ⟨A, -, hA, hmax⟩ := zorn_le_nonempty₀ S (fun C hCS hchain J hJ => by
    refine ⟨sSup C, ?_, fun _ => le_sSup⟩
    rintro ⟨G, hG⟩
    obtain ⟨K, hKC, hGK⟩ : ∃ K ∈ C, (G : Set Rᵐᵒᵖ) ⊆ K := by
      refine hchain.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨J, hJ⟩ (fun _ hx => ?_)
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
      exact (Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hchain.directedOn).1
        (hG ▸ Submodule.subset_span hx)
    exact hCS hKC ⟨G, hG.trans (le_antisymm (le_sSup hKC) (hG ▸ Submodule.span_le.2 hGK)).symm⟩)
    I hI
  have hA0 : A ≠ ⊥ := by
    intro h
    exact hA (h ▸ Submodule.fg_bot)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA0
  have hau : a.unop ≠ 0 := fun h => ha0 (unop_injective (h.trans unop_zero.symm))
  let T : Set (Ideal R) := {L | ∃ B : Ideal Rᵐᵒᵖ, A < B ∧ L = Ψ ι a.unop B}
  have hAt : A < ⊤ := lt_top_iff_ne_top.mpr fun h => hA (h ▸ ⟨{1}, by simp⟩)
  obtain ⟨L, ⟨B, hAB, rfl⟩, hL⟩ :=
    (wellFounded_gt (α := Ideal R)).has_min T ⟨_, ⊤, hAt, rfl⟩
  have hBfg : B.FG := by
    by_contra hn
    exact hAB.not_ge (hmax hn hAB.le)
  have : Module.Projective Rᵐᵒᵖ B := hproj _ hBfg
  have hcov : ∀ C : Ideal Rᵐᵒᵖ, A < C → C ≤ B → B ≤ C := by
    intro C hAC hCB
    have hCfg : C.FG := by
      by_contra hn
      exact hAC.not_ge (hmax hn hAC.le)
    have : Module.Projective Rᵐᵒᵖ C := hproj _ hCfg
    have hle := Ψ_antitone (ι := ι) (a := a.unop) hCB
    have heq : Ψ ι a.unop B = Ψ ι a.unop C := by
      by_contra hn
      exact hL _ ⟨C, hAC, rfl⟩ (lt_of_le_of_ne hle hn)
    refine (le_Φ_Ψ (ι := ι) (a := a.unop) B).trans ?_
    rw [heq]
    exact Φ_Ψ_le hι ho hau (hAC.le ha)
  let K : Submodule Rᵐᵒᵖ B := Submodule.comap B.subtype A
  have hKmap : K.map B.subtype = A := by
    rw [show K = Submodule.comap B.subtype A from rfl, Submodule.map_comap_subtype,
      inf_eq_right.mpr hAB.le]
  have hK : IsCoatom K := by
    refine ⟨fun hk => hAB.ne ?_, fun Y hKY => ?_⟩
    · simpa [hk, Submodule.map_top, Submodule.range_subtype] using hKmap.symm
    · have hinj : StrictMono (Submodule.map B.subtype) :=
        (Submodule.map_strictMono_of_injective B.injective_subtype)
      have hYle : Y.map B.subtype ≤ B := by
        intro x hx
        obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hx
        exact hy ▸ y.property
      apply Submodule.map_injective_of_injective B.injective_subtype
      rw [Submodule.map_top, Submodule.range_subtype]
      exact hYle.antisymm (hcov _ (hKmap ▸ hinj hKY) hYle)
  let : IsSimpleModule Rᵐᵒᵖ (B ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  have : Module.FinitePresentation Rᵐᵒᵖ (B ⧸ K) := by
    obtain ⟨M, hM, ⟨e⟩⟩ := simple_as_cyclic (A := Rᵐᵒᵖ) (B ⧸ K)
    have := hsimple M hM
    exact Module.FinitePresentation.of_equiv e
  have : Module.Finite Rᵐᵒᵖ B := Module.Finite.iff_fg.mpr hBfg
  have hKfg : K.FG := by
    simpa [K] using Module.FinitePresentation.fg_ker K.mkQ K.mkQ_surjective
  exact hA (hKmap ▸ hKfg.map B.subtype)

private theorem phi_top (hι : Function.Injective ι) {a : R} (ha : a ≠ 0) :
    Φ ι a (⊤ : Ideal R) = Ideal.span {op a} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨r, hr⟩ := hy 1 (Submodule.mem_top)
    rw [map_one, one_mul] at hr
    have h : ι a * ι r = ι y.unop := by
      rw [hr, mul_inv_cancel_left₀ ((map_ne_zero_iff ι hι).2 ha)]
    exact Ideal.mem_span_singleton'.mpr ⟨op r, unop_injective (hι (by simpa [map_mul] using h))⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (op_mem_Φ hι ha _)

/-- The quotient by the denominator ideal inside a right fractional dual. -/
private abbrev Denominator (ι : R →+* D) (a : R) (L : Ideal R) :
    Submodule Rᵐᵒᵖ (Φ ι a L) :=
  Submodule.comap (Φ ι a L).subtype (Ideal.span {op a})

private abbrev DualCyclic (ι : R →+* D) (a : R) (L : Ideal R) :=
  (Φ ι a L) ⧸ Denominator ι a L

private theorem phi_covBy [IsDomain R] (hι : Function.Injective ι) (hl : LeftOre R) (hr : LeftOre Rᵐᵒᵖ)
    (hproj : P_71.right R) {a : R} (ha : a ≠ 0) {L : Ideal R}
    (hL : IsCoatom L) (haL : a ∈ L) [Module.Projective R L] :
    Ideal.span {op a} ⋖ Φ ι a L := by
  have hK : (Ideal.span {op a} : Ideal Rᵐᵒᵖ) < Φ ι a L := by
    rw [← phi_top hι ha]
    apply lt_of_le_of_ne (Φ_antitone le_top)
    intro h
    have hh : (⊤ : Ideal R) ≤ Ψ ι a (Φ ι a L) := h ▸ le_Ψ_Φ ⊤
    exact hL.1 (top_unique (hh.trans (Ψ_Φ_le hι hl ha haL)))
  refine ⟨hK, fun J haJ hJK => ?_⟩
  obtain ⟨y, hyJ, hy0⟩ := IsConcreteLE.exists_of_lt haJ
  let C : Ideal Rᵐᵒᵖ := Ideal.span {op a} ⊔ Ideal.span {y}
  have hC : C ≤ J := sup_le haJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hyJ)
  have hCa : op a ∈ C := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  have : Module.Projective Rᵐᵒᵖ C := hproj _ (Submodule.FG.sup ⟨{op a}, by simp⟩ ⟨{y}, by simp⟩)
  have hLΨ : L ≤ Ψ ι a C := le_Ψ_iff.mpr (hC.trans hJK.le)
  have hΨn : Ψ ι a C ≠ ⊤ := by
    intro h
    apply hy0
    have hyC : y ∈ C := Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [← phi_top hι ha, ← h]
    exact le_Φ_Ψ C hyC
  have heq : L = Ψ ι a C := by
    by_contra hn
    exact hΨn (hL.2 _ (lt_of_le_of_ne hLΨ hn))
  apply hJK.not_ge
  exact (heq ▸ Φ_Ψ_le hι hr ha hCa).trans hC

private theorem dualCyclic_properties [IsDomain R] (hι : Function.Injective ι)
    (hl : LeftOre R) (hr : LeftOre Rᵐᵒᵖ) (hproj : P_71.right R)
    {a : R} (ha : a ≠ 0) {L : Ideal R} (hL : IsCoatom L) (haL : a ∈ L)
    [Module.Projective R L] :
    (Φ ι a L).FG ∧ IsSimpleModule Rᵐᵒᵖ (DualCyclic ι a L) ∧
      Module.FinitePresentation Rᵐᵒᵖ (DualCyclic ι a L) := by
  have hc := phi_covBy hι hl hr hproj ha hL haL
  let K := Φ ι a L
  let N : Ideal Rᵐᵒᵖ := Ideal.span {op a}
  obtain ⟨y, hyK, hyN⟩ := IsConcreteLE.exists_of_lt hc.1
  have ht : N ⊔ Ideal.span {y} = K := by
    have hle : N ⊔ Ideal.span {y} ≤ K :=
      sup_le hc.1.le ((Ideal.span_singleton_le_iff_mem _).mpr hyK)
    by_contra hn
    have hlt : N < N ⊔ Ideal.span {y} := by
      refine lt_of_le_of_ne le_sup_left fun h => hyN ?_
      change y ∈ N
      exact h.symm ▸ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self y) :
        y ∈ N ⊔ Ideal.span {y})
    exact hc.2 hlt (lt_of_le_of_ne hle hn)
  have hNfg : N.FG := ⟨{op a}, by simp [N]⟩
  have hKfg : K.FG := ht ▸ Submodule.FG.sup hNfg ⟨{y}, by simp⟩
  let N' : Submodule Rᵐᵒᵖ K := Denominator ι a L
  have hmap : N'.map K.subtype = N := by
    change (Submodule.comap K.subtype N).map K.subtype = N
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hc.1.le]
  have hs : IsCoatom N' := by
    refine ⟨fun h => hc.1.ne ?_, fun Q hQ => ?_⟩
    · simpa [h, Submodule.map_top, Submodule.range_subtype] using hmap.symm
    · have hm : StrictMono (Submodule.map K.subtype) :=
        Submodule.map_strictMono_of_injective K.injective_subtype
      have hle : Q.map K.subtype ≤ K := by
        intro x hx
        obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hx
        exact hy ▸ y.property
      apply Submodule.map_injective_of_injective K.injective_subtype
      rw [Submodule.map_top, Submodule.range_subtype]
      exact le_antisymm hle (by_contra fun hn =>
        hc.2 (show N < Q.map K.subtype from hmap ▸ hm hQ)
          (lt_of_le_of_ne hle (fun h => hn h.ge)))
  have hN'fg : N'.FG := Submodule.fg_of_fg_map_injective K.subtype K.injective_subtype
    (hmap ▸ hNfg)
  have : Module.Finite Rᵐᵒᵖ K := Module.Finite.iff_fg.mpr hKfg
  have : Module.Projective Rᵐᵒᵖ K := hproj _ hKfg
  have : Module.FinitePresentation Rᵐᵒᵖ K := Module.finitePresentation_of_projective _ _
  refine ⟨hKfg, isSimpleModule_iff_isCoatom.mpr hs, ?_⟩
  exact (Module.FinitePresentation.fg_ker_iff N'.mkQ N'.mkQ_surjective).mp
    (by simpa using hN'fg)

private theorem left_iso_of_dual_iso [IsDomain R] (hι : Function.Injective ι)
    (hl : LeftOre R) (hr : LeftOre Rᵐᵒᵖ) {a : R} (ha : a ≠ 0)
    {L M : Ideal R} (hL : IsCoatom L) (hM : IsCoatom M) (haL : a ∈ L)
    [Module.Projective R L]
    [Module.Projective Rᵐᵒᵖ (Φ ι a L)] [Nontrivial (DualCyclic ι a L)]
    (f : DualCyclic ι a L ≃ₗ[Rᵐᵒᵖ] DualCyclic ι a M) :
    Nonempty ((R ⧸ M) ≃ₗ[R] (R ⧸ L)) := by
  let K := Φ ι a L
  let H := Φ ι a M
  let N := Denominator ι a L
  let N' := Denominator ι a M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N'.mkQ
    (f.toLinearMap ∘ₗ N.mkQ) N'.mkQ_surjective
  have hιop : Function.Injective (RingHom.op ι) := fun _ _ h =>
    unop_injective (hι (by simpa using congrArg unop h))
  obtain ⟨q', hq'⟩ := exists_mul_eq_of_linearMap (RingHom.op ι) hιop hr K
    (H.subtype ∘ₗ g)
  let q := q'.unop
  have hq (y : K) : ι (g y : Rᵐᵒᵖ).unop = q * ι (y : Rᵐᵒᵖ).unop :=
    congrArg unop (hq' y)
  have hq0 (y : K) : N'.mkQ (g y) = f (N.mkQ y) := LinearMap.congr_fun hg y
  let aK : K := ⟨op a, op_mem_Φ hι ha L⟩
  have hgden : (g aK : Rᵐᵒᵖ) ∈ Ideal.span {op a} := by
    change g aK ∈ N'
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hq0]
    rw [show N.mkQ aK = 0 from
      (Submodule.Quotient.mk_eq_zero N).mpr (Ideal.mem_span_singleton_self _), map_zero]
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp hgden
  let c := c'.unop
  have hqa : q * ι a = ι a * ι c := by
    calc
      q * ι a = ι (g aK : Rᵐᵒᵖ).unop := (hq aK).symm
      _ = ι a * ι c := by simpa [c, map_mul] using (congrArg (ι ∘ unop) hc').symm
  have hia : ι a ≠ 0 := (map_ne_zero_iff ι hι).2 ha
  have hqeq : q = ι a * ι c * (ι a)⁻¹ := by rw [← hqa, mul_inv_cancel_right₀ hia]
  have hpair (x : R) (y : K) :
      ι (x * c) * (ι a)⁻¹ * ι (y : Rᵐᵒᵖ).unop =
        ι x * (ι a)⁻¹ * ι (g y : Rᵐᵒᵖ).unop := by
    rw [hq, hqeq, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left₀ hia]
  have hc (x : R) (hx : x ∈ M) : x * c ∈ L := by
    apply Ψ_Φ_le hι hl ha haL
    intro y hy
    rw [hpair x ⟨y, hy⟩]
    exact (g ⟨y, hy⟩).property x hx
  let v : R →ₗ[R] R := LinearMap.toSpanSingleton R R c
  let w : (R ⧸ M) →ₗ[R] (R ⧸ L) :=
    M.liftQ (L.mkQ ∘ₗ v) (fun x hx =>
      (Submodule.Quotient.mk_eq_zero L).mpr (hc x hx))
  have hw : w ≠ 0 := by
    intro hz
    have hcL : c ∈ L := by
      have hh := LinearMap.congr_fun hz (M.mkQ 1)
      change L.mkQ (1 * c) = 0 at hh
      simpa using (Submodule.Quotient.mk_eq_zero L).mp hh
    have hgzero (y : K) : N'.mkQ (g y) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero N').mpr
      have hmem := y.property c hcL
      obtain ⟨r, hr⟩ := hmem
      change (g y : Rᵐᵒᵖ) ∈ Ideal.span {op a}
      refine Ideal.mem_span_singleton'.mpr ⟨op r, ?_⟩
      apply unop_injective
      apply hι
      rw [unop_mul, unop_op, unop_op, map_mul, hr, hq, hqeq]
      simp only [mul_assoc]
    obtain ⟨y, hy⟩ := exists_ne (0 : DualCyclic ι a L)
    obtain ⟨z, rfl⟩ := N.mkQ_surjective y
    exact hy (f.map_eq_zero_iff.mp ((hq0 z).symm.trans (hgzero z)))
  have : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM
  have : IsSimpleModule R (R ⧸ L) := isSimpleModule_iff_isCoatom.mpr hL
  exact ⟨LinearEquiv.ofBijective w ⟨w.injective_of_ne_zero hw, w.surjective_of_ne_zero hw⟩⟩

private theorem all_right_simple_fp [IsDomain R] (hι : Function.Injective ι)
    (hl : LeftOre R) (hr : LeftOre Rᵐᵒᵖ) (h70 : P_70.left R)
    (hproj : P_71.right R) (h24 : P_24 R) {a : R} (ha : a ≠ 0)
    (haJ : a ∈ Ring.jacobson R) :
    ∀ N : Ideal Rᵐᵒᵖ, IsCoatom N → Module.FinitePresentation Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) := by
  classical
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  obtain ⟨n, K, d, hK, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R := R ⧸ Ring.jacobson R)
  let B := fun i => Matrix (Fin (d i)) (Fin (d i)) (K i)
  let p := Ideal.Quotient.mk (Ring.jacobson R)
  let f : R →+* ∀ i, B i := e.toRingHom.comp p
  let g : Rᵐᵒᵖ →+* ∀ i, (B i)ᵐᵒᵖ := (RingEquiv.piMulOpposite B).toRingHom.comp (RingHom.op f)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  have hg : Function.Surjective g :=
    (RingEquiv.piMulOpposite B).surjective.comp fun x => by
      obtain ⟨y, hy⟩ := hf x.unop
      exact ⟨op y, unop_injective hy⟩
  have hfk : RingHom.ker f = Ring.jacobson R := by
    ext x
    change e (p x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hgk : RingHom.ker g = Ring.jacobson Rᵐᵒᵖ := by
    ext x
    change RingEquiv.piMulOpposite B (op (f x.unop)) = 0 ↔ _
    rw [map_eq_zero_iff _ (RingEquiv.piMulOpposite B).injective, op_eq_zero_iff,
      ← RingHom.mem_ker, hfk, TauCeti.Ring.mem_jacobson_mulOpposite_iff]
  have hBs (i : Fin n) : IsSimpleRing (B i) := by
    let := hd i
    dsimp [B]
    infer_instance
  have hBa (i : Fin n) : IsArtinianRing (B i) := by
    dsimp [B]
    infer_instance
  have hBs' (i : Fin n) : IsSimpleRing (B i)ᵐᵒᵖ := inferInstance
  have hBa' (i : Fin n) : IsArtinianRing (B i)ᵐᵒᵖ := by
    have : IsSemisimpleRing (B i)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr
      (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr (hBa i))
    infer_instance
  obtain ⟨L, hL, hLdist, -⟩ := simple_family f hf hfk
  obtain ⟨M, hM, -, hMall⟩ := simple_family g hg hgk
  have hLa (i : Fin n) : a ∈ L i := by
    have hm : (L i).IsMaximal := ⟨hL i⟩
    exact Ring.jacobson_le_of_isMaximal (L i) haJ
  have hD (i : Fin n) : (Φ ι a (L i)).FG ∧ IsSimpleModule Rᵐᵒᵖ (DualCyclic ι a (L i)) ∧
      Module.FinitePresentation Rᵐᵒᵖ (DualCyclic ι a (L i)) := by
    have : Module.Projective R (L i) := h70 (L i)
    exact dualCyclic_properties hι hl hr hproj ha (hL i) (hLa i)
  have hloc (i : Fin n) : ∃ j : Fin n,
      Nonempty (DualCyclic ι a (L i) ≃ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ M j)) := by
    have := (hD i).2.1
    obtain ⟨N, hN, ⟨eN⟩⟩ := simple_as_cyclic (A := Rᵐᵒᵖ) (DualCyclic ι a (L i))
    obtain ⟨j, ⟨eM⟩⟩ := hMall N hN
    exact ⟨j, ⟨eN.symm.trans eM⟩⟩
  choose χ hχ using hloc
  have hχinj : Function.Injective χ := by
    intro i j eij
    have hi := (hD i).2.1
    have : Nontrivial (DualCyclic ι a (L i)) := IsSimpleModule.nontrivial Rᵐᵒᵖ _
    have : Module.Projective R (L i) := h70 (L i)
    have : Module.Projective Rᵐᵒᵖ (Φ ι a (L i)) := hproj _ (hD i).1
    let eL := (hχ i).some.trans ((eij.symm ▸ hχ j).some).symm
    exact (hLdist (left_iso_of_dual_iso hι hl hr ha (hL i) (hL j) (hLa i) eL)).symm
  have hχsurj : Function.Surjective χ := Finite.surjective_of_injective hχinj
  intro N hN
  obtain ⟨j, ⟨eN⟩⟩ := hMall N hN
  obtain ⟨i, rfl⟩ := hχsurj j
  have := (hD i).2.2
  exact Module.FinitePresentation.of_equiv ((hχ i).some.trans eN.symm)

/-- A semilocal left hereditary two-sided Ore domain is right Noetherian. -/
theorem rightNoetherian (h69l : P_69.left R) (h69r : P_69.right R)
    (h24 : P_24 R) (h70 : P_70.left R) : P_64.right R := by
  have h71 : P_71.right R := T_100701 ⟨h24, fun I _ => h70 I⟩
  rcases eq_or_ne (Ring.jacobson R) ⊥ with hJ | hJ
  · have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
    have hR : IsSemisimpleRing R :=
      ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)).isSemisimpleRing
    have : IsSemisimpleRing Rᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hR
    change IsNoetherianRing Rᵐᵒᵖ
    infer_instance
  obtain ⟨a, haJ, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨hdom, ⟨hl⟩⟩ := h69l
  obtain ⟨hdom', ⟨hr⟩⟩ := h69r
  have : IsNoetherianRing R :=
    T_274_mirror ⟨OreDomainDistributive.P_85_left ⟨hl⟩, h70⟩
  let f : R →+* OreLocalization (nonZeroDivisors R) R := OreLocalization.numeratorRingHom
  have hf : Function.Injective f :=
    OreLocalization.numeratorHom_inj (R := R) (S := nonZeroDivisors R) (fun x hx => by
      rw [mem_nonZeroDivisorsLeft_iff]
      exact (mem_nonZeroDivisors_iff.mp hx).1)
  exact rightNoetherian_of_simple_finitePresentation hf (leftOre_of_oreSet hr) h71
    (all_right_simple_fp hf (leftOre_of_oreSet hl) (leftOre_of_oreSet hr) h70 h71 h24 ha haJ)

/-- Semilocal left hereditary two-sided Ore domains are right hereditary as well. -/
theorem rightHereditary (h69l : P_69.left R) (h69r : P_69.right R)
    (h24 : P_24 R) (h70 : P_70.left R) : P_70.right R := by
  have : IsNoetherianRing Rᵐᵒᵖ := rightNoetherian h69l h69r h24 h70
  exact fun I => T_100701 ⟨h24, fun J _ => h70 J⟩ I I.fg_of_isNoetherianRing

end SemilocalHereditaryOre

open SemilocalHereditaryOre in
/-- In a semilocal two-sided Ore domain, left heredity is equivalent to right
heredity together with right Noetherianity. -/
@[dart_ring_theorem]
theorem T_101434 {R : Type u} [Ring R] :
    (P_24 R ∧ P_69.left R ∧ P_69.right R ∧ P_70.left R) ↔
      (P_24 R ∧ P_69.left R ∧ P_69.right R ∧ P_70.right R ∧ P_64.right R) := by
  constructor
  · rintro ⟨h24, hl, hr, h70⟩
    exact ⟨h24, hl, hr, rightHereditary hl hr h24 h70, rightNoetherian hl hr h24 h70⟩
  · rintro ⟨h24, hl, hr, h70, _⟩
    have h24' : P_24 Rᵐᵒᵖ := P_24.symmetric h24
    have hl' : P_69.right Rᵐᵒᵖ := P_69.well_defined (RingEquiv.opOp R) hl
    have h70' := rightHereditary hr hl' h24' h70
    exact ⟨h24, hl, hr, P_70.well_defined (RingEquiv.opOp R).symm h70'⟩

/-- The opposite-ring form of `T_101434`. -/
theorem T_101434_right {R : Type u} [Ring R] :
    (P_24 R ∧ P_69.left R ∧ P_69.right R ∧ P_70.right R) ↔
      (P_24 R ∧ P_69.left R ∧ P_69.right R ∧ P_70.left R ∧ P_64.left R) := by
  constructor
  · rintro ⟨h24, hl, hr, hh⟩
    obtain ⟨_, _, _, hh', hn'⟩ := (T_101434 (R := Rᵐᵒᵖ)).mp
      ⟨P_24.symmetric h24, hr, P_69.well_defined (RingEquiv.opOp R) hl, hh⟩
    exact ⟨h24, hl, hr, P_70.well_defined (RingEquiv.opOp R).symm hh',
      P_64.well_defined (RingEquiv.opOp R).symm hn'⟩
  · rintro ⟨h24, hl, hr, hh, hn⟩
    exact ⟨h24, hl, hr, ((T_101434 (R := Rᵐᵒᵖ)).mpr
      ⟨P_24.symmetric h24, hr, P_69.well_defined (RingEquiv.opOp R) hl,
        P_70.well_defined (RingEquiv.opOp R) hh, P_64.well_defined (RingEquiv.opOp R) hn⟩).2.2.2⟩

end DartLean
