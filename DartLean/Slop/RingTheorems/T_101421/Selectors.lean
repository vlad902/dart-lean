module

public import DartLean.Slop.Annihilators.Rickart
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingTheorems.T_101421.InfiniteSplitting
public import DartLean.Slop.RingTheorems.T_101421.StrictGrowth
public import DartLean.Slop.Annihilators.HereditaryBaerOrthFinite
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.Modules.ProjectiveQuotientTransfer
public import DartLean.Slop.QuasiFrobenius.JohnsRing

@[expose] public section

/-! # Singular selectors in right extending rings -/

namespace DartLean.HereditaryCS

open MulOpposite

variable {R : Type*} [Ring R]

theorem nonsingular_of_finite (hR : IsLeftRickartRing R) (hfin : P_85.right R) :
    IsLeftNonsingular Rᵐᵒᵖ := by
  have horth : OrthogonallyFinite R := T_114 (Or.inr hfin)
  intro x hx
  obtain ⟨e, he, hann⟩ := (isRightBaerRing_of_isLeftRickartRing hR horth).isRightRickartRing x.unop
  have heop : IsIdempotentElem (op e) := congrArg op he.eq
  have hAnn : leftAnnihilator ({x} : Set Rᵐᵒᵖ) = Ideal.span {op e} := by
    ext y
    rw [mem_leftAnnihilator_singleton, TauCeti.mem_span_singleton_iff_mul_eq_self heop]
    exact ⟨fun hy => unop_injective ((hann y.unop).mp (congrArg unop hy)),
      fun hy => unop_injective ((hann y.unop).mpr (congrArg unop hy))⟩
  rw [hAnn] at hx
  have hcomp := isCompl_span_singleton_idempotent heop
  have hbot := Classical.not_not.mp (fun hn => hx _ hn hcomp.inf_eq_bot)
  have htop := hcomp.sup_eq_top
  rw [hbot, sup_bot_eq] at htop
  have hone : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({x} : Set Rᵐᵒᵖ) := by
    rw [hAnn, htop]
    exact Submodule.mem_top
  simpa using mem_leftAnnihilator_singleton.mp hone

private theorem span_mono {A : Type*} [Ring A] {e h : A} (hh : IsIdempotentElem h)
    (heh : e * h = e) : (Ideal.span {e} : Ideal A) ≤ Ideal.span {h} :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hh).mpr heh))

/-- The selector acts exactly at one end of the family. Its errors at the other end
belong to the singular ideal. -/
private theorem exists_selector (hcs : IsCSRing Rᵐᵒᵖ)
    {h : R} (hh : IsIdempotentElem h) (e : ℕ → R) (he : OrthogonalIdempotents e)
    (heh : ∀ i, h * e i = e i ∧ e i * h = e i) (s : Set ℕ) :
    ∃ g : R, IsIdempotentElem g ∧ h * g = g ∧ g * h = g ∧
      (∀ j, j ∉ s → g * e j = e j) ∧ (∀ i, i ∈ s → op (e i * g) ∈ singularIdeal Rᵐᵒᵖ) := by
  let N : Ideal Rᵐᵒᵖ := ⨆ j, ⨆ (_ : j ∉ s), Ideal.span {op (e j)}
  have hhop : IsIdempotentElem (op h) := congrArg op hh.eq
  have hN : N ≤ Ideal.span {op h} :=
    iSup₂_le fun j _ => span_mono hhop (congrArg op (heh j).1)
  obtain ⟨g, hg, hgh, hhg, hcl⟩ := exists_cs_in_summand hcs hhop hN
  refine ⟨g.unop, congrArg unop hg.eq, congrArg unop hhg, congrArg unop hgh, ?_, ?_⟩
  · intro j hj
    have hm : op (e j) ∈ N := (le_iSup₂ (f := fun j (_ : j ∉ s) =>
      (Ideal.span {op (e j)} : Ideal Rᵐᵒᵖ)) j hj) (Ideal.mem_span_singleton_self _)
    exact congrArg unop ((TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hcl.le hm))
  · intro i hi
    change g * op (e i) ∈ singularIdeal Rᵐᵒᵖ
    apply mem_singularIdeal.mpr
    have hc := isCompl_span_singleton_idempotent hg
    refine IsEssential.mono ?_ (isEssentialIn_top_iff.mp (hc.sup_eq_top ▸ hcl.sup_right hc.disjoint))
    rw [sup_le_iff]
    constructor
    · refine iSup₂_le fun j hj => Ideal.span_le.mpr ?_
      rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_leftAnnihilator_singleton, ← mul_assoc]
      have hm : op (e j) ∈ N := (le_iSup₂ (f := fun j (_ : j ∉ s) =>
        (Ideal.span {op (e j)} : Ideal Rᵐᵒᵖ)) j hj) (Ideal.mem_span_singleton_self _)
      rw [(TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hcl.le hm)]
      exact congrArg op (he.ortho (fun h => hj (h.symm ▸ hi)))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_leftAnnihilator_singleton, ← mul_assoc, sub_mul, one_mul, hg.eq, sub_self, zero_mul]

/-- Osofsky's obstruction forces some selector error to survive in a hereditary image. -/
private theorem exists_selector_error {C : Type*} [Ring C]
    (π : R →+* C) (hC : ∀ L : Ideal C, Module.Projective C L)
    (hcs : IsCSRing Rᵐᵒᵖ) {h : R} (hh : IsIdempotentElem h)
    (e : ℕ → R) (he : OrthogonalIdempotents e)
    (heh : ∀ i, h * e i = e i ∧ e i * h = e i) (hne : ∀ i, π (e i) ≠ 0) :
    ∃ p g : R, IsIdempotentElem p ∧ IsIdempotentElem g ∧
      h*p=p ∧ p*h=p ∧ h*g=g ∧ g*h=g ∧
      op (p*g) ∈ singularIdeal Rᵐᵒᵖ ∧ π (p*g) ≠ 0 := by
  classical
  choose g hg hhg hgh hgfix hgZ using exists_selector hcs hh e he heh
  by_contra! hn
  have herr (s : Set ℕ) (i : ℕ) (hi : i ∈ s) : π (e i * g s) = 0 :=
    hn _ _ (he.idem i) (hg s) (heh i).1 (heh i).2 (hhg s) (hgh s) (hgZ s i hi)
  have horth : OrthogonalIdempotents (π ∘ e) := by
    constructor
    · intro i
      change π (e i) * π (e i) = π (e i)
      rw [← map_mul, (he.idem i).eq]
    · intro i j hij
      change π (e i) * π (e j) = 0
      rw [← map_mul, he.ortho hij, map_zero]
  let f (s : Set ℕ) := π (h - g s)
  have hf₁ (s : Set ℕ) (i : ℕ) (hi : i ∈ s) : π (e i) * f s = π (e i) := by
    dsimp [f]
    rw [← map_mul, mul_sub, (heh i).2, map_sub, herr s i hi, sub_zero]
  have hf₂ (s : Set ℕ) (j : ℕ) (hj : j ∉ s) : f s * π (e j) = 0 := by
    dsimp [f]
    rw [← map_mul, sub_mul, (heh j).1, hgfix s j hj, sub_self, map_zero]
  obtain ⟨M, _, _, ι, hι, hM⟩ := exists_injective_embedding (R := C) C
  exact OsofskyHered.false_of_injective_quotient (π ∘ e) horth hne f hf₁ hf₂ ι hι
    (injective_quotient_of_forall_projective_ideal hC hM _)

private def rightSingular (R : Type*) [Ring R] : Ideal R :=
  (singularIdeal Rᵐᵒᵖ).unop.asIdeal

private instance : (rightSingular R).IsTwoSided := by
  unfold rightSingular
  infer_instance

private theorem mem_rightSingular {x : R} :
    x ∈ rightSingular R ↔ op x ∈ singularIdeal Rᵐᵒᵖ :=
  TwoSidedIdeal.mem_asIdeal.trans TwoSidedIdeal.mem_unop_iff

private theorem eq_zero_of_singular_idempotent {A : Type*} [Ring A] {e : A}
    (he : IsIdempotentElem e) (hZ : e ∈ singularIdeal A) : e = 0 := by
  have hAnn : leftAnnihilator ({e} : Set A) = Ideal.span {1-e} := by
    simpa using leftAnnihilator_singleton_one_sub he.one_sub
  have hess := mem_singularIdeal.mp hZ
  rw [hAnn] at hess
  by_contra hne
  exact hess (Ideal.span {e}) (fun hb => hne (Ideal.span_singleton_eq_bot.mp hb))
    (isCompl_span_singleton_idempotent he).symm.inf_eq_bot

private theorem exists_orthogonal_in_summand (hcs : IsCSRing Rᵐᵒᵖ) {h : R}
    (hh : IsIdempotentElem h) (hinf : InfiniteIn (Ideal.span {op h})) :
    ∃ e : ℕ → R, OrthogonalIdempotents e ∧ (∀ n, h*e n=e n ∧ e n*h=e n) ∧
      ∀ n, InfiniteIn (Ideal.span {op (e n)}) := by
  obtain ⟨e, he, hbelow, hinf'⟩ :=
    exists_infinite_orthogonal_in_summand hcs (congrArg op hh.eq) hinf
  exact ⟨fun n => (e n).unop,
    ⟨fun n => congrArg unop (he.idem n).eq,
      fun i j hij => congrArg unop (he.ortho hij.symm)⟩,
    fun n => ⟨congrArg unop (hbelow n).2, congrArg unop (hbelow n).1⟩, hinf'⟩

private theorem ne_zero_of_infinite {h : R} (hinf : InfiniteIn (Ideal.span {op h})) :
    h ≠ 0 := by
  rintro rfl
  exact hinf.ne_bot (Ideal.span_singleton_eq_bot.mpr rfl)

private theorem inf_not_mem_annihilator (hR : IsLeftHereditaryRing R) (hcs : IsCSRing Rᵐᵒᵖ)
    {h : R} (hh : IsIdempotentElem h) (hinf : InfiniteIn (Ideal.span {op h})) :
    h ∉ rightAnnihilatorIdeal (rightSingular R) := by
  intro hF
  obtain ⟨e, he, heh, heInf⟩ := exists_orthogonal_in_summand hcs hh hinf
  obtain ⟨p, g, _, _, _, hph, _, hgh, hZ, hne⟩ :=
    exists_selector_error (RingHom.id R) hR hcs hh e he heh
      (fun n => ne_zero_of_infinite (heInf n))
  exact hne (by simpa [mul_assoc, hgh] using hF (p*g) (mem_rightSingular.mpr hZ))

/-- The quotient by the right annihilator of the right singular ideal is left hereditary.
A left support of any kernel element stays in the kernel and factors the element there. -/
private theorem quotient_hereditary (hR : IsLeftHereditaryRing R) :
    let F := rightAnnihilatorIdeal (rightSingular R)
    ∀ L : Ideal (R ⧸ F), Module.Projective (R ⧸ F) L := by
  let F := rightAnnihilatorIdeal (rightSingular R)
  let π := Ideal.Quotient.mk F
  refine ProjQuot.forall_projective_of_surjective π Ideal.Quotient.mk_surjective ?_ hR
  intro a ha
  obtain ⟨e, _, _, _, hea, hann⟩ :=
    exists_left_support_le_of_isLeftRickartRing (isLeftRickartRing_of_isLeftHereditaryRing hR)
      (d := 1) IsIdempotentElem.one (one_mul a)
  have he : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (fun z hz => (hann z).mp (Ideal.Quotient.eq_zero_iff_mem.mp ha z hz))
  exact Submodule.subset_span ⟨e, a, he, ha, hea.symm⟩

/-- An infinite summand has a singular element mapping out of the complementary summand
with left support still of infinite uniform dimension. -/
theorem exists_singular_edge (hR : IsLeftHereditaryRing R) (hcs : IsCSRing Rᵐᵒᵖ)
    {h : R} (hh : IsIdempotentElem h) (hinf : InfiniteIn (Ideal.span {op h})) :
    ∃ k b : R, IsIdempotentElem k ∧ h*k=k ∧ k*h=k ∧
      InfiniteIn (Ideal.span {op k}) ∧ k ≠ h ∧ op b ∈ singularIdeal Rᵐᵒᵖ ∧
      k*b=b ∧ b*(h-k)=b ∧ (∀ x : R, x*b=0 ↔ x*k=0) := by
  let F := rightAnnihilatorIdeal (rightSingular R)
  let π := Ideal.Quotient.mk F
  obtain ⟨e, he, heh, heInf⟩ := exists_orthogonal_in_summand hcs hh hinf
  obtain ⟨p, g, hp, hg, hhp, hph, hhg, hgh, haZ, haπ⟩ :=
    exists_selector_error π (quotient_hereditary hR) hcs hh e he heh
      (fun n h => inf_not_mem_annihilator hR hcs (he.idem n) (heInf n)
        (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let a := p*g
  let f := h-g
  let b := f*a
  have hf : IsIdempotentElem f := sub_idem hh hg hhg hgh
  have hha : h*a=a := by dsimp [a]; rw [← mul_assoc, hhp]
  have hah : a*h=a := by dsimp [a]; rw [mul_assoc, hgh]
  have hpa : p*a=a := by dsimp [a]; rw [← mul_assoc, hp.eq]
  have hag : a*g=a := by dsimp [a]; rw [mul_assoc, hg.eq]
  have hfg : f*g=0 := by dsimp [f]; rw [sub_mul, hhg, hg.eq, sub_self]
  have hgf : g*f=0 := by dsimp [f]; rw [mul_sub, hgh, hg.eq, sub_self]
  have hfh : f*h=f := by dsimp [f]; rw [sub_mul, hh.eq, hgh]
  have hhf : h*f=f := by dsimp [f]; rw [mul_sub, hh.eq, hhg]
  have hbZ : op b ∈ singularIdeal Rᵐᵒᵖ :=
    (singularIdeal Rᵐᵒᵖ).mul_mem_right _ _ haZ
  have hbF : b ∉ F := by
    intro hbF
    have hpF : p*b ∈ F := F.mul_mem_left p hbF
    have hab : p*b = a-a*a := by
      change p*((h-g)*a)=_
      rw [sub_mul, hha, mul_sub, hpa, ← mul_assoc p g a]
    rw [hab] at hpF
    have hv := hpF a (mem_rightSingular.mpr haZ)
    rw [mul_sub, sub_eq_zero] at hv
    have hAA : IsIdempotentElem (a*a) := by
      change a*a*(a*a)=a*a
      calc a*a*(a*a) = a*(a*(a*a)) := by rw [mul_assoc]
        _ = a*a := by rw [← hv, ← hv]
    have hA0 : a*a=0 := congrArg unop
      (eq_zero_of_singular_idempotent (congrArg op hAA.eq)
        ((singularIdeal Rᵐᵒᵖ).mul_mem_right _ _ haZ))
    rw [hA0, sub_zero] at hpF
    exact haπ (Ideal.Quotient.eq_zero_iff_mem.mpr hpF)
  have hfb : f*b=b := by dsimp [b]; rw [← mul_assoc, hf.eq]
  have hbg : b*g=b := by dsimp [b]; rw [mul_assoc, hag]
  have hbh : b*h=b := by dsimp [b]; rw [mul_assoc, hah]
  obtain ⟨k, hk, hfk, hkf, hkb, hann⟩ :=
    exists_left_support_le_of_isLeftRickartRing (isLeftRickartRing_of_isLeftHereditaryRing hR)
      hf hfb
  have hhk : h*k=k := by calc h*k = h*(f*k) := by rw [hfk]
                            _ = k := by rw [← mul_assoc, hhf, hfk]
  have hkh : k*h=k := by calc k*h = (k*f)*h := by rw [hkf]
                            _ = k := by rw [mul_assoc, hfh, hkf]
  have hgk : g*k=0 := by calc g*k = g*(f*k) := by rw [hfk]
                            _ = 0 := by rw [← mul_assoc, hgf, zero_mul]
  have hbk : b*k=0 := by calc b*k = (b*g)*k := by rw [hbg]
                            _ = 0 := by rw [mul_assoc, hgk, mul_zero]
  have hkF : k ∉ F := fun h => hbF (hkb ▸ F.mul_mem_right b h)
  have hkinf : InfiniteIn (Ideal.span {op k}) := by
    change ¬ (∀ z ∈ rightSingular R, z*k=0) at hkF
    push Not at hkF
    obtain ⟨z, hz, hz0⟩ := hkF
    exact infiniteIn_of_singular_mul_ne_zero (isLeftRickartRing_of_isLeftHereditaryRing hR)
      (mem_rightSingular.mp hz) hk hz0
  have hkhne : k ≠ h := by
    intro hk_eq
    have hg0 : g = 0 := by simpa [hk_eq, hgh] using hgk
    exact haπ (by simp [π, hg0])
  exact ⟨k, b, hk, hhk, hkh, hkinf, hkhne, hbZ, hkb,
    by rw [mul_sub, hbh, hbk, sub_zero], hann⟩

end DartLean.HereditaryCS
