module

public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.ChainConditions.LocalIdempotents

@[expose] public section

/-! # CS descends to the Jacobson quotient of a semiregular ring -/

namespace DartLean

open CleanContinuous

universe u
variable {R : Type u} [Ring R]

private theorem mul_eq_of_mem_span {e x : R} (he : IsIdempotentElem e)
    (hx : x ∈ Ideal.span {e}) : x * e = x :=
  (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx

section PairSplitting

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

private theorem split_spans_of_disjoint_quotient
    (hreg : IsVonNeumannRegular (R ⧸ J)) {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hdisj : Disjoint (Ideal.span {π e}) (Ideal.span {π f})) :
    Disjoint (Ideal.span {e}) (Ideal.span {f}) ∧
      ∃ g, IsIdempotentElem g ∧ Ideal.span {e} ⊔ Ideal.span {f} = Ideal.span {g} := by
  obtain ⟨T, hT⟩ : ∃ T : Ideal (R ⧸ J),
      IsCompl (Ideal.span {π e} ⊔ Ideal.span {π f}) T :=
    exists_isCompl_of_fg hreg ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  have hcompl : IsCompl (Ideal.span {π e}) (Ideal.span {π f} ⊔ T) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨b, hb, n, hn, rfl⟩ := Submodule.mem_sup.mp hx'
      have hnS : n ∈ Ideal.span {π e} ⊔ Ideal.span {π f} := by
        simpa using (Ideal.span {π e} ⊔ Ideal.span {π f}).sub_mem
          (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hb)
      have hn0 : n = 0 := (Submodule.disjoint_def.mp hT.disjoint) n hnS hn
      rw [hn0, add_zero] at hx ⊢
      exact (Submodule.disjoint_def.mp hdisj) b hx hb
    · rw [codisjoint_iff, ← sup_assoc]
      exact hT.sup_eq_top
  obtain ⟨rbar, -, hrbare, hrbarfix, hrbarzero⟩ := exists_proj_of_isCompl hcompl
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective rbar
  let t := (1 - f) * r * e
  have ht : π t = rbar := by
    have hfr : π f * rbar = 0 :=
      hrbarzero _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
    rw [show π t = (1 - π f) * π r * π e by simp [t], hr, sub_mul, one_mul, hfr,
      sub_zero, mul_eq_of_mem_span (he.map π) hrbare]
  have hte : t * e = t := by dsimp [t]; rw [mul_assoc, he.eq]
  have hft : f * t = 0 := by
    dsimp [t]
    rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hf.eq, sub_self, zero_mul, zero_mul]
  let a := e - e * t
  have ha : a ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [a, ht, hrbarfix _ (Ideal.mem_span_singleton_self (π e))]
  obtain ⟨b, -, hbe, hb, -⟩ := exists_corner_inv_sub_of_mem_jacobson he
    (a := a) (by dsimp [a]; rw [mul_sub, he.eq, ← mul_assoc, he.eq])
    (by dsimp [a]; rw [sub_mul, he.eq, mul_assoc, hte]) ha
  let p := t * b
  have hep : e * p = e := by
    simpa only [p, a, sub_sub_cancel, mul_assoc] using hb
  have hfp : f * p = 0 := by dsimp only [p]; rw [← mul_assoc, hft, zero_mul]
  have hpe : p * e = p := by dsimp only [p]; rw [mul_assoc, hbe]
  have hp : p ∈ (Ideal.span {e} : Ideal R) :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hpe
  have hfixE : ∀ x ∈ (Ideal.span {e} : Ideal R), x * p = x := by
    intro x hx
    calc x * p = (x * e) * p := by rw [mul_eq_of_mem_span he hx]
      _ = x := by rw [mul_assoc, hep, mul_eq_of_mem_span he hx]
  have hkillF : ∀ x ∈ (Ideal.span {f} : Ideal R), x * p = 0 := by
    intro x hx
    calc x * p = (x * f) * p := by rw [mul_eq_of_mem_span hf hx]
      _ = 0 := by rw [mul_assoc, hfp, mul_zero]
  refine ⟨Submodule.disjoint_def.mpr fun x hxe hxf => (hfixE x hxe).symm.trans
    (hkillF x hxf), ?_⟩
  let g := p + (1 - p) * f
  have hgmem : g ∈ (Ideal.span {e} ⊔ Ideal.span {f} : Ideal R) :=
    Submodule.mem_sup.mpr ⟨p, hp, (1 - p) * f,
      (Ideal.span {f}).mul_mem_left _ (Ideal.mem_span_singleton_self _), rfl⟩
  have heg : e * g = e := by
    change e * (p + (1 - p) * f) = e
    rw [mul_add, hep, ← mul_assoc e, mul_sub, mul_one, hep, sub_self, zero_mul, add_zero]
  have hfg : f * g = f := by
    change f * (p + (1 - p) * f) = f
    rw [mul_add, hfp, ← mul_assoc f, mul_sub, mul_one, hfp, sub_zero, hf.eq, zero_add]
  have hgfix : ∀ x ∈ (Ideal.span {e} ⊔ Ideal.span {f} : Ideal R), x * g = x := by
    intro x hx
    obtain ⟨y, hye, z, hzf, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    congr 1
    · calc y * g = (y * e) * g := by rw [mul_eq_of_mem_span he hye]
        _ = y := by rw [mul_assoc, heg, mul_eq_of_mem_span he hye]
    · calc z * g = (z * f) * g := by rw [mul_eq_of_mem_span hf hzf]
        _ = z := by rw [mul_assoc, hfg, mul_eq_of_mem_span hf hzf]
  have hg : IsIdempotentElem g := hgfix g hgmem
  exact ⟨g, hg, le_antisymm (fun x hx => (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr
    (hgfix x hx)) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgmem))⟩

end PairSplitting

/-- A semiregular left CS ring has a left CS Jacobson quotient. Disjoint principal
summands of the regular quotient lift to disjoint summands with split sum by correcting
a lifted retraction. A maximal directed union of such lifted summands then gives the
desired essential closure downstairs. -/
theorem isCSRing_quotient_jacobson_of_isSemiregularRing (hcs : IsCSRing R)
    (hsemi : IsSemiregularRing R) :
    IsCSRing (R ⧸ Ring.jacobson R) := by
  classical
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing hsemi
  have hns : IsLeftNonsingular (R ⧸ Ring.jacobson R) :=
    isLeftNonsingular_of_isVonNeumannRegular hreg
  have hmksurj : Function.Surjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    Ideal.Quotient.mk_surjective
  intro Tq
  -- a maximal directed set of idempotents whose images sit inside `Tq`
  obtain ⟨S, T', Timg, hSmax, hmemT', hTimgdef, hTimg_le, hlift_disj⟩ :=
    exists_maximal_directed_idempotents_of_quotient (R := R) Tq
      (fun e f he hf h => (split_spans_of_disjoint_quotient (e := e) (f := f) hreg he hf h).1)
  obtain ⟨-, hSid, -⟩ := hSmax.prop
  -- C1 upstairs
  obtain ⟨D, ⟨D', hD⟩, hDess⟩ := hcs T'
  obtain ⟨π, hπ, hDπ⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  rw [hDπ] at hDess
  have hπq : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) π) := by
    change _ * _ = _
    rw [← map_mul, hπ.eq]
  -- every nonzero left ideal of the regular ring `R ⧸ J` contains a nonzero principal summand
  have hidem : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      ∃ e : R ⧸ Ring.jacobson R, IsIdempotentElem e ∧ e ≠ 0 ∧ Ideal.span {e} ≤ K := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨e, he, -, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
    refine ⟨e, he, ?_, ?_⟩
    · intro h0
      rw [h0] at hspan
      have hbot : (Ideal.span {x} : Ideal (R ⧸ Ring.jacobson R)) = ⊥ := by
        rw [hspan]
        simp
      exact hx0 (Ideal.span_singleton_eq_bot.mp hbot)
    · rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hxK
  -- maximality: the image of `T'` is essential in `Tq`
  have hTimg_ess : IsEssentialIn Timg Tq := by
    refine ⟨hTimg_le, fun K hK hK0 hcon => ?_⟩
    obtain ⟨e, he, he0, heK⟩ := hidem K hK0
    -- lift `e` to an idempotent of `R`
    obtain ⟨y, hy⟩ := hmksurj e
    obtain ⟨η, hη, hηe⟩ := liftRad_of_isSemiregularRing hsemi y (by rw [hy]; exact he)
    rw [hy] at hηe
    have hdisjimg : Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg := by
      rw [hηe, disjoint_comm, disjoint_iff]
      refine le_antisymm (fun x hx => ?_) bot_le
      have : x ∈ Timg ⊓ K := ⟨hx.1, heK hx.2⟩
      rw [hcon] at this
      exact this
    exact false_of_maximal_directed_idempotents hSmax hmemT' hlift_disj hη he0 hηe hK heK hdisjimg
      (fun g hg => by
        have hgimg : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
            Ideal (R ⧸ Ring.jacobson R)) ≤ Timg := by
          rw [Ideal.span_le, Set.singleton_subset_iff, hTimgdef]
          exact Ideal.mem_map_of_mem _ ((hmemT' g).mpr ⟨g, hg, Ideal.mem_span_singleton_self g⟩)
        exact (split_spans_of_disjoint_quotient hreg (hSid g hg).1 hη
          (hdisjimg.symm.mono_left hgimg)).2)
  -- the image of `T'` is essential in `R̄ ∙ π̄`
  have hTimg_le_π : Timg ≤ Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π} := by
    rw [hTimgdef, Ideal.map_le_iff_le_comap]
    intro x hx
    have : x ∈ (Ideal.span {π} : Ideal R) := hDess.le hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
    rw [smul_eq_mul]
    simp only [Ideal.mem_comap, map_mul]
    exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _)
  have hTimg_ess_π : IsEssentialIn Timg
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π}) := by
    refine ⟨hTimg_le_π, fun K hK hK0 hcon => ?_⟩
    obtain ⟨e, he, he0, heK⟩ := hidem K hK0
    have heπ : e * Ideal.Quotient.mk (Ring.jacobson R) π = e :=
      mul_eq_of_mem_span hπq (hK (heK (Ideal.mem_span_singleton_self e)))
    -- Replace e by the idempotent projection into the actual corner downstairs.
    let f := Ideal.Quotient.mk (Ring.jacobson R) π * e
    have hf : IsIdempotentElem f := by
      change f * f = f
      dsimp [f]
      rw [mul_assoc, ← mul_assoc e, heπ, he.eq]
    have hfπ : f * Ideal.Quotient.mk (Ring.jacobson R) π = f := by
      dsimp [f]
      rw [mul_assoc, heπ]
    have hπf : Ideal.Quotient.mk (Ring.jacobson R) π * f = f := by
      dsimp [f]
      rw [← mul_assoc, hπq.eq]
    have hspanfe : (Ideal.span {f} : Ideal (R ⧸ Ring.jacobson R)) = Ideal.span {e} := by
      rw [le_antisymm_iff, Ideal.span_le, Ideal.span_le, Set.singleton_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨(TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by
        dsimp [f]
        rw [mul_assoc, he.eq]),
        (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (by
          dsimp [f]
          rw [← mul_assoc, heπ, he.eq])⟩
    let w : (hπ.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
      ⟨f, (Subsemigroup.mem_corner_iff hπq).mpr ⟨hπf, hfπ⟩⟩
    obtain ⟨y, hy⟩ := Corner.quotHom_surjective hπ w
    obtain ⟨a, ha, hay⟩ := liftRad_of_isSemiregularRing (hsemi.corner hπ) y (by
      have hw : IsIdempotentElem w := Subtype.ext hf.eq
      apply (Corner.quotJacobsonEquiv hπ).injective
      rw [map_mul]
      change Corner.quotHom hπ y * Corner.quotHom hπ y = Corner.quotHom hπ y
      rw [hy, hw.eq])
    let η : R := a.val
    have hη : IsIdempotentElem η := congrArg Subtype.val ha.eq
    have hηe : Ideal.Quotient.mk (Ring.jacobson R) η = f := by
      have hq := congrArg (Corner.quotJacobsonEquiv hπ) hay
      change Corner.quotHom hπ a = Corner.quotHom hπ y at hq
      rw [hy] at hq
      exact congrArg Subtype.val hq
    have hdisjimg : Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg := by
      rw [hηe, hspanfe, disjoint_comm, disjoint_iff]
      refine le_antisymm (fun x hx => ?_) bot_le
      have : x ∈ Timg ⊓ K := ⟨hx.1, heK hx.2⟩
      rw [hcon] at this
      exact this
    have hmiss : Disjoint (Ideal.span {η} : Ideal R) T' := hlift_disj η hη hdisjimg
    have hsub : (Ideal.span {η} : Ideal R) ≤ Ideal.span {π} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hπ).mpr (Corner.val_mul hπ a)
    have hzero : (Ideal.span {η} : Ideal R) = ⊥ := by
      by_contra hne
      exact hDess.2 _ hsub hne (disjoint_iff.mp hmiss.symm)
    have hη0 : η = 0 := Ideal.span_singleton_eq_bot.mp hzero
    apply he0
    have hf0 : f = 0 := by rw [← hηe, hη0, map_zero]
    simpa [hf0] using (Ideal.span_singleton_eq_bot.mp (hspanfe.symm.trans
      (Ideal.span_singleton_eq_bot.mpr hf0)) : e = 0)
  -- `Tq ⊆ R̄ ∙ π̄`, by nonsingularity of the regular ring `R ⧸ J`
  have hTq_le : Tq ≤ Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π} := by
    intro t ht
    have h1 : IsEssentialIn (Ideal.span {t} ⊓ Timg) (Ideal.span {t}) :=
      hTimg_ess.inf_of_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact ht)
    have h2 : IsEssentialIn (Ideal.span {t} ⊓
        Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π}) (Ideal.span {t}) :=
      h1.mono_left (inf_le_inf_left _ hTimg_le_π) inf_le_left
    -- `l(t * (1 - π̄))` is essential
    have hess : IsEssential (leftAnnihilator
        {t * (1 - Ideal.Quotient.mk (Ring.jacobson R) π)}) := by
      refine IsEssential.mono ?_ (isEssential_comap_of_isEssentialIn
        (LinearMap.mulRight (R ⧸ Ring.jacobson R) t) h2
        (fun x => Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self t)))
      intro r hr
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply] at hr
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hr.2
      simp only [mem_leftAnnihilator_singleton]
      rw [← mul_assoc, ← hs, smul_eq_mul, mul_assoc, mul_sub, mul_one, hπq.eq, sub_self,
        mul_zero]
    have := hns _ hess
    have ht' : t = t * Ideal.Quotient.mk (Ring.jacobson R) π := by
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this
    rw [ht']
    exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _)
  exact ⟨Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π},
    ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hπq⟩,
    hTimg_ess_π.mono_left hTimg_ess.le hTq_le⟩

end DartLean
