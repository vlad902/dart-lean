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
  obtain ⟨S, hSmax⟩ : ∃ S : Set R, Maximal (fun S : Set R => (0 : R) ∈ S ∧
      (∀ g ∈ S, IsIdempotentElem g ∧
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} : Ideal (R ⧸ Ring.jacobson R)) ≤ Tq) ∧
      DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S) S := by
    apply zorn_subset (Set.ofPred _)
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{0}, ⟨rfl, ?_, ?_⟩, by simp⟩
      · intro g hg
        rw [Set.mem_singleton_iff] at hg
        subst hg
        refine ⟨by change (0 : R) * 0 = 0; rw [mul_zero], ?_⟩
        simp
      · intro g hg h hh
        exact ⟨g, hg, le_refl _, by rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh]⟩
    · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s, hs⟩ := hne
        exact ⟨s, hs, (hc hs).1⟩
      · rintro g ⟨s, hs, hgs⟩
        exact (hc hs).2.1 g hgs
      · rintro g ⟨s, hs, hgs⟩ h ⟨t, ht, hht⟩
        rcases eq_or_ne s t with rfl | hne2
        · obtain ⟨k, hk, h1, h2⟩ := (hc hs).2.2 g hgs h hht
          exact ⟨k, ⟨s, hs, hk⟩, h1, h2⟩
        · rcases hchain hs ht hne2 with hst | hts
          · obtain ⟨k, hk, h1, h2⟩ := (hc ht).2.2 g (hst hgs) h hht
            exact ⟨k, ⟨t, ht, hk⟩, h1, h2⟩
          · obtain ⟨k, hk, h1, h2⟩ := (hc hs).2.2 g hgs h (hts hht)
            exact ⟨k, ⟨s, hs, hk⟩, h1, h2⟩
  obtain ⟨h0S, hSid, hSdir⟩ := hSmax.prop
  -- the directed union `T'` and its image
  set T' : Ideal R := sSup ((fun g : R => (Ideal.span {g} : Ideal R)) '' S) with hT'def
  have hdirSet : DirectedOn (· ≤ ·) ((fun g : R => (Ideal.span {g} : Ideal R)) '' S) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk, hgk, hhk⟩ := hSdir g hg h hh
    exact ⟨Ideal.span {k}, ⟨k, hk, rfl⟩, hgk, hhk⟩
  have hne_img : ((fun g : R => (Ideal.span {g} : Ideal R)) '' S).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ h0S⟩
  have hmemT' : ∀ x : R, x ∈ T' ↔ ∃ g ∈ S, x ∈ (Ideal.span {g} : Ideal R) := by
    intro x
    rw [hT'def, Submodule.mem_sSup_of_directed hne_img hdirSet]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hx⟩
      exact ⟨g, hg, hx⟩
    · rintro ⟨g, hg, hx⟩
      exact ⟨Ideal.span {g}, ⟨g, hg, rfl⟩, hx⟩
  set Timg : Ideal (R ⧸ Ring.jacobson R) :=
    Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) T' with hTimgdef
  have hTimg_le : Timg ≤ Tq := by
    rw [hTimgdef, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨g, hg, hxg⟩ := (hmemT' x).mp hx
    exact (hSid g hg).2 (by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxg
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _))
  -- disjointness lifts: this is where directedness of `S` is used
  have hlift_disj : ∀ η : R, IsIdempotentElem η →
      Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg →
      Disjoint (Ideal.span {η} : Ideal R) T' := by
    intro η hη hdisj
    rw [Submodule.disjoint_def]
    intro z hzη hzT
    obtain ⟨g, hg, hzg⟩ := (hmemT' z).mp hzT
    have hgimg : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ Timg := by
      rw [Ideal.span_le, Set.singleton_subset_iff, hTimgdef]
      exact Ideal.mem_map_of_mem _ ((hmemT' g).mpr ⟨g, hg, Ideal.mem_span_singleton_self g⟩)
    have := (split_spans_of_disjoint_quotient hreg hη (hSid g hg).1
      (hdisj.mono_right hgimg)).1
    exact (Submodule.disjoint_def.mp this) z hzη hzg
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
    -- so `S ∪ {η} ∪ {g ⊔ η}` is a strictly larger admissible set
    have hdisjT' : Disjoint (Ideal.span {η} : Ideal R) T' := hlift_disj η hη hdisjimg
    -- Every finite extension by a disjoint top summand splits upstairs.
    have hpick : ∀ g ∈ S, ∃ k : R, IsIdempotentElem k ∧
        (Ideal.span {g} : Ideal R) ⊔ Ideal.span {η} = Ideal.span {k} := by
      intro g hg
      have hgimg : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
          Ideal (R ⧸ Ring.jacobson R)) ≤ Timg := by
        rw [Ideal.span_le, Set.singleton_subset_iff, hTimgdef]
        exact Ideal.mem_map_of_mem _ ((hmemT' g).mpr ⟨g, hg, Ideal.mem_span_singleton_self g⟩)
      exact (split_spans_of_disjoint_quotient hreg (hSid g hg).1 hη
        (hdisjimg.symm.mono_left hgimg)).2
    choose! pick hpickid hpickspan using hpick
    set S' : Set R := S ∪ (pick '' S) ∪ {η} with hS'
    have hS'mem : S ⊆ S' := fun x hx => Or.inl (Or.inl hx)
    have hgen : ∀ x ∈ S', IsIdempotentElem x ∧
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x} :
          Ideal (R ⧸ Ring.jacobson R)) ≤ Tq := by
      have hηTq : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η} :
          Ideal (R ⧸ Ring.jacobson R)) ≤ Tq := by
        rw [hηe]
        exact le_trans heK hK
      rintro x ((hx | ⟨g, hg, rfl⟩) | hx)
      · exact hSid x hx
      · refine ⟨hpickid g hg, ?_⟩
        have : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (pick g)} :
            Ideal (R ⧸ Ring.jacobson R))
            = Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) (Ideal.span {pick g}) := by
          rw [Ideal.map_span, Set.image_singleton]
        rw [this, ← hpickspan g hg, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
        simp only [Set.image_singleton]
        exact sup_le ((hSid g hg).2) hηTq
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hη, hηTq⟩
    have hS'dir : DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S' := by
      have hle_pick : ∀ g ∈ S, (Ideal.span {g} : Ideal R) ≤ Ideal.span {pick g} ∧
          (Ideal.span {η} : Ideal R) ≤ Ideal.span {pick g} := by
        intro g hg
        rw [← hpickspan g hg]
        exact ⟨le_sup_left, le_sup_right⟩
      have hmono : ∀ g ∈ S, ∀ g' ∈ S, (Ideal.span {g} : Ideal R) ≤ Ideal.span {g'} →
          (Ideal.span {pick g} : Ideal R) ≤ Ideal.span {pick g'} := by
        intro g hg g' hg' hle
        rw [← hpickspan g hg]
        exact sup_le (le_trans hle (hle_pick g' hg').1) (hle_pick g' hg').2
      -- reduce every element of `S'` to a `pick g`
      have hcover : ∀ x ∈ S', ∃ g ∈ S, (Ideal.span {x} : Ideal R) ≤ Ideal.span {pick g} := by
        rintro x ((hx | ⟨g, hg, rfl⟩) | hx)
        · exact ⟨x, hx, (hle_pick x hx).1⟩
        · exact ⟨g, hg, le_refl _⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨0, h0S, (hle_pick 0 h0S).2⟩
      intro x hx y hy
      obtain ⟨g, hg, hxg⟩ := hcover x hx
      obtain ⟨g', hg', hyg'⟩ := hcover y hy
      obtain ⟨g'', hg'', h1, h2⟩ := hSdir g hg g' hg'
      refine ⟨pick g'', Or.inl (Or.inr ⟨g'', hg'', rfl⟩), ?_, ?_⟩
      · exact le_trans hxg (hmono g hg g'' hg'' h1)
      · exact le_trans hyg' (hmono g' hg' g'' hg'' h2)
    have hS'mem𝒟 : (0 : R) ∈ S' ∧ (∀ g ∈ S', IsIdempotentElem g ∧
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
          Ideal (R ⧸ Ring.jacobson R)) ≤ Tq) ∧
        DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S' :=
      ⟨hS'mem h0S, hgen, hS'dir⟩
    have hSS' : S' ⊆ S := hSmax.2 hS'mem𝒟 hS'mem
    -- but `η ∈ S'`, so `R∙η ≤ T'`, contradicting disjointness
    have hηS : η ∈ S := hSS' (Or.inr rfl)
    have hηT' : η ∈ T' := (hmemT' η).mpr ⟨η, hηS, Ideal.mem_span_singleton_self η⟩
    have hη0 : η = 0 := (Submodule.disjoint_def.mp hdisjT') η
      (Ideal.mem_span_singleton_self η) hηT'
    rw [hη0] at hηe
    simp only [map_zero] at hηe
    exact he0 hηe.symm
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
    ⟨_, isCompl_span_singleton_idempotent hπq⟩,
    hTimg_ess_π.mono_left hTimg_ess.le hTq_le⟩

end DartLean
