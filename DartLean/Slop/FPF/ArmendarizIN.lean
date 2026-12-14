module

public import DartLean.Slop.RingTheorems.T_101594
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

/-! # Annihilator sums over Armendariz FPF rings

In a left FPF ring the trace of a finitely generated faithful module contains one.
We apply this to quotients of free left modules of rank two. The linear part of
the Armendariz identity forces the coefficients of maps from these quotients
to satisfy the annihilation conditions needed below.

The common argument first shows that disjoint left ideals admit no nonzero
maps between them. Maximal disjoint pairs then give central summands containing
left ideals essentially. The two annihilator identities use these summands
to split a multiplier annihilating the intersection.
-/

namespace DartLean.ArmendarizFPF

open InternalCancellation QCTypes

universe u

variable {R : Type u} [Ring R]

private theorem linear_cross (ha : P_155 R) {x y p q : R}
    (hxp : x * p = 0) (hyq : y * q = 0) (hxy : x * q = y * p) : x * q = 0 := by
  by_contra h
  exact P155.not_P_155_of_linearWitness x y p (-q) hxp
    (by rw [mul_neg, hxy, neg_add_cancel]) (by rw [mul_neg, hyq, neg_zero])
    (by rwa [mul_neg, neg_ne_zero]) ha

private def annSpan (H : Ideal R) : Ideal R :=
  Ideal.span {b | ∀ x ∈ H, x * b = 0}

private theorem coeff_apply (g : (R × R) →ₗ[R] R) (a b : R) :
    g (a, b) = a * g (1, 0) + b * g (0, 1) := by
  have h : (a, b) = a • (1, 0) + b • (0, 1) := by simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rfl

private theorem coeff_zero {L : Submodule R (R × R)} (g : ((R × R) ⧸ L) →ₗ[R] R)
    {a b : R} (h : (a, b) ∈ L) :
    a * g (L.mkQ (1, 0)) + b * g (L.mkQ (0, 1)) = 0 := by
  change a * (g.comp L.mkQ) (1, 0) + b * (g.comp L.mkQ) (0, 1) = 0
  rw [← coeff_apply]
  exact (congrArg g ((Submodule.Quotient.mk_eq_zero L).mpr h)).trans (map_zero g)

private theorem quotient_trace (hf : P_79.left R) {L : Submodule R (R × R)}
    [FaithfulSMul R ((R × R) ⧸ L)] (S : Ideal R)
    (h : ∀ g : ((R × R) ⧸ L) →ₗ[R] R, g (L.mkQ (1, 0)) ∈ S ∧ g (L.mkQ (0, 1)) ∈ S) :
    1 ∈ S := by
  refine FPFKasch.one_mem_of_trace hf (N := (R × R) ⧸ L) S fun g z => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := L.mkQ_surjective z
  change (g.comp L.mkQ) (a, b) ∈ S
  rw [coeff_apply]
  exact S.add_mem (S.mul_mem_left _ (h g).1) (S.mul_mem_left _ (h g).2)

private def relation (U V : Ideal R) (f : U →ₗ[R] R) : Submodule R (R × R) :=
  LinearMap.range
    (LinearMap.prod
      (U.subtype.comp (LinearMap.fst R U (V × U)) +
        V.subtype.comp ((LinearMap.fst R V U).comp (LinearMap.snd R U (V × U))))
      (U.subtype.comp ((LinearMap.snd R V U).comp (LinearMap.snd R U (V × U))) -
        f.comp (LinearMap.fst R U (V × U))))

private theorem relation_mem {U V : Ideal R} {f : U →ₗ[R] R} (u : U) (v : V) (w : U) :
    ((u : R) + v, (w : R) - f u) ∈ relation U V f :=
  ⟨(u, v, w), rfl⟩

private theorem relation_coefficients (ha : P_155 R) {U V : Ideal R} (f : U →ₗ[R] V)
    (g : ((R × R) ⧸ relation U V (V.subtype.comp f)) →ₗ[R] R) :
    let L := relation U V (V.subtype.comp f)
    let p := g (L.mkQ (1, 0))
    let q := g (L.mkQ (0, 1))
    (∀ v ∈ V, v * p = 0) ∧ (∀ u ∈ U, u * q = 0) ∧
      (∀ u : U, (u : R) * p = 0 ∧ (f u : R) * q = 0) := by
  let L := relation U V (V.subtype.comp f)
  let p := g (L.mkQ (1, 0))
  let q := g (L.mkQ (0, 1))
  have hp (v : R) (hv : v ∈ V) : v * p = 0 := by
    simpa [p] using coeff_zero g (relation_mem (f := V.subtype.comp f) 0 ⟨v, hv⟩ 0)
  have hq (u : R) (hu : u ∈ U) : u * q = 0 := by
    simpa [q] using coeff_zero g (relation_mem (f := V.subtype.comp f) 0 0 ⟨u, hu⟩)
  refine ⟨hp, hq, fun u => ?_⟩
  have hc : (u : R) * p = (f u : R) * q := by
    have hh := coeff_zero g (relation_mem (f := V.subtype.comp f) u 0 0)
    simpa [p, q, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hh
  have hz := linear_cross ha (hq _ u.property) (hp _ (f u).property) hc
  exact ⟨hz, hc.symm.trans hz⟩

-- The extra cyclic quotient ensures faithfulness even when the graph map has a kernel.
private theorem graph_trace (ha : P_155 R) (hf : P_79.left R) {U V : Ideal R}
    (hUV : Disjoint U V) (f : U →ₗ[R] V) (S : Ideal R)
    (h : ∀ p q : R, (∀ v ∈ V, v * p = 0) → (∀ u ∈ U, u * q = 0) →
      (∀ u : U, (u : R) * p = 0 ∧ (f u : R) * q = 0) → p ∈ S ∧ q ∈ S)
    (hV : ∀ r : R, (∀ v ∈ V, v * r = 0) → r ∈ S) : 1 ∈ S := by
  let L := relation U V (V.subtype.comp f)
  let N := (R × R) ⧸ L
  let M := R ⧸ V
  have : FaithfulSMul R (N × M) := by
    constructor
    intro a b hab
    have hz (x : N × M) : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
    have h₁ := congrArg Prod.fst (hz (L.mkQ (0, 1), 0))
    have h₂ := congrArg Prod.snd (hz (0, V.mkQ 1))
    change (a - b) • L.mkQ (0, 1) = 0 at h₁
    change (a - b) • V.mkQ 1 = 0 at h₂
    rw [← map_smul] at h₁ h₂
    have hm : (0, a - b) ∈ L := by
      simpa using (Submodule.Quotient.mk_eq_zero L).mp h₁
    obtain ⟨⟨u, v, w⟩, heq⟩ := LinearMap.mem_range.mp hm
    have huv := congrArg Prod.fst heq
    have hw := congrArg Prod.snd heq
    change (u : R) + v = 0 at huv
    change (w : R) - (f u : R) = a - b at hw
    have hu : u = 0 := by
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hUV _ u.property
        ((eq_neg_of_add_eq_zero_left huv).symm ▸ V.neg_mem v.property)
    rw [hu, map_zero, ZeroMemClass.coe_zero, sub_zero] at hw
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp hUV _ (hw ▸ w.property) (by
      simpa using (Submodule.Quotient.mk_eq_zero V).mp h₂)
  refine FPFKasch.one_mem_of_trace hf (N := N × M) S fun g z => ?_
  let g₁ : N →ₗ[R] R := g.comp (LinearMap.inl R N M)
  let g₂ : M →ₗ[R] R := g.comp (LinearMap.inr R N M)
  have he (z : N × M) : g z = g₁ z.1 + g₂ z.2 := by
    change g z = g (z.1, 0) + g (0, z.2)
    rw [← map_add]; simp
  rw [he]
  refine S.add_mem ?_ ?_
  · obtain ⟨⟨a, b⟩, hab⟩ := L.mkQ_surjective z.1
    rw [← hab]
    obtain ⟨hp, hq, hc⟩ := relation_coefficients ha f g₁
    obtain ⟨hpS, hqS⟩ := h _ _ hp hq hc
    change (g₁.comp L.mkQ) (a, b) ∈ S
    rw [coeff_apply]
    exact S.add_mem (S.mul_mem_left _ hpS) (S.mul_mem_left _ hqS)
  · obtain ⟨r, hr⟩ := V.mkQ_surjective z.2
    rw [← hr, Submodule.mkQ_apply, FPFKasch.apply_mk_eq_mul]
    exact S.mul_mem_left _ (hV _ fun v hv => FPFKasch.mul_apply_mk_one_eq_zero g₂ hv)

private theorem annSpan_iso (ha : P_155 R) (hf : P_79.left R) {U V : Ideal R}
    (hUV : Disjoint U V) (f : U ≃ₗ[R] V) : 1 ∈ annSpan (U ⊔ V) := by
  have all {b : R} (hu : ∀ u ∈ U, u * b = 0) (hv : ∀ v ∈ V, v * b = 0) :
      b ∈ annSpan (U ⊔ V) :=
    Ideal.subset_span (by
      rintro x hx
      obtain ⟨u, hu', v, hv', rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul, hu _ hu', hv _ hv', add_zero])
  -- The graph quotient alone is faithful when the graph map is injective.
  let L := relation U V (V.subtype.comp f.toLinearMap)
  have : FaithfulSMul R ((R × R) ⧸ L) := by
    constructor
    intro a b hab
    have hm (x : R × R) : (a - b) • x ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).mp
      rw [Submodule.Quotient.mk_smul, sub_smul, hab, sub_self]
    have hm₁ : (a - b, 0) ∈ L := by simpa using hm (1, 0)
    have hm₂ : (0, a - b) ∈ L := by simpa using hm (0, 1)
    obtain ⟨⟨u, v, w⟩, heq⟩ := LinearMap.mem_range.mp hm₁
    have huv := congrArg Prod.fst heq
    have hw := congrArg Prod.snd heq
    change (u : R) + v = a - b at huv
    change (w : R) - (f u : R) = 0 at hw
    have hfu : f u = 0 := Subtype.ext
      (Submodule.disjoint_def.mp hUV _ ((sub_eq_zero.mp hw) ▸ w.property) (f u).property)
    have hu : u = 0 := f.injective (hfu.trans (map_zero f).symm)
    have hbV : a - b ∈ V := by simp [hu, ← huv]
    obtain ⟨⟨u', v', w'⟩, heq⟩ := LinearMap.mem_range.mp hm₂
    have huv' := congrArg Prod.fst heq
    have hw' := congrArg Prod.snd heq
    change (u' : R) + v' = 0 at huv'
    change (w' : R) - (f u' : R) = a - b at hw'
    have hu' : u' = 0 := Subtype.ext (Submodule.disjoint_def.mp hUV _ u'.property
      ((eq_neg_of_add_eq_zero_left huv').symm ▸ V.neg_mem v'.property))
    have hbU : a - b ∈ U := by simp [hu', ← hw']
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hUV _ hbU hbV)
  refine quotient_trace hf (L := L) _ fun g => ?_
  obtain ⟨hp, hq, hc⟩ := relation_coefficients ha f.toLinearMap g
  exact ⟨all (fun u hu => (hc ⟨u, hu⟩).1) hp, all hq fun v hv => by
    simpa using (hc (f.symm ⟨v, hv⟩)).2⟩


/-! ## Proper annihilator span and vanishing of disjoint maps -/

-- Some coefficient in a full trace acts injectively on a nonzero subideal.
private theorem extract_multiplier {H : Ideal R} (hH : H ≠ ⊥) (h : 1 ∈ annSpan H) :
    ∃ (E : Ideal R) (t b : R), E ≤ H ∧ E ≠ ⊥ ∧ (∀ x ∈ H, x * b = 0) ∧
      ∀ x ∈ E, x * (t * b) = 0 → x = 0 := by
  classical
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_setOfPred_iff_exists_linearCombination.mp h)
  let K (a : R) : Submodule R H := LinearMap.ker ((LinearMap.mulRight R a).comp H.subtype)
  by_contra! hcon
  have he (t : R) (b : {b : R // ∀ x ∈ H, x * b = 0}) : IsEssential (K (t * b)) := by
    intro W hW hw
    let E : Ideal R := W.map H.subtype
    have hEH : E ≤ H := by rintro x ⟨y, _, rfl⟩; exact y.property
    have hE : E ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
      exact (Submodule.ne_bot_iff E).mpr ⟨x, ⟨x, hx, rfl⟩, fun h => hx0 (Subtype.ext h)⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hz, hx0⟩ := hcon E t b hEH hE b.property
    have hmem : x ∈ K (t * b) ⊓ W := ⟨hz, hx⟩
    exact hx0 (congrArg Subtype.val ((Submodule.mem_bot R).mp (hw ▸ hmem)))
  have hs (s : Finset {b : R // ∀ x ∈ H, x * b = 0}) :
      IsEssential (K (∑ b ∈ s, l b * b)) := by
    induction s using Finset.induction_on with
    | empty => simpa [K] using (isEssential_top (R := R) (M := H))
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]
      refine (essential_inf (he (l b) b) ih).mono fun x hx => ?_
      change (x : R) * (l b * b) = 0 ∧ (x : R) * (∑ c ∈ s, l c * c) = 0 at hx
      change (x : R) * (l b * b + ∑ c ∈ s, l c * c) = 0
      rw [mul_add, hx.1, hx.2, zero_add]
  rw [Finsupp.linearCombination_apply] at hl
  change (∑ b ∈ l.support, l b * b) = 1 at hl
  have hh := hs l.support
  rw [hl] at hh
  have hb : K 1 = ⊥ := by ext x; change (x : R) * 1 = 0 ↔ x = 0; simp
  rw [hb] at hh
  have htop : (⊤ : Submodule R H) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff H).mp hH
    exact (Submodule.ne_bot_iff _).mpr ⟨⟨x, hx⟩, Submodule.mem_top, fun h => hx0 (congrArg Subtype.val h)⟩
  exact hh ⊤ htop (bot_inf_eq _)

-- The two multiplier images are independent modulo the original ideal.
private theorem two_copy {K E : Ideal R} (htop : E ≤ K) (ha : P_155 R) {t b : R}
    (hb : ∀ z ∈ K, z * b = 0) (hinj : ∀ z ∈ E, z * (t * b) = 0 → z = 0)
    {x y : R} (hx : x ∈ E) (hy : y ∈ E) (hxy : (x * t) * t - y * t ∈ K) :
    x = 0 ∧ y = 0 := by
  have h1 : (x * t - y) * (t * b) = 0 := by
    rw [← mul_assoc, sub_mul]
    exact hb _ hxy
  have h2 : x * (t * b) = (x * t - y) * b := by
    rw [sub_mul, hb _ (htop hy), sub_zero, mul_assoc]
  have hx0 := hinj _ hx (linear_cross ha (hb _ (htop hx)) h1 h2)
  exact ⟨hx0, hinj _ hy (by simpa [hx0] using h1)⟩

private theorem square_free (ha : P_155 R) (hf : P_79.left R) :
    SqFree (⊤ : Ideal R) := by
  obtain ⟨G, hG⟩ := exists_maximal_disjoint_isPartialIso (R := R) (M := R)
  let U := dom G
  let V := cod G
  have hUV := hG.1.2
  have hU : U = ⊥ := by
    by_contra hU
    let K := U ⊔ V
    have hK : K ≠ ⊥ := fun h => hU (le_bot_iff.mp (h ▸ le_sup_left))
    obtain ⟨E, t, b, hEK, hE, hb, hi⟩ :=
      extract_multiplier hK (annSpan_iso ha hf hUV hG.1.1.equiv)
    let f : E →ₗ[R] R := (LinearMap.mulRight R t).comp E.subtype
    let g : E →ₗ[R] R := (LinearMap.mulRight R t).comp f
    have separate (x y : E) (h : g x - f y ∈ K) : x = 0 ∧ y = 0 := by
      obtain ⟨hx, hy⟩ := two_copy hEK ha hb hi x.property y.property h
      exact ⟨Subtype.ext hx, Subtype.ext hy⟩
    have sep_f (x : E) (h : f x ∈ K) : x = 0 :=
      (separate 0 x (by simpa using K.neg_mem h)).2
    have sep_g (x : E) (h : g x ∈ K) : x = 0 :=
      (separate x 0 (by simpa using h)).1
    have hfi : Function.Injective f := by
      intro x y h
      apply sub_eq_zero.mp
      exact sep_f (x - y) (by rw [map_sub, h, sub_self]; exact K.zero_mem)
    have hgi : Function.Injective g := by
      intro x y h
      apply sub_eq_zero.mp
      exact sep_g (x - y) (by rw [map_sub, h, sub_self]; exact K.zero_mem)
    let σ := (LinearEquiv.ofInjective f hfi).symm.trans (LinearEquiv.ofInjective g hgi)
    have hUf : Disjoint U (LinearMap.range f) := by
      rw [Submodule.disjoint_def]
      rintro _ hu ⟨x, rfl⟩
      rw [sep_f x (Submodule.mem_sup_left hu), map_zero]
    have hVg : Disjoint V (LinearMap.range g) := by
      rw [Submodule.disjoint_def]
      rintro _ hv ⟨x, rfl⟩
      rw [sep_g x (Submodule.mem_sup_right hv), map_zero]
    have hpart := IsPartialIso.sup_graphOf hG.1.1 σ le_top le_top hUf hVg
    have hdis : Disjoint (dom (G ⊔ graphOf σ)) (cod (G ⊔ graphOf σ)) := by
      rw [dom_sup, cod_sup, dom_graphOf, cod_graphOf, Submodule.disjoint_def]
      intro z hz₁ hz₂
      obtain ⟨a, ha', _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz₁
      obtain ⟨c, hc, _, ⟨y, rfl⟩, hh⟩ := Submodule.mem_sup.mp hz₂
      have hh' : g y - f x = a - c := by rw [sub_eq_sub_iff_add_eq_add, add_comm, hh, add_comm]
      obtain ⟨rfl, rfl⟩ := separate y x (hh' ▸ K.sub_mem (Submodule.mem_sup_left ha') (Submodule.mem_sup_right hc))
      rw [map_zero, add_zero, map_zero, add_zero] at hh
      simpa using Submodule.disjoint_def.mp hUV _ ha' (hh ▸ hc)
    have hle := hG.2 ⟨hpart, hdis⟩ le_sup_left
    have hfu : LinearMap.range f ≤ U := by
      have h := dom_mono (le_sup_right.trans hle : graphOf σ ≤ G)
      rwa [dom_graphOf] at h
    apply hE
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (congrArg Subtype.val
      (sep_f ⟨x, hx⟩ (Submodule.mem_sup_left (hfu ⟨⟨x, hx⟩, rfl⟩))))
  intro X Y _ _ hXY ⟨σ⟩
  have hvalid : IsPartialIso ⊤ ⊤ (graphOf σ) ∧ Disjoint (dom (graphOf σ)) (cod (graphOf σ)) := by
    refine ⟨?_, by rwa [dom_graphOf, cod_graphOf]⟩
    refine ⟨graphOf_le_prod σ le_top le_top, ?_, ?_⟩
    · intro z hz h
      obtain ⟨hzX, hzY⟩ := (mem_graphOf σ).mp hz
      have hz0 : (⟨z.1, hzX⟩ : X) = 0 := Subtype.ext h
      simpa [hz0] using hzY.symm
    · intro z hz h
      obtain ⟨hzX, hzY⟩ := (mem_graphOf σ).mp hz
      have hz0 : σ ⟨z.1, hzX⟩ = 0 := Subtype.ext (hzY.trans h)
      exact congrArg Subtype.val (σ.injective (hz0.trans (map_zero σ).symm))
  have hG0 : G = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz₁ : z.1 = 0 := (Submodule.mem_bot R).mp (hU ▸ mem_dom.mpr ⟨z.2, hz⟩)
    exact (Submodule.mem_bot R).mpr (Prod.ext hz₁ (hG.1.1.fst _ hz hz₁))
  have h := dom_mono (hG.2 hvalid (hG0 ▸ bot_le))
  rw [dom_graphOf, show dom G = U from rfl, hU] at h
  exact le_bot_iff.mp h

private theorem annSpan_proper (ha : P_155 R) (hf : P_79.left R) {H : Ideal R}
    (hH : H ≠ ⊥) : (1 : R) ∉ annSpan H := by
  intro h
  obtain ⟨E, t, b, hEH, hE, hb, hi⟩ := extract_multiplier hH h
  let f : E →ₗ[R] R := (LinearMap.mulRight R t).comp E.subtype
  have hz (x : E) (hx : f x ∈ H) : x = 0 :=
    Subtype.ext (hi _ x.property (by rw [← mul_assoc]; exact hb _ hx))
  have hfi : Function.Injective f := by
    intro x y hxy
    exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, hxy, sub_self]; exact H.zero_mem))
  refine hE (square_free ha hf _ _ le_top le_top ?_ ⟨LinearEquiv.ofInjective f hfi⟩)
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨x, rfl⟩
  rw [hz x (hEH hx), map_zero]

private theorem disjoint_hom_zero (ha : P_155 R) (hf : P_79.left R) {U V : Ideal R}
    (hUV : Disjoint U V) (f : U →ₗ[R] V) : f = 0 := by
  let H : Ideal R := LinearMap.range (V.subtype.comp f)
  have hH : (1 : R) ∈ annSpan H := by
    refine graph_trace ha hf hUV f _ ?_ ?_
    · intro p q hp _ hc
      exact ⟨Ideal.subset_span (by rintro _ ⟨u, rfl⟩; exact hp _ (f u).property),
        Ideal.subset_span (by rintro _ ⟨u, rfl⟩; exact (hc u).2)⟩
    · intro r hr
      exact Ideal.subset_span (by rintro _ ⟨u, rfl⟩; exact hr _ (f u).property)
  have h0 := not_ne_iff.mp (fun h => annSpan_proper ha hf h hH)
  ext u
  exact (Submodule.mem_bot R).mp (h0 ▸ LinearMap.mem_range_self (V.subtype.comp f) u)

/-! ## Central summands and separation -/

private theorem maximal_mul_mem (ha : P_155 R) (hf : P_79.left R) {U V : Ideal R}
    (hU : Maximal (fun W : Ideal R => Disjoint V W) U) (t : R) {x : R} (hx : x ∈ U) :
    x * t ∈ U := by
  let m := LinearMap.mulRight R t
  let D : Ideal R := U ⊓ Submodule.comap m (U ⊔ V)
  let F : D →ₗ[R] (U ⊔ V : Ideal R) :=
    LinearMap.codRestrict _ (m.comp D.subtype) fun z => z.property.2
  let σ := sumEquiv hU.1.symm
  let g : D →ₗ[R] V := (LinearMap.snd R U V).comp (σ.symm.toLinearMap.comp F)
  have hg := disjoint_hom_zero ha hf (hU.1.symm.mono_left (inf_le_left : D ≤ U)) g
  have hd : Disjoint V (U ⊔ Submodule.map m U) := by
    rw [Submodule.disjoint_def]
    intro v hv hvm
    obtain ⟨u, hu, _, ⟨y, hy, rfl⟩, huv⟩ := Submodule.mem_sup.mp hvm
    have hm : m y = v - u := by rw [← huv, add_sub_cancel_left]
    have hz : y ∈ D := ⟨hy, by
      change m y ∈ U ⊔ V
      rw [hm]
      exact (U ⊔ V).sub_mem (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hu)⟩
    let d : D := ⟨y, hz⟩
    have hgd : g d = 0 := by rw [hg, LinearMap.zero_apply]
    have hp := coe_sumEquiv_symm hU.1.symm (F d)
    change ((σ.symm (F d)).1 : R) + (g d : R) = m y at hp
    rw [hgd, ZeroMemClass.coe_zero, add_zero] at hp
    exact Submodule.disjoint_def.mp hU.1 _ hv (by
      rw [← huv, ← hp]
      exact U.add_mem hu (σ.symm (F d)).1.property)
  exact hU.2 hd le_sup_left (Submodule.mem_sup_right ⟨x, hx, rfl⟩)

-- A maximal disjoint pair splits, giving each ideal an essential central summand.
private theorem support (ha : P_155 R) (hf : P_79.left R) (H : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ IsEssentialIn H (Ideal.span {e}) := by
  obtain ⟨V, hV⟩ := exists_maximal_disjoint H
  obtain ⟨U, hHU, hU⟩ := exists_maximal_disjoint_of_le hV.1.symm
  have hV' : Maximal (fun W : Ideal R => Disjoint U W) V :=
    ⟨hU.1.symm, fun W hUW hVW => hV.2 (hUW.mono_left hHU) hVW⟩
  have hU₂ (z : R) {x : R} (hx : x ∈ U) : x * z ∈ U := maximal_mul_mem ha hf hU z hx
  have hV₂ (z : R) {x : R} (hx : x ∈ V) : x * z ∈ V := maximal_mul_mem ha hf hV' z hx
  obtain ⟨n, a, b, c, d, hb, hd, hn⟩ := FPFRegular.exists_sum_eq_one_of_faithful hf U V
    fun r hr hs => Submodule.disjoint_def.mp hU.1 _ (by simpa using hs 1) (by simpa using hr 1)
  have hsp : ∃ p q : R, (∀ x ∈ U, x * p = 0) ∧ (∀ x ∈ V, x * q = 0) ∧ (1 : R) = p + q := by
    refine ⟨∑ i, a i * b i, ∑ i, c i * d i, ?_, ?_, by rwa [← Finset.sum_add_distrib, eq_comm]⟩
    · intro x hx
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hb i _ (hU₂ _ hx)]
    · intro x hx
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hd i _ (hV₂ _ hx)]
  obtain ⟨e, he, hUe, _⟩ := exists_isIdempotentElem_of_split hV' hU hsp
  refine ⟨e, he, hUe ▸ ⟨hHU, fun K hKU hK hHK => ?_⟩⟩
  have hHVK : Disjoint H (V ⊔ K) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hx'
    have hvU : v ∈ U := by
      have hh := U.sub_mem (hHU hx) (hKU hk)
      simpa using hh
    have hv0 := Submodule.disjoint_def.mp hU.1 _ hv hvU
    simp only [hv0, zero_add] at hx ⊢
    exact (Submodule.mem_bot R).mp (hHK ▸ show k ∈ H ⊓ K from ⟨hx, hk⟩)
  have hkV : K ≤ V := le_sup_right.trans (hV.2 hHVK le_sup_left)
  exact hK (le_bot_iff.mp ((le_inf hkV hKU).trans hU.1.le_bot))

private theorem mem_piece {e x : R} (he : IsIdempotentElem e) :
    x ∈ Ideal.span {e} ↔ x * e = x := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, he.eq]
  · intro hx
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩

private theorem kills_of_disjoint_support (ha : P_155 R) {e : R} (he : IsIdempotentElem e)
    {A B : Ideal R} (hA : IsEssentialIn A (Ideal.span {e})) (hAB : Disjoint A B)
    {x : R} (hx : x ∈ B) : x * e = 0 := by
  by_contra hn
  have hmem : x * e ∈ Ideal.span {e} ⊓ B :=
    ⟨Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, by
      rw [← P155.commute_of_P_155 ha he x]; exact B.mul_mem_left e hx⟩
  have hne := (Submodule.ne_bot_iff (Ideal.span {e} ⊓ B : Ideal R)).mpr ⟨x * e, hmem, hn⟩
  apply hA.2 _ inf_le_left hne
  exact le_bot_iff.mp ((inf_le_inf_left A inf_le_right).trans hAB.le_bot)

private theorem separate_families (ha : P_155 R) (hf : P_79.left R)
    {ι κ : Type u} (A : ι → Ideal R) (B : κ → Ideal R)
    (hAB : ∀ i j, Disjoint (A i) (B j)) :
    ∃ e : R, IsIdempotentElem e ∧
      (∀ i x, x ∈ A i → x * e = x) ∧ (∀ j x, x ∈ B j → x * e = 0) := by
  obtain ⟨e, he, hA⟩ := support ha hf (⨆ i, A i)
  refine ⟨e, he, fun i x hx => (mem_piece he).mp (hA.le (le_iSup A i hx)), ?_⟩
  intro j x hx
  apply kills_of_disjoint_support ha he hA _ hx
  obtain ⟨f, hf', hB⟩ := support ha hf (B j)
  have hAf : (⨆ i, A i) ≤ leftAnnihilator {f} := by
    apply iSup_le
    intro i y hy
    exact mem_leftAnnihilator_singleton.mpr (kills_of_disjoint_support ha hf' hB (hAB i j).symm hy)
  rw [Submodule.disjoint_def]
  intro y hyA hyB
  exact ((mem_piece hf').mp (hB.le hyB)).symm.trans (mem_leftAnnihilator_singleton.mp (hAf hyA))

/-! ## The right Ikeda–Nakayama identity -/

open MulOpposite

private theorem disjoint_right_multiples (ha : P_155 R) (hf : P_79.left R)
    {I J : Ideal Rᵐᵒᵖ} {a x y : R}
    (h : ∀ z ∈ I ⊓ J, a * z.unop = 0) (hx : op x ∈ I) (hy : op y ∈ J) :
    Disjoint (Ideal.span {a * x}) (Ideal.span {a * y}) := by
  rw [Submodule.disjoint_def]
  intro z hz₁ hz₂
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz₁
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hz₂
  by_contra hz
  apply annSpan_proper ha hf (H := Ideal.span {z}) (by simpa using hz)
  let L : Submodule R (R × R) := Submodule.span R {(x, -y)}
  let : FaithfulSMul R ((R × R) ⧸ L) := faithful_relation ha x (-y)
  refine quotient_trace hf (L := L) _ fun g => ?_
  let p := g (L.mkQ (1, 0))
  let q := g (L.mkQ (0, 1))
  have hpq : x * p = y * q := by
    have hh := coeff_zero g (L := L) (Submodule.subset_span (by simp : (x, -y) ∈ ({(x, -y)} : Set (R × R))))
    simpa [p, q, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hh
  have hzero : a * (x * p) = 0 := h (op (x * p))
    ⟨I.mul_mem_left (op p) hx, by rw [hpq]; exact J.mul_mem_left (op q) hy⟩
  refine ⟨Ideal.subset_span ?_, Ideal.subset_span ?_⟩
  · rintro w hw
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [← hs, mul_assoc, mul_assoc, mul_assoc, hzero, mul_zero, mul_zero]
  · rintro w hw
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [← ht, mul_assoc, mul_assoc, mul_assoc, ← hpq, hzero, mul_zero, mul_zero]

/-- Armendariz left FPF rings satisfy the right Ikeda–Nakayama identity. -/
theorem right_IN (ha : P_155 R) (hf : P_79.left R) : P_106.right R := by
  intro I J a
  constructor
  · intro h
    obtain ⟨e, he, hI, hJ⟩ :=
      separate_families ha hf (fun x : I => Ideal.span {a.unop * x.val.unop})
        (fun y : J => Ideal.span {a.unop * y.val.unop})
        (fun x y => disjoint_right_multiples ha hf
          (fun z hz => by simpa using congrArg unop (h z hz))
          (by simp) (by simp))
    refine ⟨op ((1 - e) * a.unop), op (e * a.unop), ?_, ?_, ?_⟩
    · intro x hx
      apply unop_injective
      change ((1 - e) * a.unop) * x.unop = 0
      have h := hI ⟨x, hx⟩ (a.unop * x.unop) (Ideal.subset_span (by simp))
      rw [mul_assoc, sub_mul, one_mul, P155.commute_of_P_155 ha he _, h, sub_self]
    · intro y hy
      apply unop_injective
      change (e * a.unop) * y.unop = 0
      rw [mul_assoc, P155.commute_of_P_155 ha he _]
      exact hJ ⟨y, hy⟩ (a.unop * y.unop) (Ideal.subset_span (by simp))
    · apply unop_injective
      change a.unop = (1 - e) * a.unop + e * a.unop
      rw [← add_mul, sub_add_cancel, one_mul]
  · rintro ⟨b, c, hb, hc, rfl⟩ z hz
    rw [mul_add, hb _ hz.1, hc _ hz.2, zero_add]

/-! ## The left Ikeda–Nakayama identity -/

private def imageRight (I : Ideal R) (a : R) : Ideal R :=
  Submodule.map (LinearMap.mulRight R a) I

private theorem imageRight_disjoint (ha : P_155 R) {I J : Ideal R} {p q : R}
    (hp : ∀ i ∈ I, i * p = 0) (hq : ∀ j ∈ J, j * q = 0) :
    Disjoint (imageRight I q) (imageRight J p) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hjp⟩
  exact linear_cross ha (hp _ hi) (hq _ hj) hjp.symm

private def sumRelation (I J : Ideal R) (d : R) : Submodule R (R × R) :=
  LinearMap.range
    (LinearMap.prod (I.subtype.comp (LinearMap.fst R I J) +
        J.subtype.comp (LinearMap.snd R I J))
      (-(LinearMap.mulRight R d).comp (I.subtype.comp (LinearMap.fst R I J))))

private theorem overlap_ann (ha : P_155 R) (hf : P_79.left R) {I J : Ideal R}
    {d e : R} (he : IsIdempotentElem e) (hd : ∀ x ∈ I ⊓ J, x * d = 0)
    (hkill : ∀ p : R, (∀ i ∈ I, i * p = 0) → ∀ j ∈ J, (j * p) * e = 0) :
    ∀ j ∈ J, j * (e * d) = 0 := by
  let L := sumRelation I J d
  -- This intersection is annihilated by both coefficients of every descending map.
  let H := J ⊓ imageRight J (e * d)
  have hfaith : FaithfulSMul R ((R × R) ⧸ L) := by
    constructor
    intro a b hab
    have hm : (a - b) • (0, 1) ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).mp
      rw [Submodule.Quotient.mk_smul, sub_smul, hab, sub_self]
    have hm' : (0, a - b) ∈ L := by simpa using hm
    obtain ⟨⟨i, j⟩, hij⟩ := LinearMap.mem_range.mp hm'
    have h₁ : (i : R) + j = 0 := congrArg Prod.fst hij
    have h₂ : -((i : R) * d) = a - b := congrArg Prod.snd hij
    have hiJ : (i : R) ∈ J := (eq_neg_of_add_eq_zero_left h₁).symm ▸ J.neg_mem j.property
    rw [hd _ ⟨i.property, hiJ⟩, neg_zero] at h₂
    exact sub_eq_zero.mp h₂.symm
  let := hfaith
  have htrace : 1 ∈ annSpan H := by
    refine quotient_trace hf (L := L) _ fun g => ?_
    let u := g (L.mkQ (1, 0))
    let v := g (L.mkQ (0, 1))
    have hu (j : R) (hj : j ∈ J) : j * u = 0 := by
      have hm : (j, 0) ∈ L := LinearMap.mem_range.mpr ⟨(0, ⟨j, hj⟩), by simp⟩
      simpa [u] using coeff_zero g hm
    have huv (i : R) (hi : i ∈ I) : i * (u - d * v) = 0 := by
      have hm : (i, -(i * d)) ∈ L :=
        LinearMap.mem_range.mpr ⟨(⟨i, hi⟩, 0), by simp⟩
      simpa [u, v, neg_mul, ← sub_eq_add_neg, ← mul_assoc, mul_sub] using coeff_zero g hm
    have hv (j : R) (hj : j ∈ J) : (j * (e * d)) * v = 0 := by
      have hh := hkill _ huv j hj
      rw [mul_sub, hu _ hj, zero_sub, neg_mul, neg_eq_zero] at hh
      calc j * (e * d) * v = ((j * e) * (d * v)) := by simp only [mul_assoc]
        _ = e * (j * (d * v)) := by
          rw [← P155.commute_of_P_155 ha he j, mul_assoc]
        _ = j * (d * v) * e := P155.commute_of_P_155 ha he _
        _ = 0 := hh
    exact ⟨Ideal.subset_span (fun x hx => hu x hx.1),
      Ideal.subset_span (by rintro x ⟨_, ⟨j, hj, rfl⟩⟩; exact hv _ hj)⟩
  have hz : H = ⊥ := by
    by_contra hn
    exact annSpan_proper ha hf hn htrace
  obtain ⟨f, hf', hJ⟩ := support ha hf J
  have hsub : imageRight J (e * d) ≤ Ideal.span {f} := by
    rintro _ ⟨j, hj, rfl⟩
    apply (mem_piece hf').mpr
    change (j * (e * d)) * f = j * (e * d)
    rw [mul_assoc, ← P155.commute_of_P_155 ha hf' (e * d), ← mul_assoc,
      (mem_piece hf').mp (hJ.le hj)]
  intro j hj
  have hkill' := kills_of_disjoint_support ha hf' hJ (disjoint_iff.mpr hz)
    (show j * (e * d) ∈ imageRight J (e * d) from ⟨j, hj, rfl⟩)
  exact ((mem_piece hf').mp (hsub ⟨j, hj, rfl⟩)).symm.trans hkill'

/-- Armendariz left FPF rings satisfy the left Ikeda–Nakayama identity. -/
theorem left_IN (ha : P_155 R) (hf : P_79.left R) : P_106.left R := by
  intro I J d
  constructor
  · intro hd
    let P := {p : R // ∀ i ∈ I, i * p = 0}
    let Q := {q : R // ∀ j ∈ J, j * q = 0}
    obtain ⟨e, he, hI, hJ⟩ := separate_families ha hf (fun q : Q => imageRight I q)
      (fun p : P => imageRight J p) (fun q p => imageRight_disjoint ha p.property q.property)
    have h₁ : ∀ j ∈ J, j * (e * d) = 0 :=
      overlap_ann ha hf he hd fun p hp j hj => hJ ⟨p, hp⟩ _ ⟨j, hj, rfl⟩
    have h₂ : ∀ i ∈ I, i * ((1 - e) * d) = 0 := by
      refine overlap_ann ha hf he.one_sub (by simpa [inf_comm] using hd) fun q hq i hi => ?_
      rw [mul_sub, mul_one, hI ⟨q, hq⟩ (i * q) ⟨i, hi, rfl⟩, sub_self]
    exact ⟨(1 - e) * d, e * d, h₂, h₁, by rw [← add_mul, sub_add_cancel, one_mul]⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb _ hx.1, hc _ hx.2, zero_add]

end DartLean.ArmendarizFPF
