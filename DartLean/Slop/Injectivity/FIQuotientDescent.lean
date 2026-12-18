module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.Injectivity.FIPiRegular
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_101245
public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

/-! # Descent of FI-injectivity from a self-injective overring

For a regular subring, a finite subset of a left ideal has a common right
identity inside that ideal. This preserves disjointness with an idempotent
principal ideal on passage to the overring. The off-diagonal corner condition
then returns a compressed extension multiplier to the subring.
-/

namespace DartLean.FIQuotientDescent

open IdealHomExtension

universe u v

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- Every element of the extended left ideal has a right identity coming from
the original ideal, when the original ring is regular. -/
theorem exists_mul_map_eq_of_mem_ideal_map (hR : IsVonNeumannRegular R)
    (j : R →+* Q) (K : Ideal R) {x : Q} (hx : x ∈ Ideal.map j K) :
    ∃ k ∈ K, x * j k = x := by
  change x ∈ Ideal.span (j '' (K : Set R)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨p, hp, hfix⟩ := exists_idempotent_gen_of_vonNeumannRegular hR
      (Ideal.span {k}) (Submodule.fg_span_singleton k)
    refine ⟨p, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk)) hp, ?_⟩
    rw [← map_mul, hfix k (Ideal.mem_span_singleton_self k)]
  | zero => exact ⟨0, K.zero_mem, zero_mul _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    let L : Ideal R := Ideal.span {a} ⊔ Ideal.span {b}
    have hL : L ≤ K := sup_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))
    obtain ⟨p, hp, hfix⟩ := exists_idempotent_gen_of_vonNeumannRegular hR L
      ((Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton b))
    refine ⟨p, hL hp, ?_⟩
    have hap := hfix a (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
    have hbp := hfix b (Submodule.mem_sup_right (Ideal.mem_span_singleton_self b))
    rw [add_mul, ← hxa, ← hyb, mul_assoc x, mul_assoc y, ← map_mul, ← map_mul, hap, hbp]
  | smul a x _ hx =>
    obtain ⟨k, hk, hfix⟩ := hx
    exact ⟨k, hk, by change (a * x) * j k = a * x; rw [mul_assoc, hfix]⟩

private theorem disjoint_map_span (hR : IsVonNeumannRegular R) (j : R →+* Q)
    {K : Ideal R} {e : R} (h : Disjoint K (Ideal.span {e})) :
    Disjoint (Ideal.map j K) (Ideal.span {j e}) := by
  rw [Submodule.disjoint_def]
  intro x hx hxe
  obtain ⟨k, hk, hfix⟩ := exists_mul_map_eq_of_mem_ideal_map hR j K hx
  let L : Ideal R := Ideal.span {k}
  let E : Ideal R := Ideal.span {e}
  have hLK : L ≤ K := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk)
  have hLE : Disjoint L E := h.mono_left hLK
  let f₀ : R →ₗ.[R] R := ⟨L, 0⟩
  let f₁ : R →ₗ.[R] R := ⟨E, E.subtype⟩
  have H : ∀ (a : f₀.domain) (b : f₁.domain), (a : R) = b → f₀ a = f₁ b := by
    intro a b hab
    exact (Submodule.disjoint_def.mp hLE _ (hab ▸ a.property) b.property).symm
  let F := f₀.sup f₁ H
  obtain ⟨p, hp, hpfix⟩ := exists_idempotent_gen_of_vonNeumannRegular hR F.domain
    ((Submodule.fg_span_singleton k).sup (Submodule.fg_span_singleton e))
  let c := F ⟨p, hp⟩
  have hc (z : F.domain) : (z : R) * c = F z := by
    have hz : (z : R) • (⟨p, hp⟩ : F.domain) = z := Subtype.ext (hpfix _ z.property)
    exact (F.toFun.map_smul (z : R) ⟨p, hp⟩).symm.trans (congrArg F.toFun hz)
  have hkc : k * c = 0 := (hc ⟨k, Submodule.mem_sup_left (Ideal.mem_span_singleton_self k)⟩).trans
    (by simpa [F, f₀, f₁] using (LinearPMap.sup_apply H ⟨k, Ideal.mem_span_singleton_self k⟩
      ⟨0, E.zero_mem⟩ ⟨k, Submodule.mem_sup_left (Ideal.mem_span_singleton_self k)⟩ (add_zero k)))
  have hec : e * c = e := (hc ⟨e, Submodule.mem_sup_right (Ideal.mem_span_singleton_self e)⟩).trans
    (by simpa [F, f₀, f₁] using (LinearPMap.sup_apply H ⟨0, L.zero_mem⟩
      ⟨e, Ideal.mem_span_singleton_self e⟩ ⟨e, Submodule.mem_sup_right (Ideal.mem_span_singleton_self e)⟩ (zero_add e)))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hxe
  have hxc : (a * j e) * j c = a * j e := by rw [mul_assoc, ← map_mul, hec]
  calc
    a * j e = (a * j e) * j c := hxc.symm
    _ = ((a * j e) * j k) * j c := by rw [hfix]
    _ = 0 := by rw [mul_assoc (a * j e), ← map_mul, hkc, map_zero, mul_zero]

/-- A projection onto an idempotent left ideal extends across a disjoint
left ideal, provided the overring is left self-injective and the lower
off-diagonal corner is contained in the subring. -/
theorem exists_mul_of_disjoint (hR : IsVonNeumannRegular R)
    (j : R →+* Q) (hj : Function.Injective j) (hQ : Module.Baer Q Q)
    {K : Ideal R} {e : R} (he : IsIdempotentElem e)
    (hK : Disjoint K (Ideal.span {e}))
    (hcorner : ∀ q : Q, (1 - j e) * q * j e ∈ Set.range j) :
    ∃ c : R, (∀ k ∈ K, k * c = 0) ∧ e * c = e := by
  obtain ⟨d, hdK, hdE⟩ := FIInjective.exists_mul_of_disjoint_of_extends
    (disjoint_map_span hR j hK) (fun I f _ => hQ I f)
  have heQ := he.map j
  have hedge : j e * d = j e := hdE _ (Ideal.mem_span_singleton_self _)
  obtain ⟨b, hb⟩ := hcorner d
  let c := e + b
  have hc : j c = d * j e := by
    change j (e + b) = _
    rw [map_add, hb, sub_mul, one_mul, sub_mul, hedge, heQ.eq]
    abel
  refine ⟨c, fun k hk => hj ?_, hj ?_⟩
  · rw [map_mul, hc, ← mul_assoc, hdK _ (Ideal.mem_map_of_mem j hk), zero_mul, map_zero]
  · rw [map_mul, hc, ← mul_assoc, hedge, heQ.eq]

/-- Left FI-injectivity descends along a regular subring of a left self-injective
ring if all the compressed off-diagonal corners lie in the subring. -/
theorem P_108_left_of_baer (hR : IsVonNeumannRegular R)
    (j : R →+* Q) (hj : Function.Injective j) (hQ : Module.Baer Q Q)
    (hcorner : ∀ e : R, IsIdempotentElem e → ∀ q : Q,
      (1 - j e) * q * j e ∈ Set.range j) : P_108.left R := by
  intro I f hfg
  obtain ⟨e, he, hE⟩ := exists_isIdempotentElem_span_eq_of_fg hR (LinearMap.range f) hfg
  have heR : e ∈ LinearMap.range f := hE ▸ Ideal.mem_span_singleton_self e
  obtain ⟨z, hz⟩ := heR
  let p : I := e • z
  have hp : f p = e := by rw [map_smul]; change e * f z = e; rw [hz, he.eq]
  let K : Ideal R := (LinearMap.ker f).map I.subtype
  let L : Ideal R := Ideal.span {(p : R)}
  have hdisj : Disjoint K L := by
    rw [Submodule.disjoint_def]
    intro x hx hxL
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hxL
    have hay : a • p = y := Subtype.ext ha
    have hzero : a * e = 0 := by
      change a • e = (0 : R)
      rw [← hp, ← map_smul, hay]
      exact hy
    change (y : R) = 0
    rw [← hay]
    change a * (e * (z : R)) = 0
    rw [← mul_assoc, hzero, zero_mul]
  have hpI : L ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr p.property)
  obtain ⟨g, hg, hLg⟩ := exists_isIdempotentElem_span_eq_of_fg hR L
    (Submodule.fg_span_singleton (p : R))
  have hgL : g ∈ L := hLg ▸ Ideal.mem_span_singleton_self g
  let gI : I := ⟨g, hpI hgL⟩
  obtain ⟨c, hcK, hgc⟩ := exists_mul_of_disjoint hR j hj hQ hg
    (hLg ▸ hdisj) (hcorner g hg)
  refine (FIInjective.extends_iff_exists_mul f).mpr ⟨c * f gI, fun x hx => ?_⟩
  let y : I := ⟨x, hx⟩
  have hye : f y * e = f y := by
    have hmem : f y ∈ Ideal.span {e} := hE ▸ LinearMap.mem_range_self f y
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← ha, mul_assoc, he.eq]
  let y₁ : I := f y • p
  have hy₁ : f y₁ = f y := by
    rw [map_smul]
    change f y * f p = f y
    rw [hp, hye]
  have hy₁L : (y₁ : R) ∈ L := L.smul_mem (f y) (Ideal.mem_span_singleton_self _)
  have hyker : y - y₁ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hy₁, sub_self]
  have hyK : (↑(y - y₁) : R) ∈ K := Submodule.mem_map_of_mem hyker
  have hyc : (y : R) * c = (y₁ : R) := by
    have hkc' := hcK _ hyK
    change ((y : R) - (y₁ : R)) * c = 0 at hkc'
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hLg ▸ hy₁L)
    rw [sub_mul, sub_eq_zero] at hkc'
    rw [hkc', ← ha, mul_assoc, hgc]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hLg ▸ hy₁L)
  have haI : a • gI = y₁ := Subtype.ext ha
  change f y = (y : R) * (c * f gI)
  rw [← mul_assoc, hyc, ← ha]
  have hgfix : g * f gI = f gI := by
    have hgIeq : g • gI = gI := Subtype.ext hg.eq
    exact (f.map_smul g gI).symm.trans (congrArg f hgIeq)
  rw [mul_assoc, hgfix]
  exact hy₁.symm.trans ((congrArg f haI).symm.trans (map_smul f a gI))

/-- A semiprimitive, right FI-injective, strongly π-regular ring is regular. -/
theorem regular_of_P_108_right_of_P_45 (hJ : Ring.jacobson R = ⊥)
    (hFI : P_108.right R) (hπ : P_45 R) : IsVonNeumannRegular R := by
  have h : P_6 R := hJ
  have hJop : Ring.jacobson Rᵐᵒᵖ = ⊥ := P_6.symmetric h
  have hreg := FIPiRegular.isVonNeumannRegular_of_forall_isNilpotent
    (T_125 (P_45.symmetric hπ))
    (fun z hz => FIPiRegular.isRegular_of_isNilpotent hFI hJop hz)
  exact (P_14.symmetric_iff R).mpr hreg

/-- A regular right self-injective ring is left self-injective if every
nonzero central corner contains a nonzero central left self-injective corner. -/
theorem injective_of_dense_central_corners (hQ : IsVonNeumannRegular Q)
    (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    (hdense : ∀ h : Q, IsIdempotentElem h → h ∈ Set.center Q → h ≠ 0 →
      ∃ (e : Q) (he : IsIdempotentElem e), e ∈ Set.center Q ∧ e ≠ 0 ∧ e * h = e ∧
        Module.Injective he.Corner he.Corner) : Module.Injective Q Q := by
  let Good (e : Q) := ∃ he : IsIdempotentElem e, e ∈ Set.center Q ∧ e ≠ 0 ∧
    Module.Injective he.Corner he.Corner
  have hop_reg : IsVonNeumannRegular Qᵐᵒᵖ := P_14.symmetric hQ
  let GoodOp (e : Qᵐᵒᵖ) := Good e.unop
  have hop_center (e : Qᵐᵒᵖ) : e ∈ Set.center Qᵐᵒᵖ ↔ e.unop ∈ Set.center Q := by
    rw [Semigroup.mem_center_iff, Semigroup.mem_center_iff]
    constructor
    · intro he q
      exact (congrArg MulOpposite.unop (he (MulOpposite.op q))).symm
    · intro he q
      exact MulOpposite.unop_injective (he q.unop).symm
  obtain ⟨F, hFgood, hForth, hFfaith⟩ :=
    exists_orthogonal_central_family (isSemiprime_of_isVonNeumannRegular hop_reg)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hop_reg) (isCSRing_of_injective hQr)
      (Q := GoodOp)
      (fun e ⟨_, hc, hne, _⟩ => ⟨(hop_center e).mpr hc, fun h => hne (congrArg MulOpposite.unop h)⟩)
      (fun h hh hc hne => by
        have hhu : IsIdempotentElem h.unop := congrArg MulOpposite.unop hh.eq
        obtain ⟨e, he, hec, hne', hle, hinj⟩ := hdense _ hhu ((hop_center h).mp hc)
          (fun hzero => hne (MulOpposite.unop_injective hzero))
        exact ⟨MulOpposite.op e, ⟨he, hec, hne', hinj⟩, MulOpposite.unop_injective
          (((Semigroup.mem_center_iff.mp hec) h.unop).trans hle)⟩)
  let w (e : F) : Q := e.val.unop
  have hgood (e : F) : Good (w e) := hFgood e e.property
  have hw (e : F) := (hgood e).choose_spec
  refine PIRegularSI.injective_of_central_family (fun e => (hgood e).choose) (fun e => (hw e).1)
    ?_ ?_ (fun e => (hw e).2.2)
  · intro r hr
    have hr' : MulOpposite.op r = 0 := hFfaith _ (fun e he =>
      MulOpposite.unop_injective
        (((Semigroup.mem_center_iff.mp (hw ⟨e, he⟩).1) r).symm.trans (hr ⟨e, he⟩)))
    exact MulOpposite.op_injective hr'
  · intro c hc
    obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal' (ι := F) (Module.Baer.of_injective hQr)
      (h := fun e => e.val) (c := fun e => MulOpposite.op (c e))
      (fun e f hne => hForth e e.property f f.property (fun h => hne (Subtype.ext h)))
      (fun e => MulOpposite.unop_injective
        (((Semigroup.mem_center_iff.mp (hw e).1) (c e)).trans (hc e)))
    exact ⟨m.unop, fun e => (((Semigroup.mem_center_iff.mp (hw e).1) m.unop).symm.trans
      (congrArg MulOpposite.unop (hm e)))⟩

/-- A central corner of a right self-injective ring is right self-injective. -/
theorem right_injective_central_corner (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    {e : Q} (he : IsIdempotentElem e) (hc : e ∈ Set.center Q) : P_80.right he.Corner := by
  let e' := MulOpposite.op e
  have he' : IsIdempotentElem e' := congrArg MulOpposite.op he.eq
  have hc' : e' ∈ Set.center Qᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun x =>
    MulOpposite.unop_injective ((Semigroup.mem_center_iff.mp hc x.unop).symm)
  exact P_80.well_defined (opCornerEquiv' he he').symm (PIRegularSI.injective_corner he' hc' hQr)

/-- In a regular right self-injective ring, a strongly π-regular central
corner is left self-injective. -/
theorem injective_central_corner_of_P_45 (hQ : IsVonNeumannRegular Q)
    (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ) {e : Q} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center Q) (hπ : P_45 he.Corner) : Module.Injective he.Corner he.Corner :=
  (T_101245_mirror ⟨Corner.isVonNeumannRegular he hQ, right_injective_central_corner hQr he hc, hπ⟩).1

/-- An abelian central corner of a regular right self-injective ring is left self-injective. -/
theorem injective_central_corner_of_abelian (hQ : IsVonNeumannRegular Q)
    (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ) {e : Q} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center Q) (hab : IsAbelianIdem e) : Module.Injective he.Corner he.Corner :=
  P_80_left_of_P_12_of_P_80_right (P_12_corner_of_isAbelianIdem hQ he hab)
    (right_injective_central_corner hQr he hc)

private theorem exists_offDiagonal_of_not_isAbelianIdem {h : Q} (hh : IsIdempotentElem h)
    (hab : ¬ IsAbelianIdem h) : ∃ f x : Q, IsIdempotentElem f ∧ h * f = f ∧ f * h = f ∧
      x ≠ 0 ∧ f * x = x ∧ x * f = 0 := by
  classical
  by_contra! hzero
  apply hab
  intro f hf hhf hfh s
  have h₁ : f * s * (h - f) = 0 := by
    by_contra hn
    exact hzero f _ hf hhf hfh hn
      (by rw [← mul_assoc f, ← mul_assoc f f, hf.eq])
      (by rw [mul_assoc, sub_mul, hhf, hf.eq, sub_self, mul_zero])
  have hg : IsIdempotentElem (h - f) := by
    change (h - f) * (h - f) = h - f
    rw [sub_mul, mul_sub h, mul_sub f, hh.eq, hf.eq, hhf, hfh, sub_self, sub_zero]
  have hgh : (h - f) * h = h - f := by rw [sub_mul, hh.eq, hfh]
  have hhg : h * (h - f) = h - f := by rw [mul_sub, hh.eq, hhf]
  have h₂ : (h - f) * s * f = 0 := by
    by_contra hn
    exact hzero (h - f) _ hg hhg hgh hn
      (by rw [← mul_assoc (h - f), ← mul_assoc (h - f) (h - f), hg.eq])
      (by rw [mul_assoc, mul_sub f, hfh, hf.eq, sub_self, mul_zero])
  have heq₁ : f * s * h = f * s * f := sub_eq_zero.mp (by simpa only [mul_sub] using h₁)
  have heq₂ : h * s * f = f * s * f := sub_eq_zero.mp (by simpa only [sub_mul] using h₂)
  calc
    f * (h * s * h) = f * h * s * h := by noncomm_ring
    _ = f * s * f := by rw [hfh, heq₁]
    _ = h * s * f := heq₂.symm
    _ = h * s * h * f := by rw [mul_assoc (h * s), hhf]

/-- Every nonabelian central corner contains a nonzero idempotent coming from
the regular subring whose principal right ideal embeds in its complement.
The elements witnessing subequivalence are returned as off-diagonal factors. -/
theorem exists_paired_idempotent_of_not_isAbelianIdem (hR : IsVonNeumannRegular R)
    (j : R →+* Q)
    (hdense : ∀ x : Q, x ≠ 0 → ∃ (a : R) (t : Q), a ≠ 0 ∧ j a = x * t)
    {h : Q} (hh : IsIdempotentElem h) (hab : ¬ IsAbelianIdem h) :
    ∃ (p : R) (u v : Q), IsIdempotentElem p ∧ p ≠ 0 ∧ h * j p = j p ∧
      j p * u = u ∧ u * j p = 0 ∧ j p * v = 0 ∧ v * j p = v ∧ u * v = j p := by
  obtain ⟨f, x, _, hhf, _, hx, hfx, hxf⟩ := exists_offDiagonal_of_not_isAbelianIdem hh hab
  obtain ⟨a, t, ha, hja⟩ := hdense x hx
  obtain ⟨b, hb⟩ := hR a
  let p := a * b
  have hpa : p * a = a := by rw [show p * a = a * b * a from rfl, ← hb]
  have hp : IsIdempotentElem p := by
    change p * (a * b) = p
    rw [← mul_assoc, hpa]
  have hp0 : p ≠ 0 := fun hzero => ha (by simpa [hzero] using hpa.symm)
  have hpx : j p = x * (t * j b) := by simp only [p, map_mul, hja, mul_assoc]
  have hfp : f * j p = j p := by rw [hpx, ← mul_assoc, hfx]
  have hhp : h * j p = j p := by rw [← hfp, ← mul_assoc, hhf]
  have hxp : x * j p = 0 := by rw [← hfp, ← mul_assoc, hxf, zero_mul]
  let u := j p * x
  let v := (1 - j p) * (t * j b) * j p
  have hpj := hp.map j
  have hux : u * j p = 0 := by rw [show u = j p * x from rfl, mul_assoc, hxp, mul_zero]
  have hpv : j p * v = 0 := by
    change j p * ((1 - j p) * (t * j b) * j p) = 0
    rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hpj.eq, sub_self, zero_mul, zero_mul]
  refine ⟨p, u, v, hp, hp0, hhp, ?_, hux, hpv, ?_, ?_⟩
  · change j p * (j p * x) = j p * x
    rw [← mul_assoc, hpj.eq]
  · change (1 - j p) * (t * j b) * j p * j p = v
    rw [mul_assoc ((1 - j p) * (t * j b)), hpj.eq]
  · change (j p * x) * ((1 - j p) * (t * j b) * j p) = j p
    have hcut : x * (1 - j p) = x := by rw [mul_sub, mul_one, hxp, sub_zero]
    rw [mul_assoc, ← mul_assoc x, ← mul_assoc x, hcut, ← hpx]
    simp only [hpj.eq]

/-- Terminal descent from captured central factors. The support hypothesis is
needed only for paired idempotents beneath a nonabelian central idempotent. -/
theorem P_108_left_of_captured_central_corners
    (hJ : Ring.jacobson R = ⊥) (hFI : P_108.right R) (hπ : P_45 R)
    (j : R →+* Q) (hj : Function.Injective j) (hQ : IsVonNeumannRegular Q)
    (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    (hdense : ∀ x : Q, x ≠ 0 → ∃ (a : R) (t : Q), a ≠ 0 ∧ j a = x * t)
    (hcorner : ∀ e : R, IsIdempotentElem e → ∀ q : Q,
      (1 - j e) * q * j e ∈ Set.range j)
    (hsupport : ∀ (h : Q) (p : R) (u v : Q), IsIdempotentElem h → h ∈ Set.center Q →
      IsIdempotentElem p → p ≠ 0 → h * j p = j p →
      j p * u = u → u * j p = 0 → j p * v = 0 → v * j p = v → u * v = j p →
      ∃ (z : Q) (hz : IsIdempotentElem z), z ∈ Set.center Q ∧ z ≠ 0 ∧ z * h = z ∧
        ∀ x : hz.Corner, x.val ∈ Set.range j) : P_108.left R := by
  have hR := regular_of_P_108_right_of_P_45 hJ hFI hπ
  refine P_108_left_of_baer hR j hj (Module.Baer.of_injective
    (injective_of_dense_central_corners hQ hQr ?_)) hcorner
  intro h hh hc hne
  by_cases hab : IsAbelianIdem h
  · exact ⟨h, hh, hc, hne, hh.eq, injective_central_corner_of_abelian hQ hQr hh hc hab⟩
  obtain ⟨p, u, v, hp, hp₀, hhp, hpu, hup, hpv, hvp, huv⟩ :=
    exists_paired_idempotent_of_not_isAbelianIdem hR j hdense hh hab
  obtain ⟨z, hz, hzc, hz₀, hzh, hcap⟩ :=
    hsupport h p u v hh hc hp hp₀ hhp hpu hup hpv hvp huv
  let ρ := (PIRegularSI.cproj hz hzc).comp j
  have hρ : Function.Surjective ρ := by
    intro x
    obtain ⟨y, hy⟩ := hcap x
    refine ⟨y, ?_⟩
    change PIRegularSI.cproj hz hzc (j y) = x
    rw [hy, PIRegularSI.cproj_corner]
  have hπz : P_45 hz.Corner := by
    intro x
    obtain ⟨y, rfl⟩ := hρ x
    obtain ⟨n, w, hn, hw⟩ := hπ y
    exact ⟨n, ρ w, hn, by simpa only [map_mul, map_pow] using congrArg ρ hw⟩
  exact ⟨z, hz, hzc, hz₀, hzh, injective_central_corner_of_P_45 hQ hQr hz hzc hπz⟩

/-- A directly finite regular right self-injective overring suffices for
FI descent when paired idempotents of the subring generate captured ideals.
Generalized comparability supplies a central fragment of each such ideal.
-/
theorem P_108_left_of_captured_paired_ideals
    (hJ : Ring.jacobson R = ⊥) (hFI : P_108.right R) (hπ : P_45 R)
    (j : R →+* Q) (hj : Function.Injective j) (hQ : IsVonNeumannRegular Q)
    (hQr : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ) (hDF : IsDedekindFiniteMonoid Q)
    (hdense : ∀ x : Q, x ≠ 0 → ∃ (a : R) (t : Q), a ≠ 0 ∧ j a = x * t)
    (hcorner : ∀ e : R, IsIdempotentElem e → ∀ q : Q,
      (1 - j e) * q * j e ∈ Set.range j)
    (hpaired : ∀ (p : R) (u v : Q), IsIdempotentElem p →
      j p * u = u → u * j p = 0 → j p * v = 0 → v * j p = v → u * v = j p →
      ∀ a b : Q, a * j p * b ∈ Set.range j) : P_108.left R := by
  let _ : IsDedekindFiniteMonoid Q := hDF
  refine P_108_left_of_captured_central_corners hJ hFI hπ j hj hQ hQr hdense hcorner ?_
  intro h p u v hh hc hp hp₀ hhp hpu hup hpv hvp huv
  let m := MulOpposite.op (j p)
  let w := MulOpposite.op h
  have hm : IsIdempotentElem m := congrArg MulOpposite.op (hp.map j).eq
  have hw : IsIdempotentElem w := congrArg MulOpposite.op hh.eq
  have hwc : w ∈ Set.center Qᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun x =>
    MulOpposite.unop_injective ((Semigroup.mem_center_iff.mp hc x.unop).symm)
  have hmw : m * w ≠ 0 := by
    intro heq
    have hz : j p = 0 := hhp.symm.trans (congrArg MulOpposite.unop heq)
    exact hp₀ (hj (hz.trans (map_zero j).symm))
  obtain ⟨z, hz, hzc, hz₀, hzw, L, ⟨α, β, hsum⟩, _⟩ :=
    SPRRegularSI.exists_countData (P_14.symmetric hQ) hQr hm hw hwc hmw
  have hzu : IsIdempotentElem z.unop := congrArg MulOpposite.unop hz.eq
  have hzuc : z.unop ∈ Set.center Q := Semigroup.mem_center_iff.mpr fun x =>
    (congrArg MulOpposite.unop (Semigroup.mem_center_iff.mp hzc (MulOpposite.op x))).symm
  have hzuh : z.unop * h = z.unop :=
    (Semigroup.mem_center_iff.mp hzuc h).symm.trans (congrArg MulOpposite.unop hzw)
  refine ⟨z.unop, hzu, hzuc, fun hzun => hz₀ (MulOpposite.unop_injective hzun), hzuh, ?_⟩
  intro x
  have hsumu : ∑ i ∈ Finset.range (L + 2), (β i).unop * j p * (α i).unop = z.unop := by
    simpa only [m, Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc]
      using congrArg MulOpposite.unop hsum
  have hterm : ∑ i ∈ Finset.range (L + 2), ((β i).unop * j p * (α i).unop) * x.val ∈ j.range :=
    j.range.sum_mem fun i _ => by
      rw [mul_assoc ((β i).unop * j p)]
      exact hpaired p u v hp hpu hup hpv hvp huv _ _
  have hx : (∑ i ∈ Finset.range (L + 2), ((β i).unop * j p * (α i).unop) * x.val) = x.val :=
    (Finset.sum_mul ..).symm.trans ((congrArg (fun r : Q => r * x.val) hsumu).trans
      (Corner.mul_val hzu x))
  exact hx ▸ hterm

end DartLean.FIQuotientDescent
