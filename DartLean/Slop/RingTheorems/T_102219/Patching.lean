module

public import DartLean.Slop.RingTheorems.T_102219.Hulls

@[expose] public section

/-! # Patching over simple quotients of the two hulls -/

namespace DartLean.BilateralFPF

variable {R : Type*} [Ring R]

namespace OreHull

variable (H : OreHull R)

/-- The map from the original ring to a simple quotient of the hull. -/
def stalk (I : TwoSidedIdeal H.B) : R →+* I.ringCon.Quotient :=
  I.ringCon.mk'.comp H.hom

theorem stalk_clears (I : TwoSidedIdeal H.B) :
    ClearsLeft (H.stalk I) ∨ ClearsRight (H.stalk I) := by
  rcases H.clears with h | h
  · exact Or.inl fun x => by
      obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
      obtain ⟨d, b, hu, hb⟩ := h y
      exact ⟨d, b, hu.map I.ringCon.mk', by
        simp only [stalk, RingHom.comp_apply, ← map_mul, hb]⟩
  · exact Or.inr fun x => by
      obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
      obtain ⟨d, b, hu, hb⟩ := h y
      exact ⟨d, b, hu.map I.ringCon.mk', by
        simp only [stalk, RingHom.comp_apply, ← map_mul, hb]⟩

private theorem eq_zero_or_one_of_coatom {I : TwoSidedIdeal H.B} (hI : IsCoatom I)
    {e : H.B} (he : IsIdempotentElem e) (hec : e ∈ Set.center H.B) :
    I.ringCon.mk' e = 0 ∨ I.ringCon.mk' e = 1 := by
  let : IsSimpleRing I.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient I hI
  apply eq_zero_or_one_of_central_idem (he.map I.ringCon.mk')
  apply Semigroup.mem_center_iff.mpr
  intro x
  obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective x
  simpa only [map_mul] using congrArg I.ringCon.mk' (Semigroup.mem_center_iff.mp hec x)

private theorem eq_zero_iff {B : Type*} [Ring B] (I : TwoSidedIdeal B) (x : B) :
    I.ringCon.mk' x = 0 ↔ x ∈ I := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']

private theorem unit_cut {I : TwoSidedIdeal H.B} (hI : IsCoatom I) {a : H.B}
    (h : IsUnit (I.ringCon.mk' a)) :
    ∃ e : H.B, IsIdempotentElem e ∧ e ∈ Set.center H.B ∧ e ∉ I ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → IsUnit (J.ringCon.mk' a) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := I.ringCon.mk'_surjective (↑u⁻¹)
  have hab : a * b - 1 ∈ I := (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self])
  have hba : b * a - 1 ∈ I := (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.inv_mul, sub_self])
  obtain ⟨c, hc, hcc, hc0, hcI⟩ := exists_central_cut_of_mem_twoSidedIdeal H.supports hab
  obtain ⟨d, hd, hdc, hd0, hdI⟩ := exists_central_cut_of_mem_twoSidedIdeal H.supports hba
  have hcd : Commute c d := (Semigroup.mem_center_iff.mp hdc c)
  have h1cd : 1 - c * d ∈ I := by
    rw [show 1 - c * d = (1 - c) + c * (1 - d) by noncomm_ring]
    exact I.add_mem hcI (I.mul_mem_left _ _ hdI)
  refine ⟨c * d, IsIdempotentElem.mul_of_commute hcd hc hd, (Subring.center _).mul_mem hcc hdc, ?_, ?_⟩
  · intro heI
    exact hI.1 (I.eq_top (by simpa using I.add_mem h1cd heI))
  · intro J hJ heJ
    have h1 := (H.eq_zero_or_one_of_coatom hJ (IsIdempotentElem.mul_of_commute hcd hc hd)
      ((Subring.center _).mul_mem hcc hdc)).resolve_left (fun hzero => heJ ((eq_zero_iff J _).mp hzero))
    have hL : c * d * (a * b - 1) = 0 := by
      rw [hcd.eq, mul_assoc, hc0, mul_zero]
    have hR : c * d * (b * a - 1) = 0 := by rw [mul_assoc, hd0, mul_zero]
    have hL' := congrArg J.ringCon.mk' hL
    have hR' := congrArg J.ringCon.mk' hR
    rw [map_mul, h1, one_mul, map_sub, map_mul, map_one, map_zero, sub_eq_zero] at hL' hR'
    exact isUnit_iff_exists.mpr ⟨J.ringCon.mk' b, hL', hR'⟩

/-- Patch local witnesses using lifts of central selectors. The auxiliary condition is
preserved by switching between witnesses on a lifted selector. -/
theorem patch (P : R → Prop) (hP : ∃ r, P r)
    (hswitch : ∀ (t a b : R), IsIdempotentElem (H.hom t) → H.hom t ∈ Set.center H.B →
      P a → P b → P (t * a + (1 - t) * b))
    (Q : ∀ I : TwoSidedIdeal H.B, I.ringCon.Quotient → Prop)
    (hloc : ∀ I : TwoSidedIdeal H.B, IsCoatom I → ∃ e r, IsIdempotentElem e ∧
      e ∈ Set.center H.B ∧ e ∉ I ∧ P r ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → Q J (H.stalk J r)) :
    ∃ r, P r ∧ ∀ I : TwoSidedIdeal H.B, IsCoatom I → Q I (H.stalk I r) := by
  let Good (e : H.B) := IsIdempotentElem e ∧ e ∈ Set.center H.B ∧
    ∃ r, P r ∧ ∀ I : TwoSidedIdeal H.B, IsCoatom I → e ∉ I → Q I (H.stalk I r)
  have hzero : Good 0 := by
    obtain ⟨r, hr⟩ := hP
    exact ⟨IsIdempotentElem.zero, (Subring.center H.B).zero_mem, r, hr,
      fun I _ hx => (hx I.zero_mem).elim⟩
  have hjoin {e d : H.B} (he : Good e) (hd : Good d) :
      ∃ c : H.B, Good c ∧ c * e = e ∧ c * d = d := by
    obtain ⟨hei, hec, a, ha, hQa⟩ := he
    obtain ⟨hdi, hdc, b, hb, hQb⟩ := hd
    let c := e + (1 - e) * d
    have hde : d * e = e * d := Semigroup.mem_center_iff.mp hec d
    have hce : c * e = e := by
      dsimp [c]
      rw [add_mul, hei.eq, mul_assoc, hde, ← mul_assoc, sub_mul, one_mul, hei.eq, sub_self,
        zero_mul, add_zero]
    have hcd : c * d = d := by
      dsimp [c]
      rw [add_mul, mul_assoc, hdi.eq, sub_mul, one_mul]
      abel
    have hci : IsIdempotentElem c := by
      change c * (e + (1 - e) * d) = c
      rw [mul_add, hce, ← mul_assoc, mul_sub, mul_one, hce, sub_mul, hcd]
      dsimp [c]
      rw [sub_mul, one_mul]
    have hcc : c ∈ Set.center H.B := (Subring.center _).add_mem hec
      ((Subring.center _).mul_mem (one_sub_mem_center hec) hdc)
    obtain ⟨t, ht⟩ := H.lift_idem e hei hec
    refine ⟨c, ⟨hci, hcc, t * a + (1 - t) * b, hswitch _ _ _ (ht.symm ▸ hei)
      (ht.symm ▸ hec) ha hb, ?_⟩, hce, hcd⟩
    intro I hI hnot
    have hf : H.stalk I t = I.ringCon.mk' e := congrArg I.ringCon.mk' ht
    rcases H.eq_zero_or_one_of_coatom hI hei hec with h | h
    · have hnot' : d ∉ I := fun hdI => hnot (I.add_mem ((eq_zero_iff I _).mp h)
        (I.mul_mem_left _ _ hdI))
      simpa only [map_add, map_sub, map_one, map_mul, hf, h, zero_mul, sub_zero, one_mul,
        zero_add] using hQb I hI hnot'
    · let : IsSimpleRing I.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient I hI
      have hnot' : e ∉ I := fun heI => one_ne_zero (h.symm.trans ((eq_zero_iff I _).mpr heI))
      simpa only [map_add, map_sub, map_one, map_mul, hf, h, one_mul, sub_self, zero_mul,
        add_zero] using hQa I hI hnot'
  let J := TwoSidedIdeal.mk' {x : H.B | ∃ e, Good e ∧ e * x = x}
    ⟨0, hzero, zero_mul _⟩
    (by
      rintro x y ⟨e, he, hex⟩ ⟨d, hd, hdy⟩
      obtain ⟨c, hc, hce, hcd⟩ := hjoin he hd
      exact ⟨c, hc, by
        rw [mul_add, ← hex, ← hdy]
        simp only [← mul_assoc, hce, hcd]⟩)
    (by rintro x ⟨e, he, hex⟩; exact ⟨e, he, by rw [mul_neg, hex]⟩)
    (by
      rintro x y ⟨e, he, hey⟩
      exact ⟨e, he, by rw [← mul_assoc, ← Semigroup.mem_center_iff.mp he.2.1 x, mul_assoc, hey]⟩)
    (by rintro x y ⟨e, he, hex⟩; exact ⟨e, he, by rw [← mul_assoc, hex]⟩)
  have htop : J = ⊤ := by
    by_contra hn
    obtain ⟨I, hI, hle⟩ := TwoSidedIdeal.exists_le_coatom hn
    obtain ⟨e, r, hei, hec, hnot, hr, hQ⟩ := hloc I hI
    apply hnot
    apply hle
    dsimp only [J]
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨e, ⟨hei, hec, r, hr, hQ⟩, hei.eq⟩
  have h1 : (1 : H.B) ∈ J := htop ▸ TwoSidedIdeal.mem_top _
  dsimp only [J] at h1
  rw [TwoSidedIdeal.mem_mk'] at h1
  obtain ⟨e, he, h⟩ := h1
  obtain ⟨r, hr, hQr⟩ := he.2.2
  rw [mul_one] at h
  exact ⟨r, hr, fun I hI => hQr I hI (h ▸ fun h1 => hI.1 (I.eq_top h1))⟩

private theorem eq_zero_of_mem_coatoms (a : H.B)
    (ha : ∀ I : TwoSidedIdeal H.B, IsCoatom I → a ∈ I) : a = 0 := by
  obtain ⟨e, he, hec, hea, heI⟩ := H.supports a
  by_contra hne
  let J := TwoSidedIdeal.span ({1 - e} : Set H.B)
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : H.B) ∈ J := htop ▸ TwoSidedIdeal.mem_top _
    obtain ⟨n, l, r, hs⟩ := QF101343.exists_sum_of_mem_span h1
    have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have he0 : e = 0 := by
      conv_lhs => rw [← mul_one e, hs, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [← mul_assoc, ← mul_assoc, ← Semigroup.mem_center_iff.mp hec (l i),
        mul_assoc (l i), hz, mul_zero, zero_mul]
    exact hne (by simpa [he0] using hea.symm)
  obtain ⟨I, hI, hle⟩ := TwoSidedIdeal.exists_le_coatom hJ
  have hem : e ∈ I := (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (ha I hI))) heI
  have hcom : 1 - e ∈ I := hle (TwoSidedIdeal.subset_span rfl)
  exact hI.1 (I.eq_top (by simpa using I.add_mem hcom hem))

/-- A unit in every simple quotient of a regular hull is a unit. -/
theorem isUnit_of_stalk_units (b : H.B)
    (h : ∀ I : TwoSidedIdeal H.B, IsCoatom I → IsUnit (I.ringCon.mk' b)) : IsUnit b := by
  obtain ⟨c, hc⟩ := H.regular b
  have hi {I : TwoSidedIdeal H.B} (hI : IsCoatom I) :
      I.ringCon.mk' b * I.ringCon.mk' c * I.ringCon.mk' b = I.ringCon.mk' b := by
    simpa only [map_mul] using congrArg I.ringCon.mk' hc.symm
  have hl := H.eq_zero_of_mem_coatoms (b * c - 1) (fun I hI => (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact (h I hI).mul_left_inj.mp ((hi (I := I) hI).trans (one_mul _).symm)))
  have hr := H.eq_zero_of_mem_coatoms (c * b - 1) (fun I hI => (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact (h I hI).mul_right_inj.mp (by simpa only [mul_assoc, mul_one] using hi (I := I) hI)))
  exact isUnit_iff_exists.mpr ⟨c, sub_eq_zero.mp hl, sub_eq_zero.mp hr⟩

/-- A lifted central selector maps to zero or one in an order whenever the order kills the
kernel of the hull map. -/
private theorem selector_of_ker_le {A : Type*} [Ring A] [IsSimpleRing A] (f : R →+* A)
    (hf : ClearsLeft f ∨ ClearsRight f) (hker : TwoSidedIdeal.ker H.hom ≤ TwoSidedIdeal.ker f)
    {t : R} (ht : IsIdempotentElem (H.hom t)) (htc : H.hom t ∈ Set.center H.B) :
    f t = 0 ∨ f t = 1 := by
  have heq {a b : R} (h : H.hom a = H.hom b) : f a = f b :=
    sub_eq_zero.mp (by
      rw [← map_sub, ← TwoSidedIdeal.mem_ker]
      exact hker ((TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, h, sub_self])))
  refine eq_zero_or_one_of_central_idem (show f t * f t = f t from
    (map_mul f t t).symm.trans (heq (by rw [map_mul, ht.eq]))) ?_
  apply mem_center_of_commutes f hf
  intro r
  exact (map_mul f t r).symm.trans ((heq (by
    simp only [map_mul, Semigroup.mem_center_iff.mp htc (H.hom r)])).trans (map_mul f r t))

/-- If an order kills the kernel of the hull, some simple quotient of the hull has kernel
contained in the kernel of the order. The proof patches the complementary selectors that
would exist if every simple quotient had an element surviving in the order. -/
private theorem exists_coatom_ker_le {A : Type*} [Ring A] [IsSimpleRing A] (f : R →+* A)
    (hf : ClearsLeft f ∨ ClearsRight f) (hker : TwoSidedIdeal.ker H.hom ≤ TwoSidedIdeal.ker f) :
    ∃ I : TwoSidedIdeal H.B, IsCoatom I ∧ TwoSidedIdeal.ker (H.stalk I) ≤ TwoSidedIdeal.ker f := by
  by_contra! h
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
      ∃ e r, IsIdempotentElem e ∧ e ∈ Set.center H.B ∧ e ∉ I ∧ f r = 0 ∧
        ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → H.stalk J r = 1 := by
    obtain ⟨b, hb, hb'⟩ := not_le_iff_exists_mem_notMem.mp (h I hI)
    have hbI := (eq_zero_iff I _).mp ((TwoSidedIdeal.mem_ker (H.stalk I)).mp hb)
    obtain ⟨e, he, hec, heb, heI⟩ := H.supports (H.hom b)
    have heI' : e ∈ I := (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hbI)) heI
    obtain ⟨t, ht⟩ := H.lift_idem e he hec
    have ht1 : f t = 1 := (H.selector_of_ker_le f hf hker
      (ht.symm ▸ he) (ht.symm ▸ hec)).resolve_left (fun ht0 => hb' (by
        have hzero : (t * b - b) ∈ TwoSidedIdeal.ker H.hom :=
          (TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, map_mul, ht, heb, sub_self])
        have heq := (TwoSidedIdeal.mem_ker _).mp (hker hzero)
        rw [map_sub, map_mul, ht0, zero_mul, zero_sub, neg_eq_zero] at heq
        exact (TwoSidedIdeal.mem_ker _).mpr heq))
    refine ⟨1 - e, 1 - t, he.one_sub, one_sub_mem_center hec, ?_, by simp [ht1], ?_⟩
    · intro he'
      exact hI.1 (I.eq_top (by simpa using I.add_mem he' heI'))
    · intro J hJ hnot
      have h := H.eq_zero_or_one_of_coatom hJ he.one_sub (one_sub_mem_center hec)
      change J.ringCon.mk' (H.hom (1 - t)) = 1
      rw [map_sub, map_one, ht]
      simpa only [map_sub, map_one] using h.resolve_left (fun hz => hnot ((eq_zero_iff J _).mp hz))
  obtain ⟨r, hr, h1⟩ := H.patch (fun r => f r = 0) ⟨0, map_zero _⟩
    (fun t a b _ _ ha hb => by simp [ha, hb]) (fun _ x => x = 1) hloc
  have heq : H.hom r = 1 := sub_eq_zero.mp (H.eq_zero_of_mem_coatoms _ (fun I hI =>
    (eq_zero_iff I _).mp (by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (h1 I hI))))
  have hz : r - 1 ∈ TwoSidedIdeal.ker H.hom := (TwoSidedIdeal.mem_ker _).mpr (by simp [heq])
  have := (TwoSidedIdeal.mem_ker _).mp (hker hz)
  simp [hr] at this

private theorem correct_at {A : Type*} [Ring A] [IsSimpleRing A] [IsSemisimpleRing Aᵐᵒᵖ]
    (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f) (C : Ideal R)
    (hC : ∃ c ∈ C, IsUnit (f c)) (K : TwoSidedIdeal R) (hK : ¬ K ≤ TwoSidedIdeal.ker f) (b : R) :
    ∃ z, z ∈ C ∧ z ∈ K ∧ IsUnit (f (b + z)) := by
  obtain ⟨x, hx, hx'⟩ := not_le_iff_exists_mem_notMem.mp hK
  obtain ⟨k, hk, hu⟩ := exists_unit_in_ideal f hf K ⟨x, hx,
    fun hz => hx' ((TwoSidedIdeal.mem_ker _).mpr hz)⟩
  obtain ⟨c, hc, hcu⟩ := hC
  obtain ⟨z, hz, hzU⟩ := exists_unit_add f hf (C ⊓ K.asIdeal) (fun y hy =>
    (hu.mul hcu).mul_right_inj.mp (by
      have hz := hy (k * c) ⟨C.mul_mem_left _ hc, K.mul_mem_right _ _ hk⟩
      rw [map_mul] at hz
      rwa [mul_zero])) b
  exact ⟨z, hz.1, hz.2, hzU⟩

private theorem patch_units (C : Ideal R) (hc : ∀ I : TwoSidedIdeal H.B, IsCoatom I →
    ∃ c ∈ C, IsUnit (H.stalk I c)) : ∃ c ∈ C, IsUnit (H.hom c) := by
  obtain ⟨r, hr, hu⟩ := H.patch (fun r => r ∈ C) ⟨0, C.zero_mem⟩
    (fun t a b _ _ ha hb => C.add_mem (C.mul_mem_left t ha) (C.mul_mem_left (1 - t) hb))
    (fun _ x => IsUnit x) (by
      intro I hI
      obtain ⟨c, hc', hu⟩ := hc I hI
      obtain ⟨e, he, hec, heI, hU⟩ := H.unit_cut hI hu
      exact ⟨e, c, he, hec, heI, hc', hU⟩)
  exact ⟨r, hr, H.isUnit_of_stalk_units _ hu⟩

/-- Patch units in two hulls simultaneously. Corrections in the kernel of the opposite hull
preserve the units already obtained there. -/
theorem patch_bilateral (L : OreHull R) (C : Ideal R)
    (hH : ∀ I : TwoSidedIdeal H.B, IsCoatom I → ∃ c ∈ C, IsUnit (H.stalk I c))
    (hL : ∀ I : TwoSidedIdeal L.B, IsCoatom I → ∃ c ∈ C, IsUnit (L.stalk I c)) :
    ∃ c ∈ C, IsUnit (H.hom c) ∧ IsUnit (L.hom c) := by
  obtain ⟨b, hb, hbL⟩ := L.patch_units C hL
  let KH := TwoSidedIdeal.ker H.hom
  let KL := TwoSidedIdeal.ker L.hom
  have choose_at (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
      ∃ r ∈ C, IsUnit (L.hom r) ∧ IsUnit (H.stalk I r) := by
    let f := H.stalk I
    let : IsSimpleRing I.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient I hI
    let : IsSemisimpleRing I.ringCon.Quotient := H.semisimple I hI
    have hf := H.stalk_clears I
    by_cases h : KL ≤ TwoSidedIdeal.ker f
    · obtain ⟨J, hJ, hJle⟩ := L.exists_coatom_ker_le f hf h
      let g := L.stalk J
      let : IsSimpleRing J.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient J hJ
      let : IsSemisimpleRing J.ringCon.Quotient := L.semisimple J hJ
      have hg := L.stalk_clears J
      by_cases he : TwoSidedIdeal.ker f ≤ TwoSidedIdeal.ker g
      · have hk := le_antisymm he hJle
        have hz (x : R) : f x = 0 ↔ g x = 0 := by rw [← TwoSidedIdeal.mem_ker, hk, TwoSidedIdeal.mem_ker]
        have hgb : IsUnit (g b) := hbL.map J.ringCon.mk'
        refine ⟨b, hb, hbL, ?_⟩
        rw [isUnit_iff_regular_image f hf]
        simpa only [hz] using (isUnit_iff_regular_image g hg b).mp hgb
      · obtain ⟨a, ha, hau⟩ := hH I hI
        obtain ⟨z, hz, hzK, hzu⟩ := correct_at g hg C (hL J hJ) (TwoSidedIdeal.ker f) he a
        obtain ⟨e, hei, hec, heJ, hcut⟩ := L.unit_cut hJ hzu
        obtain ⟨t, ht⟩ := L.lift_idem e hei hec
        have hgt : g t = 1 := by
          simpa [g, stalk, ht] using (L.eq_zero_or_one_of_coatom hJ hei hec).resolve_left
            (fun h0 => heJ ((eq_zero_iff J _).mp h0))
        have hft : f t = 1 := by
          have hg0 : 1 - t ∈ TwoSidedIdeal.ker g := (TwoSidedIdeal.mem_ker g).mpr (by simp [hgt])
          have hf0 := (TwoSidedIdeal.mem_ker f).mp (hJle hg0)
          rw [map_sub, map_one, sub_eq_zero] at hf0
          exact hf0.symm
        let r := t * (a + z) + (1 - t) * b
        refine ⟨r, C.add_mem (C.mul_mem_left _ (C.add_mem ha hz)) (C.mul_mem_left _ hb),
          L.isUnit_of_stalk_units _ ?_, ?_⟩
        · intro K hK
          change IsUnit (L.stalk K r)
          have hKt : L.stalk K t = K.ringCon.mk' e := congrArg K.ringCon.mk' ht
          rcases L.eq_zero_or_one_of_coatom hK hei hec with h0 | h1
          · have hbb : IsUnit (L.stalk K b) := hbL.map K.ringCon.mk'
            simpa only [r, map_add, map_sub, map_mul, map_one, hKt, h0, zero_mul, sub_zero,
              one_mul, zero_add] using hbb
          · let : IsSimpleRing K.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient K hK
            have heK : e ∉ K := fun he' => one_ne_zero (h1.symm.trans ((eq_zero_iff K _).mpr he'))
            have hu' : IsUnit (L.stalk K (a + z)) := hcut K hK heK
            simpa only [r, map_add, map_sub, map_mul, map_one, hKt, h1, one_mul, sub_self, zero_mul,
              add_zero] using hu'
        · change IsUnit (f r)
          have hz0 := (TwoSidedIdeal.mem_ker _).mp hzK
          simpa only [r, map_add, map_sub, map_mul, map_one, hft, hz0, add_zero, one_mul,
            sub_self, zero_mul] using (show IsUnit (f a) from hau)
    · obtain ⟨z, hz, hzK, hzU⟩ := correct_at f hf C (hH I hI) KL h b
      exact ⟨b + z, C.add_mem hb hz, by simpa [map_add, (TwoSidedIdeal.mem_ker _).mp hzK] using hbL, hzU⟩
  let P (r : R) := r ∈ C ∧ ∀ I : TwoSidedIdeal L.B, IsCoatom I →
    KH ≤ TwoSidedIdeal.ker (L.stalk I) → IsUnit (L.stalk I r)
  have hs (t a b : R) (ht : IsIdempotentElem (H.hom t)) (htc : H.hom t ∈ Set.center H.B)
      (ha : P a) (hb : P b) : P (t * a + (1 - t) * b) := by
    refine ⟨C.add_mem (C.mul_mem_left _ ha.1) (C.mul_mem_left _ hb.1), ?_⟩
    intro I hI hker
    let : IsSimpleRing I.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient I hI
    rcases H.selector_of_ker_le (L.stalk I) (L.stalk_clears I) hker ht htc with h0 | h1
    · simpa only [map_add, map_mul, map_sub, map_one, h0, zero_mul, sub_zero, one_mul,
        zero_add] using hb.2 I hI hker
    · simpa only [map_add, map_mul, map_sub, map_one, h1, one_mul, sub_self, zero_mul,
        add_zero] using ha.2 I hI hker
  obtain ⟨c, hc, hcH⟩ := H.patch P ⟨b, hb, fun I _ _ => hbL.map I.ringCon.mk'⟩ hs
    (fun _ x => IsUnit x) (by
      intro I hI
      obtain ⟨a, ha, haL, haH⟩ := choose_at I hI
      obtain ⟨e, he, hec, heI, hcut⟩ := H.unit_cut hI haH
      exact ⟨e, a, he, hec, heI, ⟨ha, fun J _ _ => haL.map J.ringCon.mk'⟩, hcut⟩)
  let D := C ⊓ KH.asIdeal
  obtain ⟨z, hz, hzL⟩ := L.patch (fun z => z ∈ D) ⟨0, D.zero_mem⟩
    (fun t a b _ _ ha hb => D.add_mem (D.mul_mem_left _ ha) (D.mul_mem_left _ hb))
    (fun I x => IsUnit (L.stalk I c + x)) (by
      intro I hI
      let : IsSimpleRing I.ringCon.Quotient := FPFHullTrace.isSimpleRing_quotient I hI
      let : IsSemisimpleRing I.ringCon.Quotient := L.semisimple I hI
      have hloc : ∃ z ∈ D, IsUnit (L.stalk I (c + z)) := by
        by_cases h : KH ≤ TwoSidedIdeal.ker (L.stalk I)
        · exact ⟨0, D.zero_mem, by simpa using hc.2 I hI h⟩
        · obtain ⟨z, hz, hzK, hzu⟩ := correct_at (L.stalk I) (L.stalk_clears I) C (hL I hI) KH h c
          exact ⟨z, ⟨hz, hzK⟩, hzu⟩
      obtain ⟨z, hz, hzu⟩ := hloc
      obtain ⟨e, he, hec, heI, hcut⟩ := L.unit_cut hI hzu
      exact ⟨e, z, he, hec, heI, hz, fun J hJ heJ => by rw [← map_add]; exact hcut J hJ heJ⟩)
  refine ⟨c + z, C.add_mem hc.1 hz.1, ?_, L.isUnit_of_stalk_units _ ?_⟩
  · have hzH : H.hom z = 0 := (TwoSidedIdeal.mem_ker _).mp hz.2
    simpa [map_add, hzH] using H.isUnit_of_stalk_units _ hcH
  · intro I hI
    exact (map_add (L.stalk I) c z).symm ▸ hzL I hI

end OreHull

end DartLean.BilateralFPF
