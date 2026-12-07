module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Divisibility.LeftOrePrincipalRight
public import DartLean.Slop.Distributive.OreDomainDistributive

@[expose] public section

/-! # Principal right ideals in the rows of a left serial ring

The right Ikeda–Nakayama identity identifies the left annihilator of a pairwise intersection
with the larger of the two principal annihilators. A pure entry attaining that annihilator
gives a comparison of the two principal right ideals. -/

namespace DartLean.SerialIN

open MulOpposite NoethSerial

universe u

variable {R : Type u} [Ring R]

abbrev ann (a : R) : Ideal R := leftAnnihilator {a}

theorem mem_rightSpan {a x : R} : op x ∈ DartLean.LeftOrePRI.rs a ↔ ∃ r : R, x = a * r := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r.unop, (congrArg unop hr).symm⟩
  · rintro ⟨r, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨op r, rfl⟩

abbrev overlap (a b : R) : Ideal Rᵐᵒᵖ := DartLean.LeftOrePRI.rs a ⊓ DartLean.LeftOrePRI.rs b

abbrev overlapAnn (a b : R) : Ideal R :=
  leftAnnihilator (unop '' (overlap a b : Set Rᵐᵒᵖ))

abbrev Pure {ι : Type*} (e : ι → R) (a : R) : Prop := ∃ j, a * e j = a

theorem row_of_mem_rightSpan {e a x : R} (ha : e * a = a) (hx : op x ∈ DartLean.LeftOrePRI.rs a) :
    e * x = x := by
  obtain ⟨r, rfl⟩ := mem_rightSpan.mp hx
  rw [← mul_assoc, ha]

theorem ann_le_of_mem_rightSpan {a p : R} (hp : op p ∈ DartLean.LeftOrePRI.rs a) : ann a ≤ ann p := by
  obtain ⟨r, rfl⟩ := mem_rightSpan.mp hp
  intro x hx
  rw [mem_leftAnnihilator_singleton, ← mul_assoc, mem_leftAnnihilator_singleton.mp hx, zero_mul]

theorem overlapAnn_le {a b p : R} (hp : op p ∈ overlap a b) : overlapAnn a b ≤ ann p :=
  leftAnnihilator_antitone (Set.singleton_subset_iff.mpr ⟨op p, hp, rfl⟩)

theorem ann_cmp {e a b : R} (he : IsIdempotentElem e) (hcu : CU e)
    (ha : e * a = a) (hb : e * b = b) : ann a ≤ ann b ∨ ann b ≤ ann a := by
  have compare {y z : R} (hy : e * y = y) (hz : e * z = z)
      (h : ann y ⊓ Ideal.span {e} ≤ ann z ⊓ Ideal.span {e}) : ann y ≤ ann z := by
    intro x hx
    have hxe : x * e ∈ ann y ⊓ Ideal.span {e} :=
      ⟨mem_leftAnnihilator_singleton.mpr (by
          rw [mul_assoc, hy]
          exact mem_leftAnnihilator_singleton.mp hx),
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)⟩
    have hkill := mem_leftAnnihilator_singleton.mp (h hxe).1
    rw [mul_assoc, hz] at hkill
    exact mem_leftAnnihilator_singleton.mpr hkill
  exact (SerialHelpers.chain_of_cu he hcu (ann a ⊓ Ideal.span {e}) (ann b ⊓ Ideal.span {e})
    inf_le_right inf_le_right).imp (compare ha hb) (compare hb ha)

theorem overlapAnn_eq (hIN : P_106.right R) {a b : R} (h : ann a ≤ ann b) :
    overlapAnn a b = ann b := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : ∀ y ∈ overlap a b, y * op x = 0 := fun y hy =>
      unop_injective (hx y.unop ⟨y, hy, rfl⟩)
    obtain ⟨r, s, hr, hs, heq⟩ := (hIN (DartLean.LeftOrePRI.rs a) (DartLean.LeftOrePRI.rs b) (op x)).mp hx'
    have hra : r.unop ∈ ann a := mem_leftAnnihilator_singleton.mpr
      (congrArg unop (hr _ (Ideal.mem_span_singleton_self _)))
    have hsb : s.unop ∈ ann b := mem_leftAnnihilator_singleton.mpr
      (congrArg unop (hs _ (Ideal.mem_span_singleton_self _)))
    have hxs : x = r.unop + s.unop := congrArg unop heq
    rw [hxs]
    exact (ann b).add_mem (h hra) hsb
  · rintro x hx _ ⟨p, hp, rfl⟩
    exact mem_leftAnnihilator_singleton.mp
      (ann_le_of_mem_rightSpan (show op p.unop ∈ DartLean.LeftOrePRI.rs b from by simpa using hp.2) hx)

theorem overlapAnn_comm (a b : R) : overlapAnn a b = overlapAnn b a := by
  change leftAnnihilator (unop '' ((DartLean.LeftOrePRI.rs a ⊓ DartLean.LeftOrePRI.rs b : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ)) = _
  rw [inf_comm]

/-- A compressed multiplier fixing a nonzero pure product has a left inverse in its corner.
This follows by comparing it with its complement inside the uniserial column. -/
private theorem corner_left_inverse {e t p : R} (he : IsIdempotentElem e) (hcu : CU e)
    (hte : t * e = t) (hep : e * p = p) (htp : t * p = p) (hp : p ≠ 0) :
    ∃ u : R, u * t = e := by
  have hce : (e - t) * e = e - t := by rw [sub_mul, he.eq, hte]
  have hcp : (e - t) * p = 0 := by rw [sub_mul, hep, htp, sub_self]
  rcases hcu t (e - t) hte hce with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact (hp (by rw [← htp, hu, mul_assoc, hcp, mul_zero])).elim
  · exact ⟨1 + u, by rw [add_mul, one_mul, ← hu, add_sub_cancel]⟩

private theorem compare_ordered {e f : R} (he : IsIdempotentElem e)
    (hrow : CU e) (hcol : CU f) {a b p r s h : R}
    (ha : e * a = a) (hb : e * b = b) (haf : a * f = a) (hrf : h * f = h)
    (hp : p ≠ 0) (har : a * r = p) (hbs : b * s = p) (hhr : s = h * r)
    (hann : ann p = ann a ∨ ann p = ann b) : ∃ u, a = b * u := by
  have hbhf : b * h * f = b * h := by rw [mul_assoc, hrf]
  have hebh : e * (b * h) = b * h := by rw [← mul_assoc, hb]
  have hep : e * p = p := by rw [← har, ← mul_assoc, ha]
  have hbhr : (b * h) * r = p := by rw [mul_assoc, ← hhr, hbs]
  have fix (t : R) (htp : t * p = p) : t * a = a ∨ t * (b * h) = b * h := by
    have h : e - t ∈ ann p := mem_leftAnnihilator_singleton.mpr (by rw [sub_mul, hep, htp, sub_self])
    rcases hann with hpa | hpb
    · left
      rw [hpa, mem_leftAnnihilator_singleton, sub_mul, ha, sub_eq_zero] at h
      exact h.symm
    · right
      rw [hpb, mem_leftAnnihilator_singleton, sub_mul, hb, sub_eq_zero] at h
      rw [← mul_assoc, ← h]
  rcases hcol (b * h) a hbhf haf with ⟨t, ht⟩ | ⟨t, ht⟩
  · let c := t * e
    have hce : c * e = c := by simp only [c, mul_assoc, he.eq]
    have hca : b * h = c * a := by simpa only [c, mul_assoc, ha] using ht
    have hcp : c * p = p := by
      calc c * p = (c * a) * r := (congrArg (c * ·) har.symm).trans (mul_assoc _ _ _).symm
           _ = p := by rw [← hca, hbhr]
    obtain ⟨u, hu⟩ := corner_left_inverse he hrow hce hep hcp hp
    refine ⟨h, ?_⟩
    rcases fix c hcp with hfix | hfix
    · exact hfix.symm.trans hca.symm
    · have hc : c * a = c * (b * h) := hca.symm.trans hfix.symm
      simpa only [← mul_assoc, hu, ha, hb] using congrArg (u * ·) hc
  · let c := t * e
    have hce : c * e = c := by simp only [c, mul_assoc, he.eq]
    have hca : a = c * (b * h) := by simpa only [c, mul_assoc, hebh] using ht
    have hcp : c * p = p := by
      calc c * p = (c * (b * h)) * r := (congrArg (c * ·) hbhr.symm).trans (mul_assoc _ _ _).symm
           _ = p := by rw [← hca, har]
    obtain ⟨u, hu⟩ := corner_left_inverse he hrow hce hep hcp hp
    refine ⟨h, ?_⟩
    rcases fix c hcp with hfix | hfix
    · have hc : c * a = c * (b * h) := hfix.trans hca
      simpa only [← mul_assoc, hu, ha, hb] using congrArg (u * ·) hc
    · exact hca.trans hfix

/-- Attaining the intersection annihilator on one pure entry forces comparison. -/
theorem pure_compare {ι : Type*} {e : ι → R} (he : ∀ i, IsIdempotentElem (e i))
    (hcu : ∀ i, CU (e i)) (hIN : P_106.right R)
    {i : ι} {a b p : R} (ha : e i * a = a) (hb : e i * b = b)
    (hap : Pure e a) (hbp : Pure e b) (hpp : Pure e p) (hp : op p ∈ overlap a b)
    (hann : ann p = overlapAnn a b) : (∃ r, a = b * r) ∨ (∃ r, b = a * r) := by
  by_cases ha0 : a = 0
  · exact Or.inl ⟨0, by simp [ha0]⟩
  by_cases hb0 : b = 0
  · exact Or.inr ⟨0, by simp [hb0]⟩
  have hor : ann p = ann a ∨ ann p = ann b := by
    rcases ann_cmp (he i) (hcu i) ha hb with h | h
    · exact Or.inr (hann.trans (overlapAnn_eq hIN h))
    · exact Or.inl (hann.trans ((overlapAnn_comm a b).trans (overlapAnn_eq hIN h)))
  have hp0 : p ≠ 0 := by
    intro h
    rcases hor with hor | hor
    · apply ha0
      have hm : (1 : R) ∈ ann a := hor ▸ (by simp [h])
      simpa only [one_mul] using mem_leftAnnihilator_singleton.mp hm
    · apply hb0
      have hm : (1 : R) ∈ ann b := hor ▸ (by simp [h])
      simpa only [one_mul] using mem_leftAnnihilator_singleton.mp hm
  obtain ⟨j, hj⟩ := hap
  obtain ⟨k, hk⟩ := hbp
  obtain ⟨l, hl⟩ := hpp
  obtain ⟨r, hr⟩ := mem_rightSpan.mp hp.1
  obtain ⟨s, hs⟩ := mem_rightSpan.mp hp.2
  let r' := e j * r * e l
  let s' := e k * s * e l
  have har : a * r' = p := by
    change a * (e j * r * e l) = p
    rw [← mul_assoc, ← mul_assoc, hj, ← hr, hl]
  have hbs : b * s' = p := by
    change b * (e k * s * e l) = p
    rw [← mul_assoc, ← mul_assoc, hk, ← hs, hl]
  have hrl : r' * e l = r' := by simp only [r', mul_assoc, (he l).eq]
  have hsl : s' * e l = s' := by simp only [s', mul_assoc, (he l).eq]
  rcases hcu l s' r' hsl hrl with ⟨c, hc⟩ | ⟨c, hc⟩
  · let h := c * e j
    have hjr : e j * r' = r' := by
      change e j * (e j * r * e l) = _
      rw [← mul_assoc, ← mul_assoc, (he j).eq]
    have hhr : s' = h * r' := by
      change s' = (c * e j) * r'
      rwa [mul_assoc, hjr]
    exact Or.inl (compare_ordered (he i) (hcu i) (hcu j) ha hb hj
      (by simp only [h, mul_assoc, (he j).eq]) hp0 har hbs hhr hor)
  · let h := c * e k
    have hks : e k * s' = s' := by
      change e k * (e k * s * e l) = _
      rw [← mul_assoc, ← mul_assoc, (he k).eq]
    have hhs : r' = h * s' := by
      change r' = (c * e k) * s'
      rwa [mul_assoc, hks]
    exact Or.inr (compare_ordered (he i) (hcu i) (hcu k) hb ha hk
      (by simp only [h, mul_assoc, (he k).eq]) hp0 hbs har hhs hor.symm)

theorem annihilates_of_components {ι : Type*} [Fintype ι] {e : ι → R}
    (he : ∑ j, e j = 1) {x y : R} (h : ∀ j, x * (y * e j) = 0) : x * y = 0 := by
  calc
    x * y = x * (y * ∑ j, e j) := by rw [he, mul_one]
    _ = 0 := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => h i

/-- A finite sum of elements of a row generates the largest of their cyclic right ideals. -/
private theorem principal_row_of_pure_compare {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (i : ι)
    (hcmp : ∀ a b, e i * a = a → e i * b = b → Pure e a → Pure e b →
      (∃ r, a = b * r) ∨ (∃ r, b = a * r)) : RU (e i) := by
  classical
  have hz : Pure e 0 := ⟨i, zero_mul _⟩
  have hgen (x : R) (hx : e i * x = x) :
      ∃ a, e i * a = a ∧ Pure e a ∧ op a ∈ DartLean.LeftOrePRI.rs x ∧ op x ∈ DartLean.LeftOrePRI.rs a := by
    suffices hs : ∀ s : Finset ι, ∃ a, e i * a = a ∧ Pure e a ∧
        op a ∈ DartLean.LeftOrePRI.rs x ∧ ∀ j ∈ s, op (x * e j) ∈ DartLean.LeftOrePRI.rs a by
      obtain ⟨a, ha, hap, hax, hcomp⟩ := hs Finset.univ
      refine ⟨a, ha, hap, hax, ?_⟩
      have heq : x = ∑ j, x * e j := by rw [← Finset.mul_sum, he.complete, mul_one]
      have hm := (DartLean.LeftOrePRI.rs a).sum_mem (t := Finset.univ)
        (fun j hj => hcomp j hj)
      exact heq ▸ (by simpa only [← MulOpposite.opAddEquiv_apply, ← map_sum] using hm)
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, mul_zero _, hz, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨a, ha, hap, hax, hs⟩ := ih
      let b := x * e j
      have hb : e i * b = b := by change _ = x * e j; rw [← mul_assoc, hx]
      have hbp : Pure e b := ⟨j, by change (x * e j) * e j = _; rw [mul_assoc, (he.idem j).eq]⟩
      have hbx : op b ∈ DartLean.LeftOrePRI.rs x := mem_rightSpan.mpr ⟨e j, rfl⟩
      rcases hcmp a b ha hb hap hbp with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hab : DartLean.LeftOrePRI.rs a ≤ DartLean.LeftOrePRI.rs b :=
          (Ideal.span_singleton_le_iff_mem _).mpr (mem_rightSpan.mpr ⟨r, hr⟩)
        refine ⟨b, hb, hbp, hbx, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact Ideal.mem_span_singleton_self _
        · exact hab (hs k hk)
      · refine ⟨a, ha, hap, hax, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_rightSpan.mpr ⟨r, hr⟩
        · exact hs k hk
  intro x y hx hy
  obtain ⟨a, ha, hap, hax, hxa⟩ := hgen x hx
  obtain ⟨b, hb, hbp, hby, hyb⟩ := hgen y hy
  rcases hcmp a b ha hb hap hbp with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨s, hs⟩ := mem_rightSpan.mp hxa
    obtain ⟨t, ht⟩ := mem_rightSpan.mp hby
    exact Or.inl ⟨t * (r * s), by rw [hs, hr, ht, mul_assoc, mul_assoc]⟩
  · obtain ⟨s, hs⟩ := mem_rightSpan.mp hyb
    obtain ⟨t, ht⟩ := mem_rightSpan.mp hax
    exact Or.inr ⟨t * (r * s), by rw [hs, hr, ht, mul_assoc, mul_assoc]⟩

/-- An attainment criterion for right seriality of a left serial, right IN ring. -/
theorem serial_right_of_attainment (hS : P_77.left R) (hIN : P_106.right R)
    (attain : ∀ {ι : Type} [Fintype ι] {e : ι → R}, CompleteOrthogonalIdempotents e →
      (∀ j, CU (e j)) → ∀ (i : ι) (a b : R), e i * a = a → e i * b = b →
      Pure e a → Pure e b → a ≠ 0 → b ≠ 0 →
      ∃ p, Pure e p ∧ op p ∈ overlap a b ∧ ann p = overlapAnn a b) :
    P_77.right R := by
  classical
  obtain ⟨ι, hι, e, he, hcu⟩ := NoethSerial.exists_family_left hS
  let g (j : Fin (Fintype.card ι)) := e ((Fintype.equivFin ι).symm j)
  have hg : CompleteOrthogonalIdempotents g :=
    ⟨⟨fun j => he.idem _, fun j k hjk => he.ortho
        (fun h => hjk ((Fintype.equivFin ι).symm.injective h))⟩,
      (Fintype.sum_equiv (Fintype.equivFin ι).symm _ e (fun _ => rfl)).trans he.complete⟩
  have hgo : CompleteOrthogonalIdempotents (fun j => op (g j)) := {
    idem j := congrArg op (hg.idem j).eq
    ortho j k h := congrArg op (hg.ortho (Ne.symm h))
    complete := by simpa using congrArg (opAddEquiv : R ≃+ Rᵐᵒᵖ) hg.complete }
  apply PIRSerial.P_77_left_of_completeOrthogonalIdempotents hgo
  intro j
  apply SerialHelpers.chain_of_cu (hgo.idem j)
  apply cu_op
  apply principal_row_of_pure_compare hg j
  intro a b ha hb hap hbp
  by_cases ha0 : a = 0
  · exact Or.inl ⟨0, by simp [ha0]⟩
  by_cases hb0 : b = 0
  · exact Or.inr ⟨0, by simp [hb0]⟩
  obtain ⟨p, hp, hpI, hpan⟩ := attain hg (fun _ => hcu _) j a b ha hb hap hbp ha0 hb0
  exact pure_compare hg.idem (fun _ => hcu _) hIN ha hb hap hbp hp hpI hpan

end DartLean.SerialIN
