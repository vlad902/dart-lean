module

public import DartLean.Slop.RingTheorems.T_101447.Layers
public import DartLean.Slop.RingTheorems.T_101447.Pierce
public import DartLean.Slop.RingTheorems.T_101191
public import DartLean.Slop.RingTheorems.T_602
public import DartLean.Slop.RingTheorems.T_616
public import DartLean.Slop.RingTheorems.T_74
public import DartLean.Slop.RingTheorems.T_101445
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.PI.PIRegularSelfInjective

@[expose] public section

universe u

/-! # Opposite distributivity for left self-injective right distributive PI rings

A central corner witnessing failure of left comparison would admit a
full-support obstruction to right duo. Its quotient by the centrally
locally nilpotent ideal has domain Pierce stalks. Formanek's central
coordinates give a uniform cutoff in each such domain and rule out nonzero
nilpotent endomorphisms of its faithful uniserial annihilator layer.
The opposite comparison then follows in each stalk using only
two-generator extension and divisibility of the annihilator layer.

The literature supplies the central coordinates and related
valuation-ring results. No published source for the exact implication is known.
-/

namespace DartLean.PIDistribSI

/-! ## The Pierce assembly for opposite comparability

Use the quotient by the *centrally locally nilpotent* elements. Its image in a
stalk need not itself be nil, so nilpotent action is tested on smaller corners
before being patched. The stalk extension required for the comparison uses
only two generators.
-/

section PierceAssembly

open FibredChain DistribSI DistribSITwoPrimal AbelianSAMax DistribPiReg MulOpposite

variable {R : Type*} [Ring R]

private theorem eq_zero_of_pierceMk (x : R) (hx : ∀ M : Ideal (Subring.center R),
    M.IsMaximal → pierceMk M x = 0) : x = 0 := by
  let Q (d : Subring.center R) := IsIdempotentElem d ∧ x * (d : R) = 0
  have H := patch Q (fun _ h => h.1) ⟨IsIdempotentElem.zero, mul_zero _⟩
    (fun d e hd he => by
      refine ⟨hd.1.add_sub_mul he.1, ?_⟩
      change x * ((d : R) + e - (d : R) * e) = 0
      rw [mul_sub, mul_add, ← mul_assoc, hd.2, he.2, zero_mul, zero_add, sub_self])
    (fun M hM => by
      obtain ⟨e, he, hem, heq⟩ := exists_of_mk_eq_zero hM (hx M hM)
      exact ⟨e, ⟨he, heq⟩, hem⟩)
  simpa only [Q, OneMemClass.coe_one, mul_one] using H.2

private theorem eq_zero_of_centralNil_action (h : Hyp0 R) {n : R} (hn : n ∈ centralNil h)
    (F : R → R) (hF : ∀ e, IsCI e → F (n * e) = F n * e)
    (hkill : ∀ e, IsCI e → IsNilpotent (n * e) → F (n * e) = 0) :
    F n = 0 := by
  by_contra H
  obtain ⟨f, hf, hf0, _, hfull⟩ := exists_fullOn h isCI_one (show F n * 1 ≠ 0 by rwa [mul_one])
  obtain ⟨e, he, he0, hef, hne⟩ := (mem_centralNil.mp hn) f hf hf0
  exact he0 (hfull e he hef ((hF e he).symm.trans (hkill e he hne)))

private theorem isPrime_of_isDomain_quotient {S : Type*} [Ring S] (N : TwoSidedIdeal S)
    [IsDomain (AnnQuotient N)] : N.asIdeal.IsPrime := by
  apply Ideal.isPrime_iff.mpr
  refine ⟨fun h => one_ne_zero ((annMk_eq_zero N).mpr
    (TwoSidedIdeal.mem_asIdeal.mp (h.symm ▸ Submodule.mem_top))), fun {a b} hab => ?_⟩
  have hz : annMk N a * annMk N b = 0 := by
    rw [← map_mul, annMk_eq_zero]
    exact TwoSidedIdeal.mem_asIdeal.mp hab
  exact (mul_eq_zero.mp hz).imp
    (fun h => TwoSidedIdeal.mem_asIdeal.mpr ((annMk_eq_zero N).mp h))
    (fun h => TwoSidedIdeal.mem_asIdeal.mpr ((annMk_eq_zero N).mp h))

private theorem jacobson_map_of_surj {S : Type*} [Ring S] (q : R →+* S)
    (hs : Function.Surjective q) {j : R} (hj : j ∈ Ring.jacobson R) :
    q j ∈ Ring.jacobson S := by
  rw [mem_jacobson_iff_isUnit] at hj ⊢
  intro a b
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  simpa only [map_add, map_one, map_mul] using (hj a b).map q

private theorem pierceNil_full_ne_zero (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    {j : R} (hj : FullModNil h j) : pierceNilMk h M j ≠ 0 := by
  have : Nontrivial (Pierce M) := McCoyPierce.nontrivial_stalk hM
  intro H
  obtain ⟨e, he, he1, heN⟩ := (pierceNilMk_eq_zero h hM).mp H
  rw [hj e he heN, map_zero] at he1
  exact zero_ne_one he1

private theorem pierceQuotient_right_compare (h : Hyp0 R) {M : Ideal (Subring.center R)}
    (hM : M.IsMaximal) (a b : PierceNilQuotient h M) :
    (∃ c, a = b * c) ∨ ∃ c, b = a * c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  let q := Ideal.Quotient.mk (pierceNil h M).asIdeal
  exact (pierce_compare_right h hM a b).imp
    (fun ⟨c, hc⟩ => ⟨q c, by rw [← map_mul q, ← hc]⟩)
    (fun ⟨c, hc⟩ => ⟨q c, by rw [← map_mul q, ← hc]⟩)

private theorem pierceQuotient_chain_left (h : Hyp0 R) (hpi : P_51 R)
    {M : Ideal (Subring.center R)} (hM : M.IsMaximal) : P_76.left (PierceNilQuotient h M) := by
  have : IsDomain (PierceNilQuotient h M) := pierceNilQuotient_isDomain h hM
  have hr := chain_right_of_compare_right (pierceQuotient_right_compare h hM)
  have hsp : P_11 (PierceNilQuotient h M) := fun x hx => mul_self_eq_zero.mp (by simpa using hx 1)
  exact P_76_left_of_P_23_of_P_104_left (T_602 hr)
    (T_101191 ⟨hsp, P51.P_51_of_surjective (pierceNilMk h M) (pierceNilMk_surj h M) hpi,
      T_74 (R := (PierceNilQuotient h M)ᵐᵒᵖ) hr⟩)

private theorem leftAnn_centralNil_le_rightAnn (h : Hyp0 R) (hpi : P_51 R)
    {j : R} (hjJ : j ∈ Ring.jacobson R) (hjN : FullModNil h j) :
    annL (centralNil h) ≤ annR (centralNil h) := by
  intro k hk
  apply mem_annR.mpr
  intro n hn
  apply eq_zero_of_centralNil_action h hn (· * k) (fun d hd => hd.mid n k)
  intro e _ he
  apply eq_zero_of_pierceMk
  intro M hM
  have : IsDomain (AnnQuotient (pierceNil h M)) := pierceNilQuotient_isDomain h hM
  let k' : leftAnnIdeal (pierceNil h M) := ⟨op (pierceMk M k), by
    have H := (mem_pierceImage M (annL (centralNil h))).mpr ⟨k, hk, rfl⟩
    rw [pierceImage_annL h hM _ (centralNil_isCentralClosed h)] at H
    exact mem_annL.mp H⟩
  have hfaith (a : Pierce M) (ha : ∀ x : leftAnnIdeal (pierceNil h M), x.val.unop * a = 0) :
      a ∈ pierceNil h M := by
    have H : a ∈ annR (annL (pierceNil h M)) := mem_annR.mpr fun x hx =>
      ha ⟨op x, mem_annL.mp hx⟩
    rwa [← pierceImage_annL h hM _ (centralNil_isCentralClosed h),
      ← pierceImage_annR h hM _ (annL_isCentralClosed _), annR_annL_eq_centralNil h hjJ hjN] at H
  have hJ' := jacobson_map_of_surj (pierceMk M) Ideal.Quotient.mk_surjective hjJ
  have hjN' : pierceMk M j ∉ pierceNil h M := fun H => pierceNil_full_ne_zero h hM hjN
    ((annMk_eq_zero (pierceNil h M)).mpr H)
  rw [map_mul]
  exact nilpotent_mul_leftAnnIdeal (pierceNil h M)
    (chain_right_of_compare_right (pierce_compare_right h hM))
    (P51.P_51_of_surjective (pierceMk M) Ideal.Quotient.mk_surjective hpi)
    (isPrime_of_isDomain_quotient (pierceNil h M)) hfaith hJ' hjN' (he.map (pierceMk M)) k'

/-- On a ring with a full obstruction to right duo, the PI argument gives
left comparison in each Pierce stalk. -/
theorem pierce_compare_left_of_nonDuoOn (h : Hyp0 R) (hpi : P_51 R) {a x : R}
    (hax : NonDuoOn a x 1) {M : Ideal (Subring.center R)} (hM : M.IsMaximal) (u v : Pierce M) :
    (∃ t, u = t * v) ∨ ∃ t, v = t * u := by
  obtain ⟨j, hjJ, hjN, w, hwK, hw⟩ := exists_full_radical_and_annL h hax
  have : Nontrivial (Pierce M) := McCoyPierce.nontrivial_stalk hM
  have hc := chain_right_of_compare_right (pierce_compare_right h hM)
  have : IsLocalRing (Pierce M) := T_602 hc
  have : IsDomain (AnnQuotient (pierceNil h M)) := pierceNilQuotient_isDomain h hM
  let N := pierceNil h M
  have hext : ExtendsPair (Pierce M) := fun _ _ _ _ rel =>
    pierce_exists_mul_of_two_relations h hM rel
  have hdiv (a : Pierce M) (ha : a ∉ N) (w : rightAnnIdeal N) :
      ∃ z : rightAnnIdeal N, a * z.val = w.val := by
    obtain ⟨z, hz, he⟩ := pierceNil_annR_divisible h hM ha (mem_annR.mpr w.property)
    exact ⟨⟨z, mem_annR.mp hz⟩, he⟩
  have hcmp := compare_rightAnnIdeal_of_divisible N (pierceQuotient_chain_left h hpi hM) hc hext hdiv
  have hwH : pierceMk M w ∈ annR N := by
    rw [← pierceImage_annR h hM _ (centralNil_isCentralClosed h)]
    exact (mem_pierceImage M _).mpr ⟨w, leftAnn_centralNil_le_rightAnn h hpi hjJ hjN hwK, rfl⟩
  let w' : rightAnnIdeal N := ⟨pierceMk M w, mem_annR.mp hwH⟩
  have hw' : w'.val ≠ 0 := pierceMk_ne_zero_of_fullOn hM isCI_one hw (map_one _)
  have hND (b : Pierce M) (hb : b ∉ N) (n : Pierce M) (hn : n ∈ N) :
      ∃ z ∈ N, n = b * z := by
    rcases pierce_compare_right h hM n b with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨z, ?_, hz⟩
      have hh := (isPrime_of_isDomain_quotient N).mem_or_mem
        (show b * z ∈ N.asIdeal from hz ▸ hn)
      exact (hh.resolve_left hb)
    · exact (hb (hz ▸ N.mul_mem_right n z hn)).elim
  exact compare_left_of_annihilator_layer N
    (P51.P_51_of_surjective (pierceNilMk h M) (pierceNilMk_surj h M) hpi)
    (pierceQuotient_right_compare h hM) (pierceNil_full_ne_zero h hM hjN)
    (jacobson_map_of_surj (pierceNilMk h M) (pierceNilMk_surj h M) hjJ)
    hc hext hND hdiv hcmp w' hw' u v

end PierceAssembly

/-! ## Opposite distributivity in the PI case

A corner failing left comparability has a full obstruction to right duo.
The Pierce argument rules out this obstruction on such a corner.
-/

section Global

open FibredChain DistribSI DistribSITwoPrimal PIRegularSI AbelianSAMax DistribPiReg MulOpposite

variable {R : Type*} [Ring R]

private theorem leftDistributive_of_surjective {S : Type*} [Ring S] (q : R →+* S)
    (hq : Function.Surjective q) (hd : P_104.left R) : P_104.left S := by
  apply T_227.distributive_of_criterion
  rintro a b
  obtain ⟨a, rfl⟩ := hq a
  obtain ⟨b, rfl⟩ := hq b
  obtain ⟨s, c, d, hsc, hsd⟩ := DistributiveHelpers.exists_stephenson hd a b
  refine ⟨q s, Ideal.mem_span_singleton'.mpr ⟨q d, ?_⟩,
    Ideal.mem_span_singleton'.mpr ⟨q c, ?_⟩⟩
  · rw [← map_one q, ← map_sub q, ← map_mul q, ← map_mul q, hsd]
  · rw [← map_mul q, ← map_mul q, hsc]

private theorem left_selector_of_distributive (hd : P_104.left R) (hex : P_47 R) (u v : R) :
    ∃ e, IsCI e ∧ (∃ t, (t * u - v) * e = 0) ∧ (∃ t, (t * v - u) * (1 - e) = 0) := by
  obtain ⟨s, c, d, hsc, hsd⟩ := DistributiveHelpers.exists_stephenson hd u v
  obtain ⟨r, t, _, ht, hrt⟩ := (P_47.symmetric hex) (op s) (op (1 - s))
    (by rw [← op_add, add_sub_cancel, op_one])
  have ht' : IsIdempotentElem (t.unop * (1 - s)) := by
    exact (by have H := congrArg unop ht.eq; exact H)
  have hrt' : r.unop * s + t.unop * (1 - s) = 1 := congrArg unop hrt
  let e := t.unop * (1 - s)
  have he : IsCI e := ⟨ht', DistributiveHelpers.idem_comm hd ht'⟩
  have he' : r.unop * s = 1 - e := eq_sub_of_add_eq hrt'
  have hu : e * v = (t.unop * d) * u := by dsimp [e]; rw [mul_assoc, hsd, ← mul_assoc]
  have hv : (1 - e) * u = (r.unop * c) * v := by rw [← he', mul_assoc, hsc, ← mul_assoc]
  refine ⟨e, he, ⟨t.unop * d, ?_⟩, ⟨r.unop * c, ?_⟩⟩
  · rw [sub_mul, ← hu, he.comm v, mul_assoc, he.mul_self, sub_self]
  · rw [sub_mul, ← hv, he.one_sub.comm u, mul_assoc, he.one_sub.mul_self, sub_self]

private theorem exists_largest_rightDiv (h : Hyp0 R) (a x : R) :
    ∃ e, IsCI e ∧ (∃ t, (a * x - x * t) * e = 0) ∧
      ∀ f, IsCI f → (∃ t, (a * x - x * t) * f = 0) → f * e = f := by
  apply exists_largest h
  · rintro e f - ⟨t, ht⟩ -
    exact ⟨t, by rw [← mul_assoc, ht, zero_mul]⟩
  · intro S e hS hpair _ _ hz
    classical
    let T (g : R) := if hg : g ∈ S then (hS g hg).2.choose else 0
    obtain ⟨t, ht⟩ := glue h S (fun g hg => (hS g hg).1) hpair T
    refine ⟨t, hz _ fun g hg => ?_⟩
    have H : (a * x - x * T g) * g = 0 := by
      simpa only [T, hg, ↓reduceDIte] using (hS g hg).2.choose_spec
    rw [sub_mul, mul_assoc x, ht g hg, ← mul_assoc, ← sub_mul]
    exact H

private theorem corner_val_isCI {e : R} (he : IsCI e) {d : he.1.Corner} (hd : IsCI d) :
    IsCI d.val := by
  let hce : e ∈ Set.center R := Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)
  refine ⟨congrArg Subtype.val hd.mul_self, fun r => ?_⟩
  have h := congrArg Subtype.val (hd.comm (cproj he.1 hce r))
  change d.val * (e * r) = (e * r) * d.val at h
  have hfixR : d.val * e = d.val := Corner.val_mul he.1 d
  have hfixL : e * d.val = d.val := Corner.mul_val he.1 d
  calc d.val * r = d.val * (e * r) := by rw [← mul_assoc, hfixR]
    _ = e * r * d.val := h
    _ = r * d.val := by rw [he.comm r, mul_assoc, hfixL]

private theorem corner_transport (e : R) (he : IsCI e) (u v : R)
    {d t : he.1.Corner} (hd : IsCI d)
    (h : (t * cproj he.1 (Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)) u -
      cproj he.1 (Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)) v) * d = 0) :
    IsCI d.val ∧ d.val * e = d.val ∧ (t.val * u - v) * d.val = 0 := by
  refine ⟨corner_val_isCI he hd, Corner.val_mul he.1 d, ?_⟩
  have h' := congrArg Subtype.val h
  change (t.val * (e * u) - e * v) * d.val = 0 at h'
  have hfixR : t.val * e = t.val := Corner.val_mul he.1 t
  have hfixL : e * d.val = d.val := Corner.mul_val he.1 d
  rw [sub_mul, ← mul_assoc t.val, hfixR, he.comm v, mul_assoc v, hfixL, ← sub_mul] at h'
  exact h'

private theorem corner_rightDistributive {e : R} (he : IsCI e) (hd : P_104.right R) :
    P_104.right he.1.Corner := by
  let hce : e ∈ Set.center R := Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)
  let q := cproj he.1 hce
  have surj : Function.Surjective q := fun x => ⟨x.val, cproj_corner he.1 hce x⟩
  exact leftDistributive_of_surjective (RingHom.op q)
    (fun x => ⟨op (surj x.unop).choose, unop_injective (surj x.unop).choose_spec⟩) hd

private theorem nonDuo_of_bad_corner (hd : P_104.right R) (hi : P_80.left R) (u v : R)
    (hbad : ∀ f, IsCI f → ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) → f = 0)
    {e : R} (he : IsCI e) (he0 : e ≠ 0) : ¬ P_84.right he.1.Corner := by
  intro hduo
  let hce : e ∈ Set.center R := Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)
  let q := cproj he.1 hce
  have hi' : P_80.left he.1.Corner := injective_corner he.1 hce hi
  have hd' := (T_101445 ⟨corner_rightDistributive he hd, hi', T_112 (Or.inr hduo)⟩).1
  obtain ⟨d, hd, ⟨r, hr⟩, ⟨s, hs⟩⟩ := left_selector_of_distributive hd'
    (T_131 (p50_of_isSemiregularRing (isSemiregularRing_of_injective hi'))) (q u) (q v)
  have ⟨hdc, _, hrd⟩ := corner_transport e he u v hd hr
  have ⟨hfc, _, hsf⟩ := corner_transport e he v u hd.one_sub hs
  have hdz := hbad _ hdc (Or.inl ⟨r.val, hrd⟩)
  have hfz := hbad _ hfc (Or.inr ⟨s.val, hsf⟩)
  change e - d.val = 0 at hfz
  exact he0 (by rwa [hdz, sub_zero] at hfz)

private theorem exists_full_nonDuo_of_bad (hd : P_104.right R) (hi : P_80.left R)
    (u v : R)
    (hbad : ∀ f, IsCI f → ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) → f = 0) :
    ∃ a x : R, NonDuoOn a x 1 := by
  classical
  let h := hyp0_of hd hi
  apply exists_nonDuoOn_full h
  intro e he he0
  let hce : e ∈ Set.center R := Semigroup.mem_center_iff.mpr (fun x => (he.comm x).symm)
  let q := cproj he.1 hce
  have hn := nonDuo_of_bad_corner hd hi u v hbad he he0
  have hn' : ¬ ∀ a x : he.1.Corner, ∃ t, a * x = x * t := by
    intro H
    apply hn
    intro I
    refine ⟨fun {x} r hx => ?_⟩
    obtain ⟨t, ht⟩ := H r.unop x.unop
    have h' : x * r = op t * x := unop_injective ht
    rw [h']
    exact I.mul_mem_left _ hx
  push Not at hn'
  obtain ⟨a, x, hax⟩ := hn'
  obtain ⟨p, hp, hpDiv, hmax⟩ := exists_largest_rightDiv h a.val x.val
  let f := e * (1 - p)
  have hf := he.mul hp.one_sub
  have hfe : f * e = f := by simp only [f, he.comm (1 - p), mul_assoc, he.mul_self]
  have hfp : f * p = 0 := by
    rw [show f = e * (1 - p) from rfl, mul_assoc, hp.one_sub.comm p, hp.mul_one_sub, mul_zero]
  have hf0 : f ≠ 0 := by
    intro H
    have hep : e * p = e := by
      change e * (1 - p) = 0 at H
      rw [mul_sub, mul_one, sub_eq_zero] at H
      exact H.symm
    obtain ⟨t, ht⟩ := hpDiv
    have hpe : p * e = e := (he.comm p).symm.trans hep
    have heq : (a.val * x.val - x.val * t) * e = 0 := by
      calc
        (a.val * x.val - x.val * t) * e = (a.val * x.val - x.val * t) * (p * e) :=
          congrArg ((a.val * x.val - x.val * t) * ·) hpe.symm
        _ = 0 := by rw [← mul_assoc, ht, zero_mul]
    have hq := congrArg q heq
    have hqe : q e = 1 := Subtype.ext he.mul_self
    rw [map_mul, hqe, mul_one, map_zero, map_sub, map_mul, map_mul,
      cproj_corner he.1 hce a, cproj_corner he.1 hce x, sub_eq_zero] at hq
    exact hax _ hq
  refine ⟨f, a.val, x.val, hf, hf0, hfe, fun g hg hgf hsol => ?_⟩
  have hgp := hmax g hg hsol
  calc g = g * f * p := by rw [hgf, hgp]
    _ = 0 := by rw [mul_assoc, hfp, mul_zero]

private theorem not_bad_of_pi [Nontrivial R] (hd : P_104.right R) (hi : P_80.left R)
    (hpi : P_51 R) (u v : R)
    (hbad : ∀ f, IsCI f → ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) → f = 0) :
    False := by
  obtain ⟨a, x, hax⟩ := exists_full_nonDuo_of_bad hd hi u v hbad
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (Subring.center R)) bot_ne_top
  let q := pierceMk M
  have hex (t w z : R) (ht : q t * q w - q z = 0) (hdir : ∀ f, IsCI f →
      (∃ t, (t * w - z) * f = 0) → f = 0) : False := by
    have hq : q (t * w - z) = 0 := by rw [map_sub, map_mul, ht]
    obtain ⟨e, he, hem, heq⟩ := exists_of_mk_eq_zero hM hq
    have hec : IsCI (e : R) := ⟨he.map (Subring.center R).subtype,
      fun r => (Subring.mem_center_iff.mp e.property r).symm⟩
    have he0 := hdir e.val hec ⟨t, heq⟩
    exact hem (by rw [show e = 0 from Subtype.ext he0]; exact M.zero_mem)
  rcases pierce_compare_left_of_nonDuoOn (hyp0_of hd hi) hpi hax hM (q u) (q v) with
    ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact hex r v u (by rw [← ht, sub_self]) (fun f hf hs => hbad f hf (Or.inr hs))
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact hex r u v (by rw [← ht, sub_self]) (fun f hf hs => hbad f hf (Or.inl hs))

/-- The global PI case follows by ruling out a nonzero central gap in the
two opposite divisibility equations. -/
theorem pi_leftDistributive_leftBezout (hd : P_104.right R) (hi : P_80.left R) (hpi : P_51 R) :
    P_104.left R ∧ P_67.left R := by
  let h := hyp0_of hd hi
  apply SemicommDistribSI.distributive_bezout_of_selector
  intro u v
  obtain ⟨e, he, ⟨r, hr⟩, hmax⟩ := SemicommDistribSI.exists_largest_eq h 1 u v
  obtain ⟨f, hf, ⟨s, hs⟩, hfmax⟩ := SemicommDistribSI.exists_largest_eq h 1 v u
  rw [one_mul] at hr hs
  let g := (1 - e) * (1 - f)
  have hg : IsCI g := he.one_sub.mul hf.one_sub
  have hg0 : g = 0 := by
    by_contra hn
    let hgc : g ∈ Set.center R := Semigroup.mem_center_iff.mpr (fun x => (hg.comm x).symm)
    let q := cproj hg.1 hgc
    have hq : Function.Surjective q := fun x => ⟨x.val, cproj_corner hg.1 hgc x⟩
    have : Nontrivial hg.1.Corner := ⟨1, 0, fun h => hn (congrArg Subtype.val h)⟩
    apply not_bad_of_pi (corner_rightDistributive hg hd) (injective_corner hg.1 hgc hi)
      (P51.P_51_of_surjective q hq hpi) (q u) (q v)
    intro k hk hK
    have hezero : k.val * e = 0 := by
      rw [← Corner.val_mul hg.1 k, mul_assoc]
      have hzero : g * e = 0 := by
        dsimp [g]
        rw [mul_assoc, hf.one_sub.comm e, ← mul_assoc, he.one_sub.comm e, he.mul_one_sub, zero_mul]
      rw [hzero, mul_zero]
    have hfzero : k.val * f = 0 := by
      rw [← Corner.val_mul hg.1 k, mul_assoc]
      have hzero : g * f = 0 := by
        dsimp [g]
        rw [mul_assoc, hf.one_sub.comm f, hf.mul_one_sub, mul_zero]
      rw [hzero, mul_zero]
    apply Subtype.ext
    rcases hK with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ⟨hkc, _, ht'⟩ := corner_transport g hg u v hk ht
      exact (hmax _ hkc ⟨t.val, by rw [one_mul, ht']⟩).symm.trans hezero
    · have ⟨hkc, _, ht'⟩ := corner_transport g hg v u hk ht
      exact (hfmax _ hkc ⟨t.val, by rw [one_mul, ht']⟩).symm.trans hfzero
  have hfe : f * (1 - e) = 1 - e := by
    dsimp [g] at hg0
    rw [mul_sub, mul_one, sub_eq_zero] at hg0
    exact (hf.comm _).trans hg0.symm
  have hs' : (s * v - u) * (1 - e) = 0 := by
    rw [← hfe, ← mul_assoc, hs, zero_mul]
  rw [sub_mul, sub_eq_zero, mul_assoc, ← he.comm u, ← mul_assoc, ← he.comm v] at hr
  rw [sub_mul, sub_eq_zero, mul_assoc, ← he.one_sub.comm v, ← mul_assoc, ← he.one_sub.comm u] at hs'
  exact ⟨e, he, ⟨r * e, hr.symm⟩, ⟨s * (1 - e), hs'.symm⟩⟩

end Global

end DartLean.PIDistribSI

namespace DartLean

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101447 : P_104.right R ∧ P_80.left R ∧ P_51 R → P_104.left R ∧ P_67.left R :=
  fun ⟨hd, hi, hpi⟩ => PIDistribSI.pi_leftDistributive_leftBezout hd hi hpi

theorem T_101447_mirror : P_104.left R ∧ P_80.right R ∧ P_51 R → P_104.right R ∧ P_67.right R := by
  rintro ⟨hd, hi, hpi⟩
  exact T_101447 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hd, hi, P_51.symmetric hpi⟩

end DartLean
