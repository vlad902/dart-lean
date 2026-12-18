module

public import DartLean.Slop.Annihilators.CentralCover
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- A central support for an element in a two-sided ideal can be removed while
keeping the identity modulo that ideal. -/
theorem exists_central_cut_of_mem_twoSidedIdeal
    (hsupport : ∀ x : R, ∃ c : R, IsIdempotentElem c ∧ c ∈ Set.center R ∧
      c * x = x ∧ c ∈ TwoSidedIdeal.span {x})
    {I : TwoSidedIdeal R} {x : R} (hx : x ∈ I) :
    ∃ d : R, IsIdempotentElem d ∧ d ∈ Set.center R ∧ d * x = 0 ∧ 1 - d ∈ I := by
  obtain ⟨c, hc, hcc, hcx, hmem⟩ := hsupport x
  have hspan : TwoSidedIdeal.span ({x} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  exact ⟨1 - c, hc.one_sub, one_sub_mem_center hcc, by rw [sub_mul, one_mul, hcx, sub_self],
    by simpa using hspan hmem⟩

theorem TwoSidedIdeal.exists_le_coatom {J : TwoSidedIdeal R} (hJ : J ≠ ⊤) :
    ∃ I : TwoSidedIdeal R, IsCoatom I ∧ J ≤ I := by
  let S : Set (TwoSidedIdeal R) := {I | J ≤ I ∧ (1 : R) ∉ I}
  have hJS : J ∈ S := ⟨le_rfl, fun hone => hJ ((TwoSidedIdeal.one_mem_iff J).mp hone)⟩
  obtain ⟨I, -, hI⟩ := zorn_le_nonempty₀ S (fun c hc hchain K hK => by
    refine ⟨TwoSidedIdeal.mk' {x : R | ∃ D ∈ c, x ∈ D} ⟨K, hK, K.zero_mem⟩ ?_ ?_ ?_ ?_, ?_, ?_⟩
    · rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
      rcases hchain.total hA hB with h | h
      · exact ⟨B, hB, B.add_mem (h hx) hy⟩
      · exact ⟨A, hA, A.add_mem hx (h hy)⟩
    · rintro x ⟨A, hA, hx⟩
      exact ⟨A, hA, A.neg_mem hx⟩
    · rintro x y ⟨A, hA, hy⟩
      exact ⟨A, hA, A.mul_mem_left _ _ hy⟩
    · rintro x y ⟨A, hA, hx⟩
      exact ⟨A, hA, A.mul_mem_right _ _ hx⟩
    · refine ⟨fun x hx => ?_, ?_⟩
      · rw [TwoSidedIdeal.mem_mk']
        exact ⟨K, hK, (hc hK).1 hx⟩
      · rw [TwoSidedIdeal.mem_mk']
        rintro ⟨A, hA, hone⟩
        exact (hc hA).2 hone
    · intro A hA x hx
      rw [TwoSidedIdeal.mem_mk']
      exact ⟨A, hA, hx⟩) J hJS
  refine ⟨I, ⟨fun h => hI.1.2 (h ▸ TwoSidedIdeal.mem_top R), fun K hIK => ?_⟩, hI.1.1⟩
  by_contra hK
  exact hIK.not_ge (hI.2 ⟨hI.1.1.trans hIK.le,
    fun hone => hK ((TwoSidedIdeal.one_mem_iff K).mp hone)⟩ hIK.le)

/-- The quotient by a maximal two-sided ideal, as a ring congruence quotient, is simple. -/
theorem TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom {I : TwoSidedIdeal R}
    (hI : IsCoatom I) :
    IsSimpleRing I.ringCon.Quotient := by
  let π := I.ringCon.mk'
  have hker (x : R) : π x = 0 ↔ x ∈ I :=
    (RingCon.eq I.ringCon).trans (I.mem_iff x).symm
  have : Nontrivial I.ringCon.Quotient := nontrivial_iff.mpr ⟨1, 0, fun h =>
    hI.1 ((TwoSidedIdeal.one_mem_iff _).mp ((hker 1).mp h))⟩
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro J
  let K := J.comap π
  have hIK : I ≤ K := fun x hx => by
    change π x ∈ J
    rw [(hker _).mpr hx]
    exact J.zero_mem
  rcases eq_or_lt_of_le hIK with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
    exact (TwoSidedIdeal.mem_bot _).mpr ((hker _).mpr (h.symm ▸ (show y ∈ K from hx)))
  · right
    apply TwoSidedIdeal.eq_top J
    have H : (1 : R) ∈ K := (hI.2 K h) ▸ TwoSidedIdeal.mem_top R
    change π 1 ∈ J at H
    simpa only [map_one] using H

/-- The quotient by a maximal two-sided ideal is simple. -/
theorem TwoSidedIdeal.isSimpleRing_quotient_of_isCoatom {P : TwoSidedIdeal R} (hP : IsCoatom P) :
    IsSimpleRing (R ⧸ P.asIdeal) := by
  let mk := Ideal.Quotient.mk P.asIdeal
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨Ideal.Quotient.nontrivial_iff.mpr fun h => hP.1 ?_,
    fun J hJ => ?_⟩
  · exact (TwoSidedIdeal.one_mem_iff P).mp
      (TwoSidedIdeal.mem_asIdeal.mp (h ▸ Submodule.mem_top))
  · have hle : P ≤ (J.comap mk).toTwoSided := fun x hx => Ideal.mem_toTwoSided.mpr <| by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hx)]
      exact J.zero_mem
    rcases hle.eq_or_lt with h | h
    · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun q hq => ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr ?_)
      rw [h]
      exact Ideal.mem_toTwoSided.mpr hq
    · refine Or.inr ((Ideal.eq_top_iff_one J).mpr ?_)
      have h1 : (1 : R) ∈ (J.comap mk).toTwoSided := hP.2 _ h ▸ TwoSidedIdeal.mem_top R
      simpa using Ideal.mem_toTwoSided.mp h1

/-- Patch units from maximal two-sided quotients using central supports. The eligible
elements are closed under addition and multiplication by central idempotents. -/
theorem exists_unit_of_biregular_quotient_units
    (hsupport : ∀ x : R, ∃ c : R, IsIdempotentElem c ∧ c ∈ Set.center R ∧
      c * x = x ∧ c ∈ TwoSidedIdeal.span {x})
    (eligible : R → Prop) (hzero : eligible 0)
    (hadd : ∀ {a b}, eligible a → eligible b → eligible (a + b))
    (hcut : ∀ {c a}, IsIdempotentElem c → c ∈ Set.center R → eligible a → eligible (c * a))
    (hlocal : ∀ I : TwoSidedIdeal R, IsCoatom I →
      ∃ a b : R, eligible a ∧ a * b - 1 ∈ I ∧ b * a - 1 ∈ I) :
    ∃ a : R, eligible a ∧ IsUnit a := by
  classical
  let Good (c : R) := IsIdempotentElem c ∧ c ∈ Set.center R ∧
    ∃ a b : R, eligible a ∧ c * a = a ∧ c * b = b ∧ a * b = c ∧ b * a = c
  have hgood0 : Good 0 := ⟨by simp [IsIdempotentElem], (Subring.center R).zero_mem, 0, 0, hzero, by simp, by simp, by simp, by simp⟩
  have hgoodCut {c d : R} (hc : Good c) (hd : IsIdempotentElem d) (hdc : d ∈ Set.center R) :
      Good (d * c) := by
    obtain ⟨hci, hcc, a, b, ha, hca, hcb, hab, hba⟩ := hc
    have H (x y : R) : d * x * (d * y) = d * (x * y) := by
      calc
        _ = d * (x * d) * y := by noncomm_ring
        _ = d * (d * x) * y := by rw [Semigroup.mem_center_iff.mp hdc x]
        _ = d * (x * y) := by rw [← mul_assoc d d, hd.eq, mul_assoc]
    have hdi : IsIdempotentElem (d * c) := by
      change d * c * (d * c) = d * c
      rw [H, hci.eq]
    exact ⟨hdi, (Subring.center R).mul_mem hdc hcc, d * a, d * b, hcut hd hdc ha,
      by rw [H, hca], by rw [H, hcb], by rw [H, hab], by rw [H, hba]⟩
  have hgoodAdd {c d : R} (hc : Good c) (hd : Good d) (hcd : c * d = 0) : Good (c + d) := by
    obtain ⟨hci, hcc, a, b, ha, hca, hcb, hab, hba⟩ := hc
    obtain ⟨hdi, hdc, a', b', ha', hda, hdb, hab', hba'⟩ := hd
    have hdc0 : d * c = 0 := (Semigroup.mem_center_iff.mp hcc d).trans hcd
    have cross {u v : R} (hu : c * u = u) (hv : d * v = v) : u * v = 0 := by
      have hud : u * d = 0 := by
        calc
          u * d = d * u := Semigroup.mem_center_iff.mp hdc u
          _ = d * (c * u) := by rw [hu]
          _ = 0 := by rw [← mul_assoc, hdc0, zero_mul]
      rw [← hv, ← mul_assoc, hud, zero_mul]
    have cross' {u v : R} (hu : d * u = u) (hv : c * v = v) : u * v = 0 := by
      have huc : u * c = 0 := by
        calc
          u * c = c * u := Semigroup.mem_center_iff.mp hcc u
          _ = c * (d * u) := by rw [hu]
          _ = 0 := by rw [← mul_assoc, hcd, zero_mul]
      rw [← hv, ← mul_assoc, huc, zero_mul]
    refine ⟨?_, (Subring.center R).add_mem hcc hdc, a + a', b + b', hadd ha ha', ?_, ?_, ?_, ?_⟩
    · change (c + d) * (c + d) = c + d
      rw [add_mul, mul_add, mul_add, hci.eq, hdi.eq, hcd, hdc0, add_zero, zero_add]
    · rw [mul_add, add_mul, add_mul, hca, hda, cross hci.eq hda, cross' hdi.eq hca,
        add_zero, zero_add]
    · rw [mul_add, add_mul, add_mul, hcb, hdb, cross hci.eq hdb, cross' hdi.eq hcb,
        add_zero, zero_add]
    · rw [mul_add, add_mul, add_mul, hab, hab', cross hca hdb, cross' hda hcb,
        add_zero, zero_add]
    · rw [mul_add, add_mul, add_mul, hba, hba', cross hcb hda, cross' hdb hca,
        add_zero, zero_add]
  have hjoin {c d : R} (hc : Good c) (hd : Good d) :
      ∃ q : R, Good q ∧ q * c = c ∧ q * d = d := by
    have hcom := hc.1.one_sub
    have hcomc := one_sub_mem_center hc.2.1
    have hz : c * (1 - c) = 0 := by rw [mul_sub, mul_one, hc.1.eq, sub_self]
    refine ⟨c + (1 - c) * d, hgoodAdd hc (hgoodCut hd hcom hcomc)
      (by rw [← mul_assoc, hz, zero_mul]), ?_, ?_⟩
    · rw [add_mul, hc.1.eq, mul_assoc, Semigroup.mem_center_iff.mp hc.2.1 d, ← mul_assoc,
        sub_mul, one_mul, hc.1.eq, sub_self, zero_mul, add_zero]
    · rw [add_mul, mul_assoc, hd.1.eq, sub_mul, one_mul]
      abel
  let supported : Set R := {x | ∃ c, Good c ∧ c * x = x}
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' supported ⟨0, hgood0, by simp⟩
    (by
      rintro x y ⟨c, hc, hcx⟩ ⟨d, hd, hdy⟩
      obtain ⟨q, hq, hqc, hqd⟩ := hjoin hc hd
      exact ⟨q, hq, by
        rw [mul_add]
        congr 1
        · rw [← hcx, ← mul_assoc, hqc]
        · rw [← hdy, ← mul_assoc, hqd]⟩)
    (by
      rintro x ⟨c, hc, hcx⟩
      exact ⟨c, hc, by rw [mul_neg, hcx]⟩)
    (by
      rintro x y ⟨c, hc, hcy⟩
      exact ⟨c, hc, by rw [← mul_assoc, ← Semigroup.mem_center_iff.mp hc.2.1 x, mul_assoc, hcy]⟩)
    (by
      rintro x y ⟨c, hc, hcx⟩
      exact ⟨c, hc, by rw [← mul_assoc, hcx]⟩)
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨I, hI, hJI⟩ := TwoSidedIdeal.exists_le_coatom hJ
    obtain ⟨a, b, ha, hab, hba⟩ := hlocal I hI
    obtain ⟨c, hci, hcc, hc0, hcI⟩ := exists_central_cut_of_mem_twoSidedIdeal hsupport hab
    obtain ⟨d, hdi, hdc, hd0, hdI⟩ := exists_central_cut_of_mem_twoSidedIdeal hsupport hba
    let e := c * d
    have hei : IsIdempotentElem e := by
      change c * d * (c * d) = c * d
      rw [show c * d * (c * d) = c * (d * c) * d by noncomm_ring,
        Semigroup.mem_center_iff.mp hcc d, ← mul_assoc c c, hci.eq, mul_assoc, hdi.eq]
    have hec : e ∈ Set.center R := (Subring.center R).mul_mem hcc hdc
    have hab' : e * (a * b) = e := by
      have h : e * (a * b - 1) = 0 := by
        dsimp [e]
        rw [Semigroup.mem_center_iff.mp hdc c, mul_assoc, hc0, mul_zero]
      rwa [mul_sub, mul_one, sub_eq_zero] at h
    have hba' : e * (b * a) = e := by
      have h : e * (b * a - 1) = 0 := by dsimp [e]; rw [mul_assoc, hd0, mul_zero]
      rwa [mul_sub, mul_one, sub_eq_zero] at h
    have H (u v : R) : e * u * (e * v) = e * (u * v) := by
      calc
        _ = e * (u * e) * v := by noncomm_ring
        _ = e * (e * u) * v := by rw [Semigroup.mem_center_iff.mp hec u]
        _ = e * (u * v) := by rw [← mul_assoc e e, hei.eq, mul_assoc]
    have he : Good e := ⟨hei, hec, e * a, e * b, hcut hei hec ha,
      by rw [← mul_assoc, hei.eq], by rw [← mul_assoc, hei.eq], by rw [H, hab'], by rw [H, hba']⟩
    have heI : e ∈ I := hJI (by
      rw [show J = _ from rfl, TwoSidedIdeal.mem_mk']
      exact ⟨e, he, hei.eq⟩)
    have h1e : 1 - e ∈ I := by
      rw [show 1 - e = (1 - c) + c * (1 - d) by dsimp [e]; noncomm_ring]
      exact I.add_mem hcI (I.mul_mem_left _ _ hdI)
    exact hI.1 (TwoSidedIdeal.one_mem_iff _ |>.mp (by simpa using I.add_mem h1e heI))
  have hone : (1 : R) ∈ J := hJ ▸ TwoSidedIdeal.mem_top R
  have hs : ∃ c : R, Good c ∧ c * 1 = 1 := by
    simpa only [J, TwoSidedIdeal.mem_mk', supported, Set.mem_ofPred_eq] using hone
  obtain ⟨c, hc, hc1⟩ := hs
  obtain ⟨_, _, a, b, ha, _, _, hab, hba⟩ := hc
  rw [mul_one] at hc1
  exact ⟨a, ha, isUnit_iff_exists.mpr ⟨b, hc1 ▸ hab, hc1 ▸ hba⟩⟩

end DartLean
