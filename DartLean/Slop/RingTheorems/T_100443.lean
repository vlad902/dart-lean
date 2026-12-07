module

public import DartLean.Slop.RingTheorems.T_100348
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_25.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100443` — a semiperfect right duo right P-injective ring is right continuous

**Citation** (`T_100443/CITE.yaml`): G. Puninski, R. Wisbauer and M. F. Yousif, *On p-injective
rings*, Glasgow Math. J. 37 (1995), 373–378, **Theorem 3.5**, with Lemma 3.2 / Corollary 3.3
(a local right P-injective right duo ring is right uniform).

**Proof.**  Write `1 = ε₁ + ⋯ + εₙ` with orthogonal local idempotents (semiperfect); duo makes
them central.  Each `R εᵢ` is uniform (`exists_ne_zero_mem_span_inter`, PWY Lemma 3.2 in the
corner).  For a left ideal `N`, `N εᵢ ⊆ N` by centrality, so `N` is essential in `R f` with
`f = ∑ {εᵢ | N εᵢ ≠ 0}`: that is CS, and P-injectivity supplies C2 (`T_100348`).

**Sharpness.**  Neither hypothesis besides P-injectivity can be dropped to a DaRT property in
the obvious direction:
* *semiperfect* cannot weaken to semilocal or to orthogonally finite: `A ⋉ K/A` for the semilocal
  PID `A = ℤ` localized away from `(2) ∪ (3)` is commutative, P-injective (every principal ideal
  is an annihilator), has no nontrivial idempotents and is semilocal, but its socle
  `ℤ/2 ⊕ ℤ/3` is not uniform, so it is not CS;
* *right duo* cannot weaken to Abelian (or to left duo): PWY Example 2.4 is local, left
  P-injective and right duo but not left uniform, so (being local) not left CS. -/

namespace DuoPInjective

variable {R : Type u} [Ring R]

/-- A semiperfect ring has a complete orthogonal family of local idempotents. -/
theorem exists_completeOrthogonalIdempotents_of_P_25 (h25 : P_25 R) :
    ∃ (n : ℕ) (ε : Fin n → R), CompleteOrthogonalIdempotents ε ∧ ∀ i, IsLocalIdempotent (ε i) := by
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_isArtinianRing_quotient h25.1
  obtain ⟨l, hprim, hpair, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  have hloc : ∀ a ∈ l, IsLocalIdempotent a := fun a ha =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha)
  let ε : Fin l.length → R := fun i => l[i]
  have hsum : ∑ i, ε i = 1 := by
    change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  have hlocε : ∀ i, IsLocalIdempotent (ε i) := fun i => hloc _ (List.getElem_mem _)
  refine ⟨l.length, ε, ⟨⟨fun i => (hlocε i).isIdempotentElem, fun i j hij => ?_⟩, hsum⟩, hlocε⟩
  rw [List.pairwise_iff_getElem] at hpair
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact (hpair i j i.isLt j.isLt h).1
  · exact (hpair j i j.isLt i.isLt h).2

/-- **PWY Lemma 3.2 in a central local corner (left-handed).**  In a left duo, left P-injective
ring, two nonzero elements `u`, `v` of `R e`, for a central local idempotent `e`, generate left
ideals that meet nontrivially.

If `Ru ∩ Rv = 0` then `x (u + v) = 0` forces `x u = 0`, so P-injectivity gives `u = (u + v) c`.
Duo puts `u (1 - c) ∈ Ru` and `v c ∈ Rv`; they are equal, hence both `0`.  With `a = e c` in the
local corner, `v a = 0` and `u (e - a) = 0`, and one of `a`, `e - a` is invertible in `eRe`. -/
theorem exists_ne_zero_mem_span_inter (hduo : P_84.left R) (hp : P_95.left R) {e : R}
    (he : IsLocalIdempotent e) (hcen : ∀ r, e * r = r * e) {u v : R} (hu : u * e = u)
    (hv : v * e = v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∃ w ≠ 0, w ∈ Ideal.span {u} ∧ w ∈ Ideal.span {v} := by
  by_contra hcon
  push Not at hcon
  have hdisj : ∀ w, w ∈ Ideal.span ({u} : Set R) → w ∈ Ideal.span ({v} : Set R) → w = 0 := by
    intro w hwu hwv
    by_contra hw
    exact hcon w hw hwu hwv
  have hmem : ∀ (x y : R), x * y ∈ Ideal.span ({y} : Set R) := fun x y =>
    Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self y)
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp (u + v) u fun x hx => by
    have h1 : x * u = -(x * v) := by rw [mul_add] at hx; exact eq_neg_of_add_eq_zero_left hx
    exact hdisj _ (hmem x u) (by rw [h1]; exact neg_mem (hmem x v))
  obtain ⟨p, hpu⟩ := DuoDistributive.exists_mul_eq_of_duo hduo u c
  obtain ⟨q, hqv⟩ := DuoDistributive.exists_mul_eq_of_duo hduo v c
  have heq : u - u * c = v * c := by
    calc u - u * c = (u + v) * c - u * c := by rw [← hc]
      _ = v * c := by rw [add_mul]; abel
  have hu' : u - u * c ∈ Ideal.span ({u} : Set R) := by
    rw [← hpu]; exact sub_mem (Ideal.mem_span_singleton_self u) (hmem p u)
  have hv' : v * c ∈ Ideal.span ({v} : Set R) := by rw [← hqv]; exact hmem q v
  have hvc : v * c = 0 := hdisj _ (heq ▸ hu') hv'
  have huc : u - u * c = 0 := heq.trans hvc
  have hei := he.isIdempotentElem
  set a := e * c with ha
  have hea : e * a = a := by rw [ha, ← mul_assoc, hei.eq]
  have hae : a * e = a := by rw [ha, mul_assoc, ← hcen c, ← mul_assoc, hei.eq]
  have hua : u * a = u * c := by rw [ha, ← mul_assoc, hu]
  have hva : v * a = v * c := by rw [ha, ← mul_assoc, hv]
  rcases he.mem_jacobson_or_isUnit a hea hae with hJ | ⟨b, -, -, hab, -⟩
  · obtain ⟨b, -, -, hb, -⟩ := exists_corner_inv_sub_of_mem_jacobson hei hea hae hJ
    apply hu0
    calc u = u * e := hu.symm
      _ = u * ((e - a) * b) := by rw [hb]
      _ = (u * e - u * a) * b := by rw [← mul_assoc, mul_sub]
      _ = 0 := by rw [hu, hua, huc, zero_mul]
  · apply hv0
    calc v = v * e := hv.symm
      _ = v * a * b := by rw [mul_assoc, hab]
      _ = 0 := by rw [hva, hvc, zero_mul]

/-- **Left-handed core of T_100443**: a semiperfect, left duo, left P-injective ring is left CS. -/
theorem isCSRing_of_P_25_of_duo_of_P_95 (h25 : P_25 R) (hduo : P_84.left R)
    (hp : P_95.left R) : IsCSRing R := by
  classical
  obtain ⟨n, ε, hc, hloc⟩ := exists_completeOrthogonalIdempotents_of_P_25 h25
  have hcen : ∀ i r, ε i * r = r * ε i := fun i r =>
    DuoDistributive.idem_comm_of_duo hduo (hloc i).isIdempotentElem.eq r
  have hdecomp : ∀ x : R, x = ∑ i, x * ε i := fun x => by
    rw [← Finset.mul_sum, hc.complete, mul_one]
  intro N
  set S : Finset (Fin n) := Finset.univ.filter fun i => ∃ y ∈ N, y * ε i ≠ 0
  set f : R := ∑ i ∈ S, ε i with hfdef
  have hf : IsIdempotentElem f := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hfε : ∀ i ∈ S, ε i * f = ε i := fun i hi => hc.toOrthogonalIdempotents.mul_sum_of_mem hi
  -- elements killed by every `εᵢ` with `i ∉ S` lie in `R f`
  have hmemf : ∀ x : R, (∀ i ∉ S, x * ε i = 0) → x = x * f := fun x hx => by
    conv_lhs => rw [hdecomp x]
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hx i hi]
  refine ⟨Ideal.span {f}, ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hf⟩, fun x hx => ?_, ?_⟩
  · rw [hmemf x fun i hi => by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, h⟩)]
    exact Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self f)
  · intro K hK hK0
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK hkK)
    -- some `εᵢ` with `i ∈ S` does not kill `k`
    obtain ⟨i, hiS, hki⟩ : ∃ i ∈ S, r * f * ε i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hout : ∀ i ∉ S, r * f * ε i = 0 := fun i hi => by
        rw [mul_assoc, hfdef, Finset.sum_mul, Finset.sum_eq_zero fun j hj =>
          hc.toOrthogonalIdempotents.ortho (by rintro rfl; exact hi hj), mul_zero]
      apply hk0
      rw [hdecomp (r * f), ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hout i hi]
      exact Finset.sum_eq_zero hall
    obtain ⟨y, hyN, hy0⟩ := (Finset.mem_filter.mp hiS).2
    have hei := (hloc i).isIdempotentElem
    obtain ⟨w, hw0, hwu, hwv⟩ := exists_ne_zero_mem_span_inter hduo hp (hloc i) (hcen i)
      (u := y * ε i) (v := r * f * ε i) (by rw [mul_assoc, hei.eq]) (by rw [mul_assoc, hei.eq])
      hy0 hki
    refine fun h => hw0 ?_
    have hwN : w ∈ N := (Ideal.span_singleton_le_iff_mem N).mpr
      (by rw [← hcen]; exact N.mul_mem_left _ hyN) hwu
    have hwK : w ∈ K := (Ideal.span_singleton_le_iff_mem K).mpr
      (by rw [← hcen]; exact K.smul_mem (ε i) hkK) hwv
    have : w ∈ N ⊓ K := Submodule.mem_inf.mpr ⟨hwN, hwK⟩
    rwa [h, Submodule.mem_bot] at this

end DuoPInjective

variable {R : Type u} [Ring R]

/-- Left mirror of **T_100443**: *semiperfect ∧ left duo ∧ left principally injective ⟹ left
continuous*. -/
theorem T_100443_left : P_25 R ∧ P_84.left R ∧ P_95.left R → P_92.left R :=
  fun ⟨h25, hduo, hp⟩ => T_100348_left
    ⟨hp, P_110_of_isCSRing (DuoPInjective.isCSRing_of_P_25_of_duo_of_P_95 h25 hduo hp)⟩

/-- **T_100443** (DaRT side codes `0 ∧ 3 ∧ 3 ⟹ 3`): *semiperfect ∧ right duo ∧ right principally
injective ⟹ right continuous*. -/
@[dart_ring_theorem]
theorem T_100443 : P_25 R ∧ P_84.right R ∧ P_95.right R → P_92.right R :=
  fun ⟨h25, hduo, hp⟩ => T_100443_left (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, hduo, hp⟩

end DartLean
