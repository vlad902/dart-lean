module

public import DartLean.Slop.Distributive.DistribSITwoPrimal

@[expose] public section

namespace DartLean.PIDistribSI

/-! # The quotient by elements nilpotent locally on central corners

An element is locally nilpotent here if every nonzero central corner has
a nonzero smaller corner on which the element is nilpotent. This ideal
imposes no uniform bound on the nilpotence exponents.
-/

open FibredChain DistribSI DistribSITwoPrimal

variable {R : Type*} [Ring R]

/-- Nilpotence holds on a dense set of central corners. -/
def IsCentralLocallyNil (x : R) : Prop :=
  ∀ e : R, IsCI e → e ≠ 0 → ∃ d : R, IsCI d ∧ d ≠ 0 ∧ d * e = d ∧ IsNilpotent (x * d)

theorem isCentralLocallyNil_of_isNilpotent {x : R} (hx : IsNilpotent x) :
    IsCentralLocallyNil x := by
  intro e he he0
  obtain ⟨n, hn⟩ := hx
  refine ⟨e, he, he0, he.mul_self, n, ?_⟩
  rw [(show Commute x e from (he.comm x).symm).mul_pow, hn, zero_mul]

theorem isNilpotent_mul_ci {x e : R} (hx : IsNilpotent x) (he : IsCI e) :
    IsNilpotent (x * e) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [(show Commute x e from (he.comm x).symm).mul_pow, hn, zero_mul]⟩

private theorem eq_mul_mul_of_le {x d e : R} (he : IsCI e) (hde : d * e = d) :
    x * d = (x * e) * d := by rw [mul_assoc, he.comm d, hde]

/-- The locally nilpotent elements form a two-sided ideal since the prime radical
contains every nilpotent element in a right distributive, left self-injective ring. -/
def centralNil (h : Hyp0 R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | IsCentralLocallyNil x}
    (isCentralLocallyNil_of_isNilpotent (by simp))
    (fun {x y} hx hy e he he0 => by
      obtain ⟨d, hd, hd0, hde, hxd⟩ := hx e he he0
      obtain ⟨f, hf, hf0, hfd, hyf⟩ := hy d hd hd0
      have hxf : IsNilpotent (x * f) := by
        rw [eq_mul_mul_of_le hd hfd]
        exact isNilpotent_mul_ci hxd hf
      refine ⟨f, hf, hf0, IsCI.le_trans' hfd hde, ?_⟩
      rw [add_mul]
      exact isNilpotent_of_mem_primeRadical ((primeRadical R).add_mem
        (mem_primeRadical.mpr fun _ hp => DistribSITwoPrimal.mem_of_isNilpotent h hp hxf)
        (mem_primeRadical.mpr fun _ hp => DistribSITwoPrimal.mem_of_isNilpotent h hp hyf)))
    (fun hx e he he0 => by
      obtain ⟨d, hd, hd0, hde, hxd⟩ := hx e he he0
      exact ⟨d, hd, hd0, hde, by rw [neg_mul]; exact hxd.neg⟩)
    (fun {x y} hy e he he0 => by
      obtain ⟨d, hd, hd0, hde, hyd⟩ := hy e he he0
      refine ⟨d, hd, hd0, hde, ?_⟩
      rw [mul_assoc]
      exact isNilpotent_of_mem_primeRadical ((primeRadical R).mul_mem_left _ _
        (mem_primeRadical.mpr fun _ hp => DistribSITwoPrimal.mem_of_isNilpotent h hp hyd)))
    (fun {x y} hx e he he0 => by
      obtain ⟨d, hd, hd0, hde, hxd⟩ := hx e he he0
      refine ⟨d, hd, hd0, hde, ?_⟩
      rw [mul_assoc, ← hd.comm, ← mul_assoc]
      exact isNilpotent_of_mem_primeRadical ((primeRadical R).mul_mem_right _ _
        (mem_primeRadical.mpr fun _ hp => DistribSITwoPrimal.mem_of_isNilpotent h hp hxd)))

theorem mem_centralNil {h : Hyp0 R} {x : R} : x ∈ centralNil h ↔ IsCentralLocallyNil x := by
  apply TwoSidedIdeal.mem_mk'

theorem centralNil_closed {h : Hyp0 R} {x e : R} {S : Set R}
    (hS : ∀ d ∈ S, IsCI d) (he : IsCI e) (hde : ∀ d ∈ S, d * e = d)
    (hy : ∀ y, (∀ d ∈ S, y * d = 0) → y * e = 0)
    (hx : ∀ d ∈ S, x * d ∈ centralNil h) : x * e ∈ centralNil h := by
  rw [mem_centralNil]
  intro f hf hf0
  by_cases hfe : f * e = 0
  · refine ⟨f, hf, hf0, hf.mul_self, 1, ?_⟩
    rw [pow_one, mul_assoc, he.comm f, hfe, mul_zero]
  · have hs : ∃ d ∈ S, f * d ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hfe (hy f hn)
    obtain ⟨d, hdS, hf0⟩ := hs
    have hd := hS d hdS
    obtain ⟨g, hg, hg0, hgf, hxg⟩ := (mem_centralNil.mp (hx d hdS)) (f * d) (hf.mul hd) hf0
    have hgd : g * d = g :=
      IsCI.le_trans' hgf (by rw [mul_assoc, hd.mul_self])
    have hgf' : g * f = g :=
      IsCI.le_trans' hgf (by rw [mul_assoc, hd.comm f, ← mul_assoc, hf.mul_self])
    have hge := IsCI.le_trans' hgd (hde d hdS)
    refine ⟨g, hg, hg0, hgf', ?_⟩
    rwa [← eq_mul_mul_of_le hd hgd, eq_mul_mul_of_le he hge] at hxg

theorem exists_largest_centralNil (h : Hyp0 R) (x : R) :
    ∃ e, IsCI e ∧ x * e ∈ centralNil h ∧
      ∀ f, IsCI f → x * f ∈ centralNil h → f * e = f :=
  exists_largest h (fun e => x * e ∈ centralNil h)
    (fun e f _ hx _ => by rw [← mul_assoc]; exact (centralNil h).mul_mem_right _ _ hx)
    (fun S e hS _ he hde hy => centralNil_closed (fun d hd => (hS d hd).1) he hde hy
      (fun d hd => (hS d hd).2))

theorem centralNil_le_jacobson (h : Hyp0 R) {x : R} (hx : x ∈ centralNil h) :
    x ∈ Ring.jacobson R := by
  -- A semiregular decomposition of x cannot have a nonzero idempotent on a
  -- corner where x is nilpotent.
  obtain ⟨e, he, he_x, heJ⟩ := isSemiregularRing_of_injective h.inj x
  have hec := isCI_of_idem h he
  have he0 : e = 0 := by
    by_contra hne
    obtain ⟨d, hd, hd0, hde, hxd⟩ := (mem_centralNil.mp hx) e hec hne
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp he_x
    have hdJ : d ∈ Ring.jacobson R := by
      rw [← hde, hd.comm e, ← ht, mul_assoc]
      exact (Ring.jacobson R).mul_mem_left t
        (DistribSITwoPrimal.mem_jacobson_of_isNilpotent h hxd)
    have hdz : d * (1 - d) = 0 := hd.mul_one_sub
    exact hd0 ((TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hdJ).mul_left_eq_zero.mp hdz)
  simpa only [he0, sub_zero, mul_one] using heJ

abbrev CentralNilQuotient (h : Hyp0 R) := R ⧸ (centralNil h).asIdeal

abbrev centralNilMk (h : Hyp0 R) : R →+* CentralNilQuotient h := Ideal.Quotient.mk _

theorem centralNilMk_eq_zero (h : Hyp0 R) {x : R} :
    centralNilMk h x = 0 ↔ x ∈ centralNil h :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

theorem centralNilQuotient_isReduced (h : Hyp0 R) : IsReduced (CentralNilQuotient h) := by
  constructor
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨n, hn⟩ := hq
  have hn' : x ^ n ∈ centralNil h := (centralNilMk_eq_zero h).mp
    (by simpa only [map_pow] using hn)
  apply (centralNilMk_eq_zero h).mpr
  rw [mem_centralNil]
  intro e he he0
  obtain ⟨d, hd, hd0, hde, ⟨m, hm⟩⟩ := (mem_centralNil.mp hn') e he he0
  refine ⟨d, hd, hd0, hde, ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero, one_mul] at hm
    exact (hd0 (by
      cases m with
      | zero => rw [pow_zero] at hm; exact (one_mul d).symm.trans (by rw [hm, zero_mul])
      | succ m =>
        have hp (k : ℕ) : d ^ (k + 1) = d := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, hd.mul_self]
        exact (hp m).symm.trans hm)).elim
  | succ n =>
    have hp (k : ℕ) : d ^ (k + 1) = d := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hd.mul_self]
    refine ⟨(n + 1) * m, ?_⟩
    rw [pow_mul, (show Commute x d from (hd.comm x).symm).mul_pow, hp]
    exact hm

theorem ci_lifts_centralNilQuotient (h : Hyp0 R) {q : CentralNilQuotient h}
    (hq : IsIdempotentElem q) : ∃ e, IsCI e ∧ centralNilMk h e = q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨e, he, he_x, heJ⟩ := isSemiregularRing_of_injective h.inj x
  have hec := isCI_of_idem h he
  let π := centralNilMk h
  have hef : π e * π x = π e := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp he_x
    have htx : π e = π t * π x := by rw [← map_mul, ht]
    conv_lhs => rw [htx, mul_assoc, hq.eq]
    exact htx.symm
  have hce := isCI_map (φ := π) Ideal.Quotient.mk_surjective hec
  have hpJ : FibredChain.IsJ (π (x * (1 - e))) :=
    isJ_map (φ := π) Ideal.Quotient.mk_surjective (isJ_of_mem_jacobson heJ)
  have heq : π (x * (1 - e)) = π x - π e := by
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, ← hce.comm (π x), hef]
  have hid : (π x - π e) * (π x - π e) = π x - π e := by
    rw [mul_sub, sub_mul, sub_mul, hq.eq, hef, ← hce.comm (π x), hef, hce.mul_self]
    noncomm_ring
  have hzero : π x - π e = 0 := by
    rw [heq] at hpJ
    have hunit := hpJ (-1) 1
    rw [neg_mul, one_mul, mul_one] at hunit
    have hunit' : IsUnit (1 - (π x - π e)) := by simpa only [sub_eq_add_neg] using hunit
    exact hunit'.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hid, sub_self])
  exact ⟨e, hec, (sub_eq_zero.mp hzero).symm⟩

theorem centralNilMk_ne_zero_of_isCI (h : Hyp0 R) {e : R} (he : IsCI e) (he0 : e ≠ 0) :
    centralNilMk h e ≠ 0 := by
  intro H
  obtain ⟨d, hd, hd0, hde, n, hn⟩ :=
    (mem_centralNil.mp ((centralNilMk_eq_zero h).mp H)) e he he0
  rw [he.comm d, hde] at hn
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact hd0 ((one_mul d).symm.trans (by rw [hn, zero_mul]))
  | succ n =>
    have hp (k : ℕ) : d ^ (k + 1) = d := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hd.mul_self]
    exact hd0 ((hp n).symm.trans hn)

theorem compare_centralNilQuotient (h : Hyp0 R) (a b : CentralNilQuotient h) :
    ∃ e, IsCI e ∧ (∃ r, b * e = a * r) ∧ ∃ r, a * (1 - e) = b * r := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  let π := centralNilMk h
  obtain ⟨e, he, ⟨r, hr⟩, ⟨s, hs⟩⟩ := compare h x y
  refine ⟨π e, isCI_map (φ := π) Ideal.Quotient.mk_surjective he, ⟨π r, ?_⟩, ⟨π s, ?_⟩⟩
  · rw [← map_mul π, ← map_mul π, hr]
  · rw [← map_one π, ← map_sub π, ← map_mul π, ← map_mul π, hs]

private theorem isReduced_mul_swap {S : Type*} [Ring S] [IsReduced S] {a b : S}
    (hab : a * b = 0) : b * a = 0 := IsReduced.eq_zero _ ⟨2, by
      rw [pow_two, mul_assoc, ← mul_assoc a, hab, zero_mul, mul_zero]⟩

theorem centralNilQuotient_mul_eq_zero_of_full (h : Hyp0 R) {a b : CentralNilQuotient h}
    (hb : ∀ e : CentralNilQuotient h, IsCI e → b * e = 0 → e = 0)
    (hab : a * b = 0) : a = 0 := by
  have : IsReduced (CentralNilQuotient h) := centralNilQuotient_isReduced h
  have hba := isReduced_mul_swap hab
  obtain ⟨e, he, ⟨r, hr⟩, ⟨s, hs⟩⟩ := compare_centralNilQuotient h a b
  have hbe : b * e = 0 := IsReduced.eq_zero _ ⟨2, by
    calc
      (b * e) ^ 2 = b * (b * e) := by
        rw [(show Commute b e from (he.comm b).symm).mul_pow, pow_two b, pow_two e, he.mul_self, mul_assoc]
      _ = 0 := by rw [hr, ← mul_assoc, hba, zero_mul]⟩
  have he0 := hb e he hbe
  rw [he0, sub_zero, mul_one] at hs
  exact IsReduced.eq_zero _ ⟨2, by
    rw [pow_two]
    calc a * a = a * (b * s) := congrArg (a * ·) hs
      _ = 0 := by rw [← mul_assoc, hab, zero_mul]⟩

end DartLean.PIDistribSI
