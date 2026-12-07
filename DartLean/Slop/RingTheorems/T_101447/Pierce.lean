module

public import DartLean.Slop.Distributive.DistribSIClosedCuts
public import DartLean.Slop.RingTheorems.T_215
public import DartLean.Slop.Injectivity.SelfInjective
public import DartLean.RingProperties.P_76.Def

@[expose] public section

/-! # Full-support obstructions and Pierce stalks

A full-support witness to the obstruction to right duo, and the domain quotient and divisible
annihilator layer at a Pierce stalk.
-/

namespace DartLean.PIDistribSI

/-! ## A full-support witness to the obstruction to right duo -/

section GlobalObstruction

open FibredChain DistribSI DistribSITwoPrimal

variable {R : Type*} [Ring R]

def NonDuoOn (a x e : R) : Prop :=
  ∀ d, IsCI d → d * e = d → (∃ t, (a * x - x * t) * d = 0) → d = 0

def FullModNil (h : Hyp0 R) (a : R) : Prop :=
  ∀ d, IsCI d → a * d ∈ centralNil h → d = 0

theorem fullModNil_mul_mem_iff (h : Hyp0 R) {a b : R} (ha : FullModNil h a) :
    a * b ∈ centralNil h ↔ b ∈ centralNil h := by
  refine ⟨fun hab => ?_, fun hb => (centralNil h).mul_mem_left _ _ hb⟩
  apply (centralNilMk_eq_zero h).mp
  have ha' (e : CentralNilQuotient h) (he : IsCI e) (h0 : centralNilMk h a * e = 0) : e = 0 := by
    obtain ⟨d, hd, rfl⟩ := ci_lifts_centralNilQuotient h he.1
    have hz : d = 0 := ha d hd ((centralNilMk_eq_zero h).mp (by rwa [map_mul]))
    rw [hz, map_zero]
  have : IsReduced (CentralNilQuotient h) := centralNilQuotient_isReduced h
  have heq : centralNilMk h a * centralNilMk h b = 0 :=
    (map_mul (centralNilMk h) _ _).symm.trans ((centralNilMk_eq_zero h).mpr hab)
  have heq' : centralNilMk h b * centralNilMk h a = 0 := IsReduced.eq_zero _ ⟨2, by
    rw [pow_two, mul_assoc, ← mul_assoc (centralNilMk h a), heq, zero_mul, mul_zero]⟩
  exact centralNilQuotient_mul_eq_zero_of_full h ha' heq'

theorem fullModNil_swap_mul_mem_iff (h : Hyp0 R) {a b : R} (ha : FullModNil h a) :
    b * a ∈ centralNil h ↔ b ∈ centralNil h := by
  refine ⟨fun hba => (fullModNil_mul_mem_iff h ha).mp ?_, fun hb => (centralNil h).mul_mem_right _ _ hb⟩
  have : IsReduced (CentralNilQuotient h) := centralNilQuotient_isReduced h
  have heq : centralNilMk h b * centralNilMk h a = 0 :=
    (map_mul (centralNilMk h) _ _).symm.trans ((centralNilMk_eq_zero h).mpr hba)
  apply (centralNilMk_eq_zero h).mp
  rw [map_mul]
  exact IsReduced.eq_zero _ ⟨2, by
    rw [pow_two, mul_assoc, ← mul_assoc (centralNilMk h b), heq, zero_mul, mul_zero]⟩

theorem centralNil_divisible (h : Hyp0 R) {a n : R} (ha : FullModNil h a)
    (hn : n ∈ centralNil h) : ∃ t ∈ centralNil h, n = a * t := by
  obtain ⟨e, he, ⟨r, hr⟩, ⟨s, hs⟩⟩ := compare h a n
  have he0 : 1 - e = 0 := ha _ he.one_sub (hs ▸ (centralNil h).mul_mem_right _ _ hn)
  have he1 : e = 1 := (sub_eq_zero.mp he0).symm
  rw [he1, mul_one] at hr
  exact ⟨r, (fullModNil_mul_mem_iff h ha).mp (hr ▸ hn), hr⟩

theorem exists_nonDuoOn_full (h : Hyp0 R)
    (hbad : ∀ e : R, IsCI e → e ≠ 0 → ∃ d a x : R, IsCI d ∧ d ≠ 0 ∧ d * e = d ∧ NonDuoOn a x d) :
    ∃ a x : R, NonDuoOn a x 1 := by
  classical
  let P (e : R) := ∃ a x : R, NonDuoOn a x e
  have hdown (e f : R) (he : IsCI e) (hPe : P e) (hf : IsCI f) : P (e * f) := by
    rcases hPe with ⟨a, x, hax⟩
    exact ⟨a, x, fun d hd hdf H => hax d hd
      (IsCI.le_trans' hdf (by rw [mul_assoc, hf.comm e, ← mul_assoc, he.mul_self])) H⟩
  have hjoin (S : Set R) (e : R) (hS : ∀ d ∈ S, IsCI d ∧ P d)
      (hpw : S.Pairwise (fun d d' => d * d' = 0)) (_he : IsCI e) (_hde : ∀ d ∈ S, d * e = d)
      (hz : ∀ z, (∀ d ∈ S, z * d = 0) → z * e = 0) : P e := by
    let A (d : R) := if hd : d ∈ S then (hS d hd).2.choose else 0
    let X (d : R) := if hd : d ∈ S then (hS d hd).2.choose_spec.choose else 0
    have hAX {d : R} (hd : d ∈ S) : NonDuoOn (A d) (X d) d := by
      simpa only [A, X, hd, ↓reduceDIte] using (hS d hd).2.choose_spec.choose_spec
    obtain ⟨a, ha⟩ := glue h S (fun d hd => (hS d hd).1) hpw A
    obtain ⟨x, hx⟩ := glue h S (fun d hd => (hS d hd).1) hpw X
    refine ⟨a, x, fun f hf hfe ⟨t, ht⟩ => ?_⟩
    refine hfe.symm.trans (hz f fun d hd => ?_)
    have hdc := (hS d hd).1
    refine hAX hd (f * d) (hf.mul hdc) (by rw [mul_assoc, hdc.mul_self]) ⟨t, ?_⟩
    have hax : (A d * X d - X d * t) * d = (a * x - x * t) * d := by
      rw [sub_mul, sub_mul, ← hdc.mid (A d) (X d), ← ha d hd, mul_assoc, hdc.comm (X d),
        ← hx d hd, ← hdc.comm x, ← mul_assoc, hdc.mid, ← hdc.mid (X d) t, ← hx d hd, hdc.mid]
    rw [hf.comm d, ← mul_assoc, hax, mul_assoc, hdc.comm f, ← mul_assoc, ht, zero_mul]
  obtain ⟨e, he, hPe, hemax⟩ := exists_largest h P hdown hjoin
  have h0 : 1 - e = 0 := by
    by_contra hn
    obtain ⟨d, a, x, hd, hd0, hde, hax⟩ := hbad _ he.one_sub hn
    have heq := hemax d hd ⟨a, x, hax⟩
    rw [mul_sub, mul_one, heq, sub_self] at hde
    exact hd0 hde.symm
  rwa [sub_eq_zero.mp h0 |>.symm] at hPe

private theorem eq_mul_iterate {a x j : R} (h : x = a * x * j) (k : ℕ) :
    x = a ^ k * x * j ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x = a * x * j := h
      _ = a * (a ^ k * x * j ^ k) * j := congrArg (fun z => a * z * j) ih
      _ = _ := by rw [pow_succ' a, pow_succ j]; noncomm_ring

theorem exists_full_radical_and_annL (h : Hyp0 R) {a x : R} (hax : NonDuoOn a x 1) :
    ∃ j ∈ Ring.jacobson R, FullModNil h j ∧ ∃ w ∈ annL (centralNil h), FullOn w 1 := by
  obtain ⟨e, he, ⟨r, hr⟩, ⟨j, hj⟩⟩ := compare h x (a * x)
  have he0 : e = 0 := hax e he (mul_one _) ⟨r, by
    rw [sub_mul, sub_eq_zero]
    have H := congrArg (· * e) hr
    rw [mul_assoc (a * x), he.mul_self] at H
    exact H⟩
  rw [he0, sub_zero, mul_one] at hj
  obtain ⟨d, hd, hdj, hjJ⟩ := isSemiregularRing_of_injective h.inj j
  have hdC := isCI_of_idem h hd
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hdj
  have hrd : ∃ b : R, j * b = d := by
    -- A left inverse of the d-component gives a right inverse after padding.
    let A := t * d + (1 - d)
    let B := j * d + (1 - d)
    have hAB : A * B = 1 := by
      dsimp [A, B]
      have hmain : t * d * (j * d) = d := by
        rw [← mul_assoc, mul_assoc t d j, hdC.comm j, ← mul_assoc, ht, mul_assoc, hdC.mul_self, hdC.mul_self]
      have hr : t * d * (1 - d) = 0 := by rw [mul_assoc, hdC.mul_one_sub, mul_zero]
      have hl : (1 - d) * (j * d) = 0 := by
        rw [← mul_assoc, hdC.one_sub.comm j, mul_assoc, hdC.one_sub.comm d, hdC.mul_one_sub, mul_zero]
      rw [add_mul, mul_add, mul_add, hmain, hr, hl, hdC.one_sub.mul_self, add_zero, zero_add, add_sub_cancel]
    obtain ⟨U, hU⟩ := T_215Aux.isUnit_of_mul_eq_one_of_abelian h.ab A B hAB
    have hBA : B * A = 1 := by
      rw [← hU] at hAB ⊢
      rw [U.eq_inv_of_mul_eq_one_left hAB, Units.inv_mul]
    have hBd : B * d = j * d := by
      dsimp [B]
      rw [add_mul, mul_assoc, hdC.mul_self, hdC.one_sub.comm d, hdC.mul_one_sub, add_zero]
    refine ⟨d * A, ?_⟩
    rw [← mul_assoc, ← hBd, mul_assoc, hdC.comm A, ← mul_assoc, hBA, one_mul]
  obtain ⟨b, hb⟩ := hrd
  have hd0 : d = 0 := hax d hdC (mul_one _) ⟨b, by
    rw [sub_mul, sub_eq_zero]
    symm
    calc
      x * b * d = (a * x * j) * b * d := congrArg (fun z => z * b * d) hj
      _ = a * x * d := by rw [mul_assoc (a * x) j b, hb, mul_assoc, hdC.mul_self]⟩
  have hjJ' : j ∈ Ring.jacobson R := by simpa only [hd0, sub_zero, mul_one] using hjJ
  have hjN : FullModNil h j := by
    intro f hf hfN
    by_contra hf0
    obtain ⟨g, hg, hg0, hgf, hn⟩ := (mem_centralNil.mp hfN) f hf hf0
    have hn' : IsNilpotent (j * g) := by rwa [mul_assoc, hf.comm g, hgf] at hn
    have hxi : x * g = a * (x * g) * (j * g) := by
      symm
      calc
        a * (x * g) * (j * g) = a * x * (g * j) * g := by noncomm_ring
        _ = a * x * j * g := by rw [hg.comm j, ← mul_assoc, mul_assoc (a * x * j), hg.mul_self]
        _ = x * g := congrArg (· * g) hj.symm
    obtain ⟨k, hk⟩ := hn'
    have hzero : x * g = 0 := by simpa only [hk, mul_zero] using eq_mul_iterate hxi k
    exact hg0 (hax g hg (mul_one _) ⟨0, by rw [mul_zero, sub_zero, mul_assoc, hzero, mul_zero]⟩)
  let N := centralNil h
  let K := annL N
  obtain ⟨f, hf, ⟨w, hwK, hw⟩, hvan⟩ := exists_maximal_product_support h K
    (annL_isCentralClosed N) id (fun _ _ _ => rfl)
  have hf1 : f = 1 := by
    have hz : x * (1 - f) = 0 := by
      obtain ⟨c, hc⟩ := exists_eq_mul_of_leftAnn_le h.inj (a := x * j) fun y hy => by
        have hyK : y * x ∈ K := mem_annL.mpr fun n hn => by
          obtain ⟨t, _, rfl⟩ := centralNil_divisible h hjN hn
          calc y * x * (j * t) = (y * (x * j)) * t := by noncomm_ring
            _ = 0 := by rw [hy, zero_mul]
        rw [← mul_assoc]
        exact hvan _ hyK
      have hc' : (x * (1 - f)) * (1 - j * c) = 0 := by
        rw [mul_sub, mul_one, sub_eq_zero]
        symm
        calc
          x * (1 - f) * (j * c) = (x * j * c) * (1 - f) := by
            rw [mul_assoc, hf.one_sub.comm (j * c)]; noncomm_ring
          _ = x * (1 - f) := by rw [← hc, mul_assoc, hf.one_sub.mul_self]
      exact (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right c hjJ')).mul_left_eq_zero.mp hc'
    have hf0 : 1 - f = 0 := hax (1 - f) hf.one_sub (mul_one _) ⟨0, by
      rw [mul_zero, sub_zero, mul_assoc, hz, mul_zero]⟩
    exact (sub_eq_zero.mp hf0).symm
  exact ⟨j, hjJ', hjN, w, hwK, hf1 ▸ hw⟩

/-- Replace the largest centrally nil part by its idempotent to make an
element regular modulo the centrally locally nil ideal. -/
theorem fullModNil_of_pad (h : Hyp0 R) {a e : R} (he : IsCI e)
    (hem : ∀ f, IsCI f → a * f ∈ centralNil h → f * e = f) :
    FullModNil h (a * (1 - e) + e) := by
  let b := a * (1 - e) + e
  change FullModNil h b
  intro d hd hbd
  have hed : e * d ∈ centralNil h := by
    have H := (centralNil h).mul_mem_right (b * d) e hbd
    have hbe : b * e = e := by
      dsimp [b]
      rw [add_mul, he.mul_self, mul_assoc, he.one_sub.comm e, he.mul_one_sub, mul_zero, zero_add]
    rwa [mul_assoc, hd.comm e, ← mul_assoc, hbe] at H
  have hed0 : e * d = 0 := by
    by_contra H
    exact centralNilMk_ne_zero_of_isCI h (he.mul hd) H ((centralNilMk_eq_zero h).mpr hed)
  have hd' : (1 - e) * d = d := by rw [sub_mul, one_mul, hed0, sub_zero]
  have had : a * d ∈ centralNil h := by
    have heq : b * d = a * d := by dsimp [b]; rw [add_mul, mul_assoc, hd', hed0, add_zero]
    rwa [← heq]
  have hh := hem d hd had
  rw [hd.comm e, hed0] at hh
  exact hh.symm

theorem annR_annL_eq_centralNil (h : Hyp0 R) {j : R} (hjJ : j ∈ Ring.jacobson R)
    (hjN : FullModNil h j) : annR (annL (centralNil h)) = centralNil h := by
  apply le_antisymm
  · intro a ha
    obtain ⟨e, he, hae, hem⟩ := exists_largest_centralNil h a
    let b := a * (1 - e) + e
    have hbfull : FullModNil h b := fullModNil_of_pad h he hem
    have hbj : FullModNil h (b * j) := by
      intro d hd hx
      exact hjN d hd ((fullModNil_mul_mem_iff h hbfull).mp
        (by rwa [← mul_assoc]))
    obtain ⟨c, hc⟩ := exists_eq_mul_of_leftAnn_le h.inj (a := b * j) (b := a * (1 - e)) fun z hz => by
      have hzL : z ∈ annL (centralNil h) := mem_annL.mpr fun n hn => by
        obtain ⟨t, _, rfl⟩ := centralNil_divisible h hbj hn
        rw [← mul_assoc, hz, zero_mul]
      rw [← mul_assoc, (mem_annR.mp ha) z hzL, zero_mul]
    have hbc : (a * (1 - e)) * (1 - j * c) = 0 := by
      have hh := congrArg (· * (1 - e)) hc
      have hh' : a * (1 - e) = (a * (1 - e)) * j * c := by
        rw [mul_assoc, he.one_sub.mul_self] at hh
        have hbe : b * (1 - e) = a * (1 - e) := by
          dsimp [b]
          rw [add_mul, mul_assoc, he.one_sub.mul_self, he.mul_one_sub, add_zero]
        calc
          a * (1 - e) = (b * j * c) * (1 - e) := hh
          _ = b * (1 - e) * j * c := by rw [mul_assoc (b * j), ← he.one_sub.comm c, ← mul_assoc, he.one_sub.mid b j]
          _ = _ := by rw [hbe]
      rw [mul_sub, mul_one, ← mul_assoc, ← hh', sub_self]
    have ha0 := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right c hjJ)).mul_left_eq_zero.mp hbc
    rw [he.split a, ha0, add_zero]
    exact hae
  · intro a ha
    exact mem_annR.mpr fun x hx => (mem_annL.mp hx) a ha

end GlobalObstruction

/-! ## The domain quotient and divisible annihilator layer at a Pierce stalk -/

section PierceNil

open FibredChain DistribSI AbelianSAMax DistribPiReg MulOpposite

variable {R : Type*} [Ring R]

abbrev Pierce (M : Ideal (Subring.center R)) := R ⧸ pierceIdeal M

abbrev pierceNil (h : Hyp0 R) (M : Ideal (Subring.center R)) : TwoSidedIdeal (Pierce M) :=
  pierceImage M (centralNil h)

abbrev PierceNilQuotient (h : Hyp0 R) (M : Ideal (Subring.center R)) :=
  Pierce M ⧸ (pierceNil h M).asIdeal

abbrev pierceNilMk (h : Hyp0 R) (M : Ideal (Subring.center R)) : R →+* PierceNilQuotient h M :=
  (Ideal.Quotient.mk (pierceNil h M).asIdeal).comp (pierceMk M)

theorem pierceNilMk_surj (h : Hyp0 R) (M : Ideal (Subring.center R)) :
    Function.Surjective (pierceNilMk h M) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

theorem pierceNilMk_eq_zero (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal) {x : R} :
    pierceNilMk h M x = 0 ↔
      ∃ e : R, IsCI e ∧ pierceMk M e = 1 ∧ x * e ∈ centralNil h := by
  change Ideal.Quotient.mk (pierceNil h M).asIdeal (pierceMk M x) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_pierceImage]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hz : pierceMk M (x - y) = 0 := by rw [map_sub, hyx, sub_self]
    obtain ⟨e, he, hem, heq⟩ := exists_of_mk_eq_zero hM hz
    refine ⟨e, ⟨he.map (Subring.center R).subtype,
      fun r => (Subring.mem_center_iff.mp e.property r).symm⟩,
      mk_eq_one_of_notMem hM.isPrime he hem, ?_⟩
    rw [sub_mul, sub_eq_zero] at heq
    rw [heq]
    exact (centralNil h).mul_mem_right _ _ hy
  · rintro ⟨e, _, he1, hxe⟩
    exact ⟨x * e, hxe, by rw [map_mul, he1, mul_one]⟩

theorem fullModNil_pad (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal) {x : R}
    (hx : pierceNilMk h M x ≠ 0) : ∃ a : R, FullModNil h a ∧ pierceMk M a = pierceMk M x := by
  obtain ⟨e, he, hae, hem⟩ := exists_largest_centralNil h x
  let a := x * (1 - e) + e
  have he0 : pierceMk M e = 0 := by
    rcases pierceMk_ci_zero_or_one hM he with hz | hz
    · exact hz
    · exact (hx ((pierceNilMk_eq_zero h hM).mpr ⟨e, he, hz, hae⟩)).elim
  exact ⟨a, fullModNil_of_pad h he hem, by
    dsimp [a]; rw [map_add, map_mul, map_sub, map_one, he0, sub_zero, mul_one, add_zero]⟩

theorem pierceNilQuotient_isDomain (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal) :
    IsDomain (PierceNilQuotient h M) := by
  have : Nontrivial (Pierce M) := McCoyPierce.nontrivial_stalk hM
  have h1 : (1 : PierceNilQuotient h M) ≠ 0 := by
    intro h0
    obtain ⟨e, he, hqe, heN⟩ := (pierceNilMk_eq_zero h hM).mp
      (show pierceNilMk h M 1 = 0 by rw [map_one, h0])
    rw [one_mul] at heN
    have he0 : e = 0 := by
      by_contra H
      exact centralNilMk_ne_zero_of_isCI h he H ((centralNilMk_eq_zero h).mpr heN)
    rw [he0, map_zero] at hqe
    exact zero_ne_one hqe
  have : Nontrivial (PierceNilQuotient h M) := ⟨1, 0, h1⟩
  have : NoZeroDivisors (PierceNilQuotient h M) := ⟨fun {a b} hab => by
    obtain ⟨x, rfl⟩ := pierceNilMk_surj h M a
    obtain ⟨y, rfl⟩ := pierceNilMk_surj h M b
    by_cases hy : pierceNilMk h M y = 0
    · exact Or.inr hy
    · left
      obtain ⟨z, hz, hyz⟩ := fullModNil_pad h hM hy
      have hyz' : pierceNilMk h M z = pierceNilMk h M y :=
        congrArg (Ideal.Quotient.mk (pierceNil h M).asIdeal) hyz
      obtain ⟨e, he, hqe, hxe⟩ := (pierceNilMk_eq_zero h hM (x := x * z)).mp (by rwa [map_mul, hyz'])
      refine (pierceNilMk_eq_zero h hM).mpr ⟨e, he, hqe, (fullModNil_swap_mul_mem_iff h hz).mp ?_⟩
      rwa [he.mid]⟩
  exact IsDomain.mk

theorem pierce_compare_right (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    (a b : Pierce M) : (∃ t, a = b * t) ∨ ∃ t, b = a * t := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨e, he, ⟨t, ht⟩, ⟨s, hs⟩⟩ := compare h x y
  rcases pierceMk_ci_zero_or_one hM he with hq | hq
  · refine Or.inl ⟨pierceMk M s, ?_⟩
    have := congrArg (pierceMk M) hs
    simpa only [map_mul, map_sub, map_one, hq, sub_zero, mul_one] using this
  · refine Or.inr ⟨pierceMk M t, ?_⟩
    have := congrArg (pierceMk M) ht
    simpa only [map_mul, hq, mul_one] using this

theorem chain_right_of_compare_right {S : Type*} [Ring S]
    (cmp : ∀ a b : S, (∃ t, a = b * t) ∨ ∃ t, b = a * t) : P_76.right S := by
  classical
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · right
    obtain ⟨a, haI, haJ⟩ : ∃ a : Sᵐᵒᵖ, a ∈ I ∧ a ∉ J := by
      simpa only [IsMemLE.le_iff_mem_imp_mem, not_forall, not_imp, exists_prop] using hIJ
    intro b hb
    rcases cmp a.unop b.unop with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact (haJ (unop_injective hc ▸ J.mul_mem_left (op c) hb)).elim
    · rw [show b = op c * a from unop_injective hc]
      exact I.mul_mem_left _ haI

theorem centralNil_annR_divisible (h : Hyp0 R) {a w : R} (ha : FullModNil h a)
    (hw : w ∈ annR (centralNil h)) : ∃ u ∈ annR (centralNil h), a * u = w := by
  obtain ⟨z, hz⟩ := exists_eq_mul_of_leftAnn_le h.inj (a := a) (b := w) fun x hx =>
    (mem_annR.mp hw) x ((fullModNil_swap_mul_mem_iff h ha).mp (hx.symm ▸ (centralNil h).zero_mem))
  obtain ⟨s, u, hsu, hs, hu⟩ := exists_add_of_inf_rightAnn h.inj (Ideal.span {a}) (centralNil h).asIdeal
    (x := z) (fun x hx => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hx.1
      rw [mul_assoc, ← hz]
      exact (mem_annR.mp hw) _ ((fullModNil_swap_mul_mem_iff h ha).mp (TwoSidedIdeal.mem_asIdeal.mp hx.2)))
  refine ⟨u, mem_annR.mpr fun n hn => hu n (TwoSidedIdeal.mem_asIdeal.mpr hn), ?_⟩
  rw [hz, hsu, mul_add, hs a (Ideal.mem_span_singleton_self a), zero_add]

theorem pierceNil_annR_divisible (h : Hyp0 R) {M : Ideal (Subring.center R)} (hM : M.IsMaximal)
    {a w : Pierce M} (ha : a ∉ pierceNil h M) (hw : w ∈ annR (pierceNil h M)) :
    ∃ z ∈ annR (pierceNil h M), a * z = w := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : pierceNilMk h M x ≠ 0 := by
    intro H
    exact ha (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp H))
  obtain ⟨b, hb, hbx⟩ := fullModNil_pad h hM hx
  rw [← pierceImage_annR h hM _ (centralNil_isCentralClosed h)] at hw ⊢
  obtain ⟨w', hw', rfl⟩ := (mem_pierceImage M _).mp hw
  obtain ⟨z, hz, hzw⟩ := centralNil_annR_divisible h hb hw'
  refine ⟨pierceMk M z, (mem_pierceImage M _).mpr ⟨z, hz, rfl⟩, ?_⟩
  rw [← hbx, ← map_mul, hzw]

end PierceNil

end DartLean.PIDistribSI
