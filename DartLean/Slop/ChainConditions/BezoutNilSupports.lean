module

public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.RingTheorems.T_100180
public import DartLean.Slop.RingTheorems.T_100432
public import DartLean.Slop.RingTheorems.T_276
public import DartLean.Slop.RingTheorems.T_43
public import DartLean.Slop.Annihilators.ReducedAnnihilator

@[expose] public section

/-! # Support ideals in Bézout rings with right ACCP

Pairwise comaximal support ideals with nonzero left annihilators contradict right ACCP
(`no_comaximal_supports`). Supports in a semiprime PI quotient (via Rowen's center theorem)
or in a reduced quotient (left annihilators of single elements) lift through a nilpotent
kernel, so such a quotient of a left Bézout ring with right ACCP is left Goldie
(`goldie_left_quotient_of_pi`, `goldie_left_quotient_of_reduced`).
-/
namespace DartLean.BezoutNilSupports

open MulOpposite

variable {R : Type*} [Ring R]

private theorem exists_split {I J : TwoSidedIdeal R} (h : I ⊔ J = ⊤) :
    ∃ a ∈ I, ∃ b ∈ J, a + b = (1 : R) :=
  TwoSidedIdeal.mem_sup.mp (h ▸ trivial)

private theorem exists_split_finset {ι : Type*} (A : ι → TwoSidedIdeal R) (j : ι)
    (s : Finset ι) (h : ∀ i ∈ s, A i ⊔ A j = ⊤) :
    ∃ a : R, (∀ i ∈ s, a ∈ A i) ∧ 1 - a ∈ A j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := exists_split (h i (Finset.mem_insert_self _ _))
    obtain ⟨c, hc, hcj⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    refine ⟨a * c, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (A k).mul_mem_right _ _ ha
      · exact (A k).mul_mem_left _ _ (hc k hk)
    · rw [show 1 - a * c = b + a * (1 - c) by
        linear_combination (norm := noncomm_ring) -hab]
      exact (A j).add_mem hb ((A j).mul_mem_left _ _ hcj)

/-- Pairwise comaximal ideals with nonzero left annihilators yield a strict right principal chain. -/
theorem no_comaximal_supports (hacc : P_88.right R) (A : ℕ → TwoSidedIdeal R)
    (hpair : Pairwise fun i j => A i ⊔ A j = ⊤)
    (hs : ∀ i, ∃ x : R, x ≠ 0 ∧ ∀ a ∈ A i, x * a = 0) : False := by
  classical
  choose x hx hkill using hs
  let a (n : ℕ) : R := ∑ i ∈ Finset.range n, x i
  let F (n : ℕ) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨Ideal.span {op (a n)}, ⟨op (a n), rfl⟩⟩
  have ha (n : ℕ) : a (n + 1) = a n + x n := Finset.sum_range_succ _ _
  have hlt (n : ℕ) : F n < F (n + 1) := by
    obtain ⟨e, he, hq⟩ := exists_split_finset A n (Finset.range n)
      (fun i hi => hpair (Nat.ne_of_lt (Finset.mem_range.mp hi)))
    have hekill : ∀ r : R, a n * (r * e) = 0 := by
      intro r
      simp only [a, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => hkill i _ ((A i).mul_mem_left _ _ (he i hi))
    have haq : a (n + 1) * (1 - e) = a n := by
      rw [ha, add_mul, hkill n _ hq, add_zero, mul_sub, mul_one,
        show a n * e = 0 by simpa only [one_mul] using hekill 1, sub_zero]
    apply lt_of_le_not_ge
    · change Ideal.span {op (a n)} ≤ Ideal.span {op (a (n + 1))}
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton'.mpr ⟨op (1 - e), by rw [← op_mul, haq]⟩))
    · intro h
      have hm : op (a (n + 1)) ∈ Ideal.span ({op (a n)} : Set Rᵐᵒᵖ) :=
        h (Ideal.mem_span_singleton_self _)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hm
      have hre : a (n + 1) = a n * r.unop := (congrArg unop hr).symm
      have hzero : (a (n + 1) - a n) * e = 0 := by
        rw [sub_mul, hre, mul_assoc, hekill,
          show a n * e = 0 by simpa only [one_mul] using hekill 1, sub_zero]
      rw [ha, add_sub_cancel_left] at hzero
      apply hx n
      calc
        x n = x n * (e + (1 - e)) := by rw [show e + (1 - e) = 1 by abel, mul_one]
        _ = 0 := by rw [mul_add, hzero, hkill n _ hq, add_zero]
  let : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition
    ⟨F, monotone_nat_of_le_succ (fun i => (hlt i).le)⟩
  have heq := hn (n + 1) (Nat.le_succ n)
  change F n = F (n + 1) at heq
  exact (hlt n).ne heq


theorem exists_left_gcd (hb : IsBezout R) (a b : R) :
    ∃ d p q s t : R, a = p * d ∧ b = q * d ∧ d = s * a + t * b := by
  let : IsBezout R := hb
  obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG
    (Ideal.span ({a, b} : Set R)) (Submodule.fg_span (Set.toFinite _))
  have ha : a ∈ Ideal.span ({d} : Set R) := by
    rw [show Ideal.span ({d} : Set R) = R ∙ d from rfl, ← hd]
    exact Ideal.subset_span (by simp)
  have hb' : b ∈ Ideal.span ({d} : Set R) := by
    rw [show Ideal.span ({d} : Set R) = R ∙ d from rfl, ← hd]
    exact Ideal.subset_span (by simp)
  have hd' : d ∈ Ideal.span ({a, b} : Set R) := by
    rw [hd]
    exact Submodule.mem_span_singleton_self d
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hb'
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hd'
  exact ⟨d, p, q, s, t, hp.symm, hq.symm, hst.symm⟩

variable {S : Type*} [Ring S]

/-- A support ideal with constant annihilator on positive powers has nonzero left annihilator
upstairs if the kernel of the quotient map is nilpotent. -/
theorem exists_nonzero_left_Ann (f : R →+* S) (N : Ideal R) [N.IsTwoSided]
    (hN : ∀ a : R, f a = 0 ↔ a ∈ N) (hnil : IsNilpotent N)
    (hb : IsBezout R) (x : R) (A : TwoSidedIdeal R)
    [IsDedekindFiniteMonoid (R ⧸ A.asIdeal)]
    (hleft : ∀ (k : ℕ), ∀ r : R, f r * f x ^ (k + 1) = 0 ↔ r ∈ A)
    (hright : ∀ a ∈ A, f x * f a = 0) (hx : ∀ k : ℕ, f x ^ (k + 1) ≠ 0) :
    ∃ z : R, z ≠ 0 ∧ ∀ a ∈ A, z * a = 0 := by
  by_contra! h
  have step (k : ℕ) {w : R} (hw : w * x ^ (k + 2) ≠ 0) :
      ∃ v ∈ N, (w * v) * x ^ (k + 1) ≠ 0 := by
    obtain ⟨a, ha, hwa⟩ : ∃ a ∈ A, (w * x ^ (k + 2)) * a ≠ 0 := by
      exact h _ hw
    have hxa : f (x ^ (k + 1) * a) = 0 := by
      rw [map_mul, map_pow, pow_succ, mul_assoc, hright a ha, mul_zero]
    obtain ⟨d, p, q, s, t, hp, hq, hd⟩ := exists_left_gcd hb (x ^ (k + 1)) (x ^ (k + 1) * a)
    have hfd : f d = f s * f x ^ (k + 1) := by
      rw [hd, map_add, map_mul, map_mul, hxa, mul_zero, add_zero, map_pow]
    have hps : p * s - 1 ∈ A := (hleft k _).mp (by
      have hh := congrArg f hp
      rw [map_pow, map_mul, hfd, ← mul_assoc] at hh
      rw [map_sub, map_mul, map_one, sub_mul, one_mul, ← hh, sub_self])
    have hqs : q * s ∈ A := (hleft k _).mp (by
      have hh := congrArg f hq
      rwa [hxa, map_mul, hfd, ← mul_assoc, ← map_mul, eq_comm] at hh)
    let g := Ideal.Quotient.mk A.asIdeal
    have hgps : g p * g s = 1 := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (show p * s - 1 ∈ A.asIdeal from hps)
      rw [map_sub, map_mul, map_one, sub_eq_zero] at hh
      exact hh
    have hgqs : g q * g s = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hqs
    have hqA : q ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change g q = 0
      calc
        g q = g q * (g s * g p) := by rw [mul_eq_one_symm hgps, mul_one]
        _ = 0 := by rw [← mul_assoc, hgqs, zero_mul])
    have hxq : x * q ∈ N := (hN _).mp (by rw [map_mul, hright q hqA])
    have hcon :
        (w * x ^ (k + 2)) * a =
          (w * (x * q * s)) * x ^ (k + 1) +
          ((w * (x * q * t)) * x ^ (k + 1)) * a := by
      calc
        _ = (w * (x * q)) * d := by
          rw [pow_succ']
          calc
            _ = (w * x) * (x ^ (k + 1) * a) := by noncomm_ring
            _ = _ := by rw [hq]; noncomm_ring
        _ = _ := by rw [hd]; noncomm_ring
    by_cases hz : (w * (x * q * s)) * x ^ (k + 1) = 0
    · refine ⟨x * q * t, N.mul_mem_right t hxq, fun hz' => hwa ?_⟩
      rw [hcon, hz, hz', zero_mul, add_zero]
    · exact ⟨x * q * s, N.mul_mem_right s hxq, hz⟩
  have aux (m k : ℕ) {w : R} (hw : w * x ^ (k + m + 1) ≠ 0) :
      ∃ v ∈ N ^ m, (w * v) * x ^ (k + 1) ≠ 0 := by
    induction m generalizing w with
    | zero => exact ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
        by simpa using hw⟩
    | succ m ih =>
      have hw' : w * x ^ (k + m + 2) ≠ 0 := by
        simpa only [show k + (m + 1) + 1 = k + m + 2 by omega] using hw
      obtain ⟨v, hv, hstep⟩ := step (k + m) hw'
      obtain ⟨z, hz, hneq⟩ := ih hstep
      exact ⟨v * z, by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hv hz,
        by simpa only [← mul_assoc] using hneq⟩
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨v, hv, hneq⟩ := aux m 0 (w := 1) (by
    simp only [Nat.zero_add, one_mul]
    intro hx0
    exact hx m (by rw [← map_pow, hx0, map_zero]))
  have hv0 : v = 0 := by simpa only [hm, Ideal.zero_eq_bot, Submodule.mem_bot] using hv
  exact hneq (by rw [hv0, mul_zero, zero_mul])


/-- Bézout separation makes the annihilators of disjoint cyclic supports comaximal. -/
theorem sup_eq_top_of_disjoint (f : R →+* S) (hb : IsBezout R)
    {x y : R} {A B : TwoSidedIdeal R}
    [IsDedekindFiniteMonoid (R ⧸ B.asIdeal)]
    (hx : ∀ r : R, f r * f x = 0 ↔ r ∈ A)
    (hy : ∀ r : R, f r * f y = 0 ↔ r ∈ B)
    (hsep : ∀ r s : R, f r * f x = f s * f y → f r * f x = 0) : A ⊔ B = ⊤ := by
  obtain ⟨d, p, q, s, t, hp, hq, hd⟩ := exists_left_gcd hb x y
  have hfd : f d = f s * f x + f t * f y := by simpa using congrArg f hd
  have hp' : f x = f p * f s * f x + f p * f t * f y := by
    have hh := congrArg f hp
    rwa [map_mul, hfd, mul_add, ← mul_assoc, ← mul_assoc] at hh
  have hq' : f y = f q * f s * f x + f q * f t * f y := by
    have hh := congrArg f hq
    rwa [map_mul, hfd, mul_add, ← mul_assoc, ← mul_assoc] at hh
  have hps : p * s - 1 ∈ A := (hx _).mp (hsep _ (-(p * t)) (by
    simp only [map_sub, map_mul, map_one, sub_mul, one_mul, map_neg, neg_mul]
    linear_combination (norm := abel) -hp'))
  have hqs : f q * f s * f x = 0 := by
    have hh := hsep (q * s) (1 - q * t) (by
      simp only [map_sub, map_mul, map_one, sub_mul, one_mul]
      linear_combination (norm := abel) -hq')
    simpa only [map_mul] using hh
  have hqt : q * t - 1 ∈ B := (hy _).mp (by
    simp only [map_sub, map_mul, map_one, sub_mul, one_mul]
    linear_combination (norm := abel) -hqs - hq')
  have hpt : p * t ∈ B := (hy _).mp (by
    have hz := (hx _).mpr hps
    simp only [map_sub, map_mul, map_one, sub_mul, one_mul] at hz ⊢
    linear_combination (norm := abel) -hp' - hz)
  have ht : t * q - 1 ∈ B := by
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (show q * t - 1 ∈ B.asIdeal from hqt)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hh
    change t * q - 1 ∈ B.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero]
    exact mul_eq_one_symm hh
  have hpB : p ∈ B := by
    rw [show p = (p * t) * q - p * (t * q - 1) by noncomm_ring]
    exact B.sub_mem (B.mul_mem_right _ _ hpt) (B.mul_mem_left _ _ ht)
  have hone : (1 : R) ∈ A ⊔ B := TwoSidedIdeal.mem_sup.mpr
    ⟨-(p * s - 1), A.neg_mem hps, p * s, B.mul_mem_right _ _ hpB, by abel⟩
  apply top_unique
  intro r _
  simpa only [mul_one] using (A ⊔ B).mul_mem_left r 1 hone


open PIRules in
/-- A strict chain of annihilator ideals yields nonzero pairwise annihilating ideals. -/
theorem exists_orthogonal_ideals {S : Type*} [Ring S] (hS : P_11 S) (hacc : ¬ AccAnn S) :
    ∃ I : ℕ → TwoSidedIdeal S, (∀ i, I i ≠ ⊥) ∧
      ∀ i j, i ≠ j → I i ≤ ann (I j) := by
  classical
  have hh : ¬ WellFounded (α := {A : TwoSidedIdeal S // IsAnnIdeal A}) (· > ·) :=
    fun hw => hacc hw
  rw [wellFounded_iff_isEmpty_descending_chain] at hh
  obtain ⟨⟨F, hF⟩⟩ := not_isEmpty_iff.mp hh
  let I (i : ℕ) := (F (i + 1)).val ⊓ ann (F i).val
  have hmono : Monotone F := monotone_nat_of_le_succ fun i => (hF i).le
  refine ⟨I, ?_, ?_⟩
  · intro i heq
    have hex : ¬ (F (i + 1)).val ≤ (F i).val := fun he => (hF i).not_ge he
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ (F (i + 1)).val, b ∉ (F i).val := by
      by_contra! hh
      exact hex (fun b hb => hh b hb)
    have hb'' : b ∉ ann (ann (F i).val) := by rwa [(F i).property.ann_ann hS]
    rw [mem_ann] at hb''
    push Not at hb''
    obtain ⟨c, hc, hbc⟩ := hb''
    have hin : b * c ∈ I i := (TwoSidedIdeal.mem_inf _).mpr
      ⟨(F (i + 1)).val.mul_mem_right _ _ hb, (ann (F i).val).mul_mem_left _ _ hc⟩
    exact hbc (by rw [heq] at hin; exact (TwoSidedIdeal.mem_bot S).mp hin)
  · intro i j hij x hx
    by_cases h : i < j
    · have hxi : x ∈ (F j).val :=
        hmono (Nat.succ_le_of_lt h) ((TwoSidedIdeal.mem_inf _).mp hx).1
      exact mem_ann.mpr fun y hy =>
        (mem_ann_iff' hS).mp (((TwoSidedIdeal.mem_inf _).mp hy).2) x hxi
    · have hj : j < i := lt_of_le_of_ne (le_of_not_gt h) hij.symm
      exact mem_ann.mpr fun y hy =>
        mem_ann.mp (((TwoSidedIdeal.mem_inf _).mp hx).2) y
          (hmono (Nat.succ_le_of_lt hj) ((TwoSidedIdeal.mem_inf _).mp hy).1)

/-- If every nonzero ideal in the semiprime quotient has an element whose support separates from
orthogonal ideals and lifts across the nilpotent kernel, the quotient has ACC on annihilator ideals. -/
theorem accAnn_of_lift_supports (f : R →+* S) (hf : Function.Surjective f)
    (N : Ideal R) [N.IsTwoSided] (hN : ∀ a : R, f a = 0 ↔ a ∈ N) (hnil : IsNilpotent N)
    (hb : IsBezout R) (hacc : P_88.right R) (hS : P_11 S)
    (hchoose : ∀ I : TwoSidedIdeal S, I ≠ ⊥ → ∃ z ∈ I, z ≠ 0 ∧
      ∃ B : TwoSidedIdeal S, (∀ k : ℕ, ∀ r : S, r * z ^ (k + 1) = 0 ↔ r ∈ B) ∧
        (∀ b ∈ B, z * b = 0) ∧ (∀ k : ℕ, z ^ (k + 1) ≠ 0) ∧
        IsDedekindFiniteMonoid (R ⧸ (TwoSidedIdeal.comap f B).asIdeal) ∧
        (∀ (J : TwoSidedIdeal S), J ≤ PIRules.ann I →
          ∀ y ∈ J, ∀ r s : S, r * z = s * y → r * z = 0)) :
    PIRules.AccAnn S := by
  classical
  by_contra hnacc
  obtain ⟨I, hI, horth⟩ := exists_orthogonal_ideals hS hnacc
  choose z hzI hz0 B hleft hright hpow hdf hsep using fun i => hchoose (I i) (hI i)
  choose x hx using fun i => hf (z i)
  let A (i : ℕ) : TwoSidedIdeal R := TwoSidedIdeal.comap f (B i)
  have hL (i k : ℕ) (r : R) : f r * f (x i) ^ (k + 1) = 0 ↔ r ∈ A i := by
    rw [hx i]
    exact (hleft i k (f r)).trans (TwoSidedIdeal.mem_comap (f := f)).symm
  apply no_comaximal_supports hacc A
  · intro i j hij
    let : IsDedekindFiniteMonoid (R ⧸ (A j).asIdeal) := hdf j
    apply sup_eq_top_of_disjoint f hb (x := x i) (y := x j)
    · simpa only [zero_add, pow_one] using hL i 0
    · simpa only [zero_add, pow_one] using hL j 0
    · intro r s
      rw [hx i, hx j]
      exact hsep i (I j) (horth j i hij.symm) (z j) (hzI j) (f r) (f s)
  · intro i
    let : IsDedekindFiniteMonoid (R ⧸ (A i).asIdeal) := hdf i
    exact exists_nonzero_left_Ann f N hN hnil hb (x i) (A i) (hL i)
      (fun a ha => by rw [hx i]; exact hright i (f a) ((TwoSidedIdeal.mem_comap (f := f)).mp ha))
      (fun k => by rw [hx i]; exact hpow i k)


private theorem support_once_of_sq (hS : P_11 S) (z : S)
    (hz : ∀ r : S, r * z = z * r) {a : S} (ha : a * z ^ 2 = 0) : a * z = 0 := by
  apply hS
  intro r
  calc
    (a * z) * r * (a * z) = a * (z * (r * a)) * z := by noncomm_ring
    _ = a * (r * a) * (z * z) := by rw [← hz]; noncomm_ring
    _ = 0 := by
      rw [show (a * (r * a)) * (z * z) = (a * r) * (a * z ^ 2) by
        rw [pow_two]; noncomm_ring, ha, mul_zero]

/-- Over a semiprime PI quotient, central elements give all the required supports. -/
theorem goldie_left_quotient_of_pi (f : R →+* S) (hf : Function.Surjective f)
    (N : Ideal R) [N.IsTwoSided] (hN : ∀ a : R, f a = 0 ↔ a ∈ N) (hnil : IsNilpotent N)
    (hb : IsBezout R) (hacc : P_88.right R) (hS : P_11 S) (hpi : P_51 R) :
    P_86.left S := by
  have hpiS := P_51_of_surjective f hf hpi
  refine (goldie_ore_of_accAnn hpiS hS
    (accAnn_of_lift_supports f hf N hN hnil hb hacc hS ?_)).1.1
  intro I hI
  obtain ⟨z, hzI, hz0, hzC⟩ := PIRowen.exists_mem_center hS hpiS hI
  have hz : ∀ r : S, r * z = z * r := Subring.mem_center_iff.mp hzC
  let B : TwoSidedIdeal S := TwoSidedIdeal.mk' {r | r * z = 0}
    (zero_mul _) (fun {a b} ha hb => by
      change a * z = 0 at ha
      change b * z = 0 at hb
      change (a + b) * z = 0
      rw [add_mul, ha, hb, add_zero])
    (fun {a} ha => by
      change a * z = 0 at ha
      change (-a) * z = 0
      rw [neg_mul, ha, neg_zero])
    (fun {s a} ha => by
      change a * z = 0 at ha
      change (s * a) * z = 0
      rw [mul_assoc, ha, mul_zero])
    (fun {a s} ha => by
      change a * z = 0 at ha
      change (a * s) * z = 0
      rw [mul_assoc, hz s, ← mul_assoc, ha, zero_mul])
  have hB (r : S) : r ∈ B ↔ r * z = 0 :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hleft (k : ℕ) (r : S) : r * z ^ (k + 1) = 0 ↔ r ∈ B := by
    constructor
    · induction k with
      | zero => simpa only [zero_add, pow_one] using (hB r).mpr
      | succ k ih =>
        intro h
        apply ih
        have hsq := support_once_of_sq hS z hz (a := r * z ^ k)
          (by rw [mul_assoc, ← pow_add]; exact h)
        simpa only [mul_assoc, ← pow_succ] using hsq
    · intro hr
      rw [pow_succ', ← mul_assoc, (hB r).mp hr, zero_mul]
  refine ⟨z, hzI, hz0, B, hleft, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    rw [← hz, (hB b).mp hb']
  · intro k hk
    have hh := (hleft k 1).mp (by rwa [one_mul])
    exact hz0 (by simpa only [one_mul] using (hB 1).mp hh)
  · have hh := T_100180 (P_51_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hpi :
      P_51 (R ⧸ (TwoSidedIdeal.comap f B).asIdeal))
    let : IsStablyFiniteRing (R ⧸ (TwoSidedIdeal.comap f B).asIdeal) := hh
    infer_instance
  · intro J hJ y hy r s heq
    apply hS
    intro w
    have hsy : s * y ∈ J := J.mul_mem_left _ _ hy
    have hwz : w * (r * z) ∈ I := I.mul_mem_left _ _ (I.mul_mem_left _ _ hzI)
    rw [mul_assoc]
    have hrz : r * z ∈ J := heq ▸ hsy
    exact PIRules.mem_ann.mp (hJ hrz) _ hwz

end DartLean.BezoutNilSupports

/-! ## Lifting supports from a reduced quotient -/

namespace DartLean.BezoutNilSupports

variable {R S : Type*} [Ring R] [Ring S] [IsReduced S]

/-- In a reduced ring the left annihilator of an element is a two-sided ideal. -/
def reducedSupport (z : S) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {r | r * z = 0}
    (zero_mul _) (fun {a b} ha hb => by
      change a * z = 0 at ha
      change b * z = 0 at hb
      change (a + b) * z = 0
      rw [add_mul, ha, hb, add_zero])
    (fun {a} ha => by
      change a * z = 0 at ha
      change (-a) * z = 0
      rw [neg_mul, ha, neg_zero])
    (fun {s a} ha => by
      change a * z = 0 at ha
      change (s * a) * z = 0
      rw [mul_assoc, ha, mul_zero])
    (fun {a s} ha => DistributiveNoetherianDuo.mul_mul_eq_zero ha s)

theorem mem_reducedSupport (z r : S) : r ∈ reducedSupport z ↔ r * z = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

private theorem eq_zero_mul_of_pow (z a : S) {k : ℕ} (hk : k ≠ 0)
    (h : a * z ^ k = 0) : a * z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero => simpa only [zero_add, pow_one] using h
  | succ k ih =>
    apply ih (Nat.succ_ne_zero k)
    have hsq := T_276Aux.T_276_mul_eq_zero_of_mul_sq_eq_zero (a := z) (x := a * z ^ k)
      (by rw [mul_assoc, ← pow_add]; exact h)
    simpa only [mul_assoc, ← pow_succ] using hsq

private theorem isReduced_supportQuot (f : R →+* S) (z : S) :
    IsReduced (R ⧸ (TwoSidedIdeal.comap f (reducedSupport z)).asIdeal) := by
  refine ⟨fun a ⟨k, hk⟩ => ?_⟩
  let A := TwoSidedIdeal.comap f (reducedSupport z)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hmem : f (x ^ k) ∈ reducedSupport z :=
    (TwoSidedIdeal.mem_comap (f := f)).mp (show x ^ k ∈ A from hk)
  rw [mem_reducedSupport, map_pow] at hmem
  change x ∈ A
  apply (TwoSidedIdeal.mem_comap (f := f)).mpr
  rw [mem_reducedSupport]
  by_cases h0 : k = 0
  · rw [h0, pow_zero, one_mul] at hmem
    rw [hmem, mul_zero]
  · exact ReducedAnn.mul_eq_zero_symm
      (eq_zero_mul_of_pow (f x) z h0 (ReducedAnn.mul_eq_zero_symm hmem))

private theorem isDedekindFiniteMonoid_of_isReduced (A : Type*) [Ring A] [IsReduced A] :
    IsDedekindFiniteMonoid A := by
  constructor
  intro a b hab
  have hh : a * (1 - b * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  have h' := ReducedAnn.mul_eq_zero_symm hh
  have hh' : (1 - b * a) * (a * b) = 0 := by rw [← mul_assoc, h', zero_mul]
  rwa [hab, mul_one, sub_eq_zero, eq_comm] at hh'

/-- In a reduced quotient an independent family of left ideals would give infinitely many
comaximal supports upstairs. Hence the reduced quotient is left Goldie. -/
theorem goldie_left_quotient_of_reduced (f : R →+* S) (hf : Function.Surjective f)
    (N : Ideal R) [N.IsTwoSided] (hN : ∀ a : R, f a = 0 ↔ a ∈ N) (hnil : IsNilpotent N)
    (hb : IsBezout R) (hacc : P_88.right R) : P_86.left S := by
  refine T_100046_mirror ⟨?_, (T_43 (show P_10 S from (inferInstance : IsReduced S))).1⟩
  rintro ⟨I, hI, hind⟩
  choose z hzI hz0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hI i)
  choose x hx using fun i => hf (z i)
  let A (i : ℕ) := TwoSidedIdeal.comap f (reducedSupport (z i))
  have hleft (i k : ℕ) (r : R) : f r * f (x i) ^ (k + 1) = 0 ↔ r ∈ A i := by
    rw [hx i]
    change _ ↔ r ∈ TwoSidedIdeal.comap f (reducedSupport (z i))
    rw [TwoSidedIdeal.mem_comap, mem_reducedSupport]
    exact ⟨eq_zero_mul_of_pow _ _ (Nat.succ_ne_zero _),
      fun h => by rw [pow_succ', ← mul_assoc, h, zero_mul]⟩
  have hdf (i : ℕ) : IsDedekindFiniteMonoid (R ⧸ (A i).asIdeal) := by
    let : IsReduced (R ⧸ (A i).asIdeal) := isReduced_supportQuot f (z i)
    exact isDedekindFiniteMonoid_of_isReduced _
  apply no_comaximal_supports hacc A
  · intro i j hij
    let : IsDedekindFiniteMonoid (R ⧸ (A j).asIdeal) := hdf j
    apply sup_eq_top_of_disjoint f hb (x := x i) (y := x j)
    · simpa only [zero_add, pow_one] using hleft i 0
    · simpa only [zero_add, pow_one] using hleft j 0
    · intro r s
      rw [hx i, hx j]
      intro h
      have hdis : Disjoint (I i) (I j) :=
        (hind i).mono_right (le_iSup_of_le j (le_iSup (fun _ : j ≠ i => I j) (Ne.symm hij)))
      exact Submodule.disjoint_def.mp hdis _ ((I i).smul_mem (f r) (hzI i))
        (h.symm ▸ (I j).smul_mem (f s) (hzI j))
  · intro i
    let : IsDedekindFiniteMonoid (R ⧸ (A i).asIdeal) := hdf i
    refine exists_nonzero_left_Ann f N hN hnil hb (x i) (A i) (hleft i) ?_ ?_
    · intro a ha
      rw [hx i]
      apply ReducedAnn.mul_eq_zero_symm
      exact (mem_reducedSupport _ _).mp ((TwoSidedIdeal.mem_comap (f := f)).mp ha)
    · intro k hk
      apply hz0 i
      exact IsReduced.eq_zero _ ⟨k + 1, hx i ▸ hk⟩

end DartLean.BezoutNilSupports
