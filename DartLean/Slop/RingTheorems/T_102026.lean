module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_111
public import DartLean.Slop.RingTheorems.T_469
public import DartLean.Slop.Regular.StablyFiniteLifting
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Right duo and left hereditary imply left quasi-duo -/

@[expose] public section

namespace DartLean

open MulOpposite
open scoped BigOperators

namespace DuoHereditary

variable {R : Type*} [Ring R]

private def bracket (a b : R) : R := a * b - b * a

private def cut (a b : R) (n : ℕ) : R := 1 - a * b * (1 + a ^ (n + 1))

private theorem commute_of_cut_zero [IsDedekindFiniteMonoid R] {a b : R} {n : ℕ}
    (h : cut a b n = 0) : Commute a b := by
  let c := 1 + a ^ (n + 1)
  have hc : Commute a c := (Commute.one_right a).add_right ((Commute.refl a).pow_right _)
  have habc : a * b * c = 1 := (sub_eq_zero.mp h).symm
  have hca : c * (a * b) = 1 := mul_eq_one_comm.mp (by simpa [mul_assoc] using habc)
  have hbac : (b * a) * c = 1 := by
    rw [mul_assoc, hc.eq, ← mul_assoc]
    exact mul_eq_one_comm.mp (by simpa only [mul_assoc] using habc)
  change a * b = b * a
  calc
    a * b = (a * b * c) * (a * b) := by rw [habc, one_mul]
    _ = (b * a * c) * (a * b) := by rw [habc, hbac]
    _ = b * a := by rw [mul_assoc (b * a), hca, mul_one]

private theorem powers_injective_of_bracket_eq_one {D : Type*} [DivisionRing D]
    {a t : D} (h : bracket a t = 1) (ha : a ≠ 0) : Function.Injective (fun n : ℕ => a ^ n) := by
  have comm : ∀ n : ℕ, bracket (a ^ (n + 1)) t = (n + 1 : ℕ) * a ^ n := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ' a (n + 1)]
      calc
        bracket (a * a ^ (n + 1)) t =
            a * bracket (a ^ (n + 1)) t + bracket a t * a ^ (n + 1) := by
          unfold bracket
          noncomm_ring
        _ = (↑(n + 1 + 1 : ℕ) : D) * a ^ (n + 1) := by
          rw [ih, h, one_mul, ← mul_assoc, (Nat.cast_commute (n + 1) a).eq.symm,
            mul_assoc, ← pow_succ']
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have noOrder : orderOf a = 0 := by
    by_contra hn
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change orderOf a = n + 1 at hn'
    have hz : (↑(orderOf a) : D) = 0 := by
      have he := comm n
      rw [← hn', pow_orderOf_eq_one, bracket, one_mul, mul_one, sub_self] at he
      exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ ha)
    obtain ⟨p, hp⟩ := CharP.exists D
    obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff D p _).mp hz
    rcases CharP.char_is_prime_or_zero D p with hprime | rfl
    · let : Fact p.Prime := ⟨hprime⟩
      have hz' : (a ^ k - 1) ^ p = 0 := by
        rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, ← pow_mul, mul_comm k p,
          ← hk, pow_orderOf_eq_one, sub_self]
      have hk' : a ^ k = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz')
      have hle : orderOf a ≤ k := Nat.le_of_dvd (by
        by_contra! hkn
        have : k = 0 := by omega
        simp [this, hn] at hk) (orderOf_dvd_iff_pow_eq_one.mpr hk')
      have hp' := hprime.two_le
      nlinarith
    · exact hn (by simpa using hk)
  have hu : orderOf (Units.mk0 a ha) = 0 :=
    (orderOf_units (y := Units.mk0 a ha)).symm.trans noOrder
  intro i j hij
  apply (pow_inj_iff_of_orderOf_eq_zero hu).mp
  apply Units.ext
  simpa using hij

private theorem cut_separates {D : Type*} [DivisionRing D] {a y : D}
    {i j : ℕ} (h : cut a (bracket a y) i = 0) (h' : cut a (bracket a y) j = 0) : i = j := by
  let b := bracket a y
  let c := 1 + a ^ (i + 1)
  have h₁ : a * b * c = 1 := (sub_eq_zero.mp h).symm
  have h₂ : a * b * (1 + a ^ (j + 1)) = 1 := (sub_eq_zero.mp h').symm
  have hab : a * b ≠ 0 := by
    intro hab
    rw [hab, zero_mul] at h₁
    exact zero_ne_one h₁
  have ha : a ≠ 0 := fun ha => hab (by rw [ha, zero_mul])
  have ht : bracket a (y * (a * c)) = 1 := by
    have hac : Commute a (a * c) :=
      (Commute.refl a).mul_right ((Commute.one_right a).add_right ((Commute.refl a).pow_right _))
    calc
      bracket a (y * (a * c)) = b * (a * c) := by
        change a * (y * (a * c)) - y * (a * c) * a = (a * y - y * a) * (a * c)
        rw [sub_mul, mul_assoc y, ← hac.eq]
        noncomm_ring
      _ = a * b * c := by rw [← mul_assoc, (commute_of_cut_zero h).eq]
      _ = 1 := h₁
  have hc := mul_left_cancel₀ hab (h₁.trans h₂.symm)
  exact Nat.succ.inj (powers_injective_of_bracket_eq_one ht ha (add_left_cancel hc))

private def rightSpan (x : R) : Ideal Rᵐᵒᵖ := Ideal.span {op x}

private theorem mem_rightSpan {x r : R} : op r ∈ rightSpan x ↔ ∃ z, x * z = r := by
  rw [rightSpan, Ideal.mem_span_singleton']
  exact ⟨fun ⟨z, hz⟩ => ⟨unop z, congrArg unop hz⟩, fun ⟨z, hz⟩ => ⟨op z, congrArg op hz⟩⟩

private def rightQuot (I : Ideal Rᵐᵒᵖ) [I.IsTwoSided] : R →+* (Rᵐᵒᵖ ⧸ I)ᵐᵒᵖ :=
  (RingHom.op (Ideal.Quotient.mk I)).comp (RingEquiv.opOp R).toRingHom

private theorem rightQuot_eq_zero {I : Ideal Rᵐᵒᵖ} [I.IsTwoSided] {x : R} :
    rightQuot I x = 0 ↔ op x ∈ I := by
  change op (Ideal.Quotient.mk I (op x)) = op 0 ↔ _
  rw [op_inj, Ideal.Quotient.eq_zero_iff_mem]

private theorem quotient_dedekindFinite (hduo : P_84.right R) (I : Ideal Rᵐᵒᵖ)
    [I.IsTwoSided] : IsDedekindFiniteMonoid (Rᵐᵒᵖ ⧸ I) := by
  have hd : P_84.left (Rᵐᵒᵖ ⧸ I) := fun J => by
    have := hduo (J.comap (Ideal.Quotient.mk I))
    rw [← Ideal.map_comap_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)) J]
    infer_instance
  exact T_469_of_left (T_111 hd)

private theorem map_cut {S : Type*} [Ring S] (f : R →+* S) (a b : R) (n : ℕ) :
    f (cut a b n) = cut (f a) (f b) n := by simp [cut]

private theorem map_bracket {S : Type*} [Ring S] (f : R →+* S) (a b : R) :
    f (bracket a b) = bracket (f a) (f b) := by simp [bracket]

private theorem bracket_mem_cut (hduo : P_84.right R) (a b : R) (n : ℕ) :
    op (bracket a b) ∈ rightSpan (cut a b n) := by
  let I := rightSpan (cut a b n)
  have := hduo I
  have := quotient_dedekindFinite hduo I
  have : IsDedekindFiniteMonoid (Rᵐᵒᵖ ⧸ I)ᵐᵒᵖ := by infer_instance
  have hzero : rightQuot I (cut a b n) = 0 := rightQuot_eq_zero.mpr
    (Ideal.mem_span_singleton_self _)
  rw [map_cut] at hzero
  apply (rightQuot_eq_zero (I := I)).mp
  rw [map_bracket, bracket, (commute_of_cut_zero hzero).eq, sub_self]

private theorem cuts_sup_eq_top (hduo : P_84.right R) (a y : R) {i j : ℕ} (hij : i ≠ j) :
    rightSpan (cut a (bracket a y) i) ⊔ rightSpan (cut a (bracket a y) j) = ⊤ := by
  by_contra h
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ h
  have := hduo I
  let := (isDivisionRing_quotient_of_isMaximal I hI).toDivisionRing
  let f := rightQuot I
  have hi : f (cut a (bracket a y) i) = 0 :=
    rightQuot_eq_zero.mpr (hle (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have hj : f (cut a (bracket a y) j) = 0 :=
    rightQuot_eq_zero.mpr (hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))
  simp only [map_cut, map_bracket] at hi hj
  exact hij (cut_separates hi hj)

private theorem mem_of_mul_mem_of_sup_eq_top (hduo : P_84.right R) {x z r : R}
    (htop : rightSpan x ⊔ rightSpan z = ⊤) (hr : op (x * r) ∈ rightSpan z) :
    op r ∈ rightSpan z := by
  let I := rightSpan z
  have := hduo I
  have := quotient_dedekindFinite hduo I
  have h1 : (1 : Rᵐᵒᵖ) ∈ rightSpan x ⊔ rightSpan z := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hu
  let f := Ideal.Quotient.mk I
  have hfx : f s * f (op x) = 1 := by
    have h := congrArg f huv
    rwa [← hs, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, map_one] at h
  have hfx' := mul_eq_one_comm.mp hfx
  have hz : f (op r) * f (op x) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  calc
    f (op r) = (f (op r) * f (op x)) * f s := by rw [mul_assoc, hfx', mul_one]
    _ = 0 := by rw [hz, zero_mul]

private theorem exists_chain (hduo : P_84.right R) (a y : R) :
    ∃ r : ℕ → R, r 0 = bracket a (bracket a y) ∧
      ∀ n, r n = cut a (bracket a y) n * r (n + 1) := by
  let h := cut a (bracket a y)
  let w := bracket a (bracket a y)
  have hstep (n : ℕ) (x : {x : R // ∀ j, n ≤ j → op x ∈ rightSpan (h j)}) :
      ∃ z : {z : R // ∀ j, n + 1 ≤ j → op z ∈ rightSpan (h j)}, x.val = h n * z.val := by
    obtain ⟨z, hz⟩ := mem_rightSpan.mp (x.property n le_rfl)
    refine ⟨⟨z, fun j hj => ?_⟩, hz.symm⟩
    exact mem_of_mul_mem_of_sup_eq_top hduo
      (cuts_sup_eq_top hduo a y (by omega : n ≠ j)) (hz ▸ x.property j (by omega))
  let r := Nat.rec (motive := fun n => {x : R // ∀ j, n ≤ j → op x ∈ rightSpan (h j)})
    ⟨w, fun j _ => bracket_mem_cut hduo a (bracket a y) j⟩
    (fun n x => (hstep n x).choose)
  exact ⟨fun n => (r n).val, rfl, fun n => (hstep n (r n)).choose_spec⟩

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Every scalar action on a simple left module over a right duo ring is zero or surjective. -/
private theorem action_surjective (hduo : P_84.right R) [IsSimpleModule R V] {a : R} {v : V}
    (hv : a • v ≠ 0) : Function.Surjective (fun z : V => a • z) := by
  intro z
  obtain ⟨r, hr : r • (a • v) = z⟩ := IsSimpleModule.toSpanSingleton_surjective (R := R) hv z
  have hm : op (r * a) ∈ rightSpan a :=
    (hduo (rightSpan a)).mul_mem_of_left (op r) (Ideal.mem_span_singleton_self _)
  obtain ⟨t, ht⟩ := mem_rightSpan.mp hm
  refine ⟨t • v, ?_⟩
  change a • (t • v) = z
  rw [← mul_smul, ht, mul_smul, hr]

private theorem action_of_brackets {a y : R} {v₀ v₁ v₂ : V} (ha₀ : a • v₀ = 0)
    (ha₁ : a • v₁ = v₀) (ha₂ : a • v₂ = v₁) (hy : y • v₀ = v₂) :
    bracket a (bracket a y) • v₀ = v₀ ∧ ∀ n : ℕ, cut a (bracket a y) n • v₀ = 0 := by
  have hb : bracket a y • v₀ = v₁ := by
    simp [bracket, sub_smul, mul_smul, hy, ha₂, ha₀]
  constructor
  · change (a * bracket a y - bracket a y * a) • v₀ = v₀
    simp [sub_smul, mul_smul, hb, ha₀, ha₁]
  · intro n
    have hpow : a ^ (n + 1) • v₀ = 0 := by rw [pow_succ, mul_smul, ha₀, smul_zero]
    simp [cut, sub_smul, add_smul, mul_smul, hpow, hb, ha₁]

private theorem principal_chain_monotone {r h : ℕ → R}
    (hr : ∀ n, r n = h n * r (n + 1)) :
    Monotone (fun n => Ideal.span ({r n} : Set R)) :=
  monotone_nat_of_le_succ fun n => (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton'.mpr ⟨h n, (hr n).symm⟩)

private theorem not_projective_chain [IsSimpleModule R V] (hduo : P_84.right R)
    {r h : ℕ → R} (hr : ∀ n, r n = h n * r (n + 1)) {v : V} (hv : v ≠ 0)
    (hstart : r 0 • v = v) (hkill : ∀ n, h n • v = 0) :
    ¬ Module.Projective R (⨆ n, Ideal.span ({r n} : Set R) : Ideal R) := by
  classical
  let L : ℕ → Ideal R := fun n => Ideal.span {r n}
  have hL : Monotone L := principal_chain_monotone hr
  let J := ⨆ n, L n
  let x (n : ℕ) : J := ⟨r n, Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _)⟩
  have hx (n : ℕ) : x n = h n • x (n + 1) := Subtype.ext (hr n)
  have hfactor (n : ℕ) : ∃ c : R, x 0 = c • x n := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c * h n, by rw [mul_smul, ← hx n, hc]⟩
  intro hprojective
  obtain ⟨s, hs⟩ := Module.projective_def.mp hprojective
  let F := (s (x 0)).support
  have hbound (j : J) : ∃ n, (j : R) ∈ L n :=
    (Submodule.mem_iSup_of_directed L hL.directed_le).mp j.property
  choose stage hstage using hbound
  let N := F.sup stage
  obtain ⟨c, hc⟩ := hfactor (N + 1)
  have hc' : r 0 = c * r (N + 1) := congrArg Subtype.val hc
  have hcnz : c • (r (N + 1) • v) ≠ 0 := by rwa [← mul_smul, ← hc', hstart]
  have hrnz : r (N + 1) • v ≠ 0 := fun hz => hcnz (by rw [hz, smul_zero])
  obtain ⟨u, hu : r (N + 1) • u = v⟩ := action_surjective hduo hrnz v
  have hru : r N • u = 0 := by rw [hr N, mul_smul, hu, hkill]
  have hterm (j : J) : (((s (x (N + 1))) j) * (j : R)) • u = 0 := by
    by_cases hj : j ∈ F
    · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hL (Finset.le_sup hj) (hstage j))
      rw [← hd, mul_smul, mul_smul, hru, smul_zero, smul_zero]
    · have hzero : (s (x 0)) j = 0 := Finsupp.notMem_support_iff.mp hj
      have he := congrArg (fun z : J => (s z) j) hc
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hzero] at he
      rw [mul_smul]
      by_contra hn
      obtain ⟨m, hm⟩ := action_surjective hduo hn (r (N + 1) • v)
      apply hcnz
      rw [← hm, ← mul_smul, ← he, zero_smul]
  have he := congrArg (fun z : J => (z : R) • u) (hs (x (N + 1)))
  change (↑(Finsupp.linearCombination R id (s (x (N + 1)))) : R) • u = r (N + 1) • u at he
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finset.sum_smul, hu,
    Finset.sum_eq_zero (fun j _ => ?_)] at he
  · exact hv he.symm
  · exact hterm j

private theorem principal_chain_strictMono [IsSimpleModule R V] (hduo : P_84.right R)
    {r h : ℕ → R} (hr : ∀ n, r n = h n * r (n + 1)) {v : V} (hv : v ≠ 0)
    (hstart : r 0 • v = v) (hkill : ∀ n, h n • v = 0) :
    StrictMono (fun n => Ideal.span ({r n} : Set R)) := by
  have hnz (n : ℕ) : r n • v ≠ 0 := by
    induction n with
    | zero => rwa [hstart]
    | succ n ih =>
      intro hz
      exact ih (by rw [hr n, mul_smul, hz, smul_zero])
  apply strictMono_nat_of_lt_succ
  intro n
  apply lt_of_le_not_ge (principal_chain_monotone hr (Nat.le_succ n))
  intro hle
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
  obtain ⟨u, hu : r (n + 1) • u = v⟩ := action_surjective hduo (hnz (n + 1)) v
  apply hv
  calc
    v = r (n + 1) • u := hu.symm
    _ = (c * r n) • u := congrArg (· • u) hc.symm
    _ = 0 := by rw [mul_smul, hr n, mul_smul, hu, hkill, smul_zero]

/-- A right duo ring that fails left quasi-duo has a strictly ascending sequence of principal
left ideals whose union is nonprojective. -/
theorem exists_strictMono_nonprojective_chain (hduo : P_84.right R) (hqd : ¬ P_96.left R) :
    ∃ r : ℕ → R, StrictMono (fun n => Ideal.span ({r n} : Set R)) ∧
      ¬ Module.Projective R (⨆ n, Ideal.span ({r n} : Set R) : Ideal R) := by
  change ¬ (∀ I : Ideal R, I.IsMaximal → ∀ a ∈ I, ∀ y : R, a * y ∈ I) at hqd
  push Not at hqd
  obtain ⟨I, hI, a, ha, y, hay⟩ := hqd
  let V := R ⧸ (I : Submodule R R)
  have : IsSimpleModule R V := isSimpleModule_iff_isCoatom.mpr hI.out
  let v : V := Submodule.Quotient.mk (1 : R)
  have hv : v ≠ 0 := by
    intro hv₀
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp hv₀))
  have ha₀ : a • v = 0 := by
    change a • (Submodule.Quotient.mk (1 : R) : V) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact ha
  have hn : a • (Submodule.Quotient.mk y : V) ≠ 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    exact fun hz => hay ((Submodule.Quotient.mk_eq_zero I).mp hz)
  have hsurj := action_surjective hduo hn
  obtain ⟨v₁, hv₁⟩ := hsurj v
  obtain ⟨v₂, hv₂⟩ := hsurj v₁
  obtain ⟨z, hz : z • v = v₂⟩ := IsSimpleModule.toSpanSingleton_surjective (R := R) hv v₂
  obtain ⟨hstart, hkill⟩ := action_of_brackets ha₀ hv₁ hv₂ hz
  obtain ⟨r, h0, hr⟩ := exists_chain hduo a z
  have hrv : r 0 • v = v := by rw [h0, hstart]
  exact ⟨r, principal_chain_strictMono hduo hr hv hrv hkill,
    not_projective_chain hduo hr hv hrv hkill⟩

/-- A right duo ring is left quasi-duo if unions of ascending sequences of principal left
ideals are projective. -/
theorem left_quasiDuo_of_projective_principal_chains (hduo : P_84.right R)
    (hprojective : ∀ r : ℕ → R, Monotone (fun n => Ideal.span ({r n} : Set R)) →
      Module.Projective R (⨆ n, Ideal.span ({r n} : Set R) : Ideal R)) :
    P_96.left R := by
  by_contra hqd
  obtain ⟨r, hmono, hnonprojective⟩ := exists_strictMono_nonprojective_chain hduo hqd
  exact hnonprojective (hprojective r hmono.monotone)

end DuoHereditary

/-- A right duo left hereditary ring is left quasi-duo. From a non-two-sided maximal left
ideal, the cuts give an ascending sequence of principal left ideals. Surjectivity of the
nonzero actions on the simple quotient lets a dual basis detect that its union is nonprojective. -/
@[dart_ring_theorem]
theorem T_102026 {R : Type*} [Ring R] : P_84.right R ∧ P_70.left R → P_96.left R :=
  fun ⟨hduo, hher⟩ =>
    DuoHereditary.left_quasiDuo_of_projective_principal_chains hduo (fun _ _ => hher _)

end DartLean
