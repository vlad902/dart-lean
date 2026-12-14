module

public import DartLean.Slop.Completion.LinearCompactCyclic
public import DartLean.Slop.Completion.LinearCompactExtension
public import DartLean.Slop.Completion.LinearCompactSemiNoetherian
public import DartLean.Slop.Duo.IdealSectionRanks
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Modules.SemisimpleSectionRanks
public import DartLean.Slop.RingTheorems.T_102199.DenominatorCore
public import Mathlib.Order.TeichmullerTukey

@[expose] public section

/-! # Products, ranks, and compactness in the core quotient -/

/-! ## Closed ideal products in the core quotient -/

namespace DartLean.T102199.AnnihilatorTransport

universe u

variable {R : Type u} [Ring R]
variable {hl : P_84.left R} {hr : P_84.right R} {hi : P_80.left R} {hd : P_91.left R}
variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))

local notation "U" => supportCore hl a
local notation "V" => leftAnnihilator (supportCore hl a : Set R)
local notation "P" => ⨅ i : Fin a.indexCount, a.P i
local notation "L" => R ⧸ V
local notation "q" => Ideal.Quotient.mk V
local notation "B" => quotientCore a
local notation "Q" => quotientSupport a

variable
  (ht : ∀ n : ℕ, ∀ I : Ideal R,
    doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
  {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)
  {h : R} (hh : h ∈ commutatorIdeal R) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)

local notation "A" => quotientSupportTorsion (hr := hr) (hi := hi) (hd := hd) a

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_mul_saturated (J : Ideal L) {s x : L}
    (hs : ∀ i, s ∉ Q i) (hx : s * x ∈ B * J) : x ∈ B * J := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have he (i) := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i s
  have hso (i) := (he i).not.mp (hs i)
  have ex (z : L) (hz : z ∈ B * J) : ∃ t ∈ B * J, q s * t = z := by
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb j hj
      obtain ⟨b', hb', heq⟩ := quotientCore_divide_left (hr := hr) (hi := hi) a hb hso
      exact ⟨b' * j, Ideal.mul_mem_mul hb' hj, by rw [← mul_assoc, heq]⟩
    · rintro z w ⟨z', hz', hze⟩ ⟨w', hw', hwe⟩
      exact ⟨z' + w', add_mem hz' hw', by rw [mul_add, hze, hwe]⟩
  obtain ⟨y, hy, heq⟩ := ex _ hx
  have hz : q s * (x - y) = 0 := by rw [mul_sub, heq, sub_self]
  exact (sub_eq_zero.mp (quotient_left_regular (hr := hr) (hi := hi) (hd := hd)
    a ht hν hh ho hh' hso _ hz)).symm ▸ hy

/-- Comparison of principal ideals after allowing a coefficient outside one support. -/
def supportLE (i : Fin a.indexCount) (x y : L) : Prop :=
  ∃ t ∉ Q i, t * x ∈ Ideal.span {y}

include hr hi hd hh hh' in
theorem supportLE_total (i : Fin a.indexCount) (x y : L) :
    supportLE a i x y ∨ supportLE a i y x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs, t, ht, he⟩ := Submodule.mem_sup.mp (commutatorIdeal_le_sup_colon hl hr x y hh)
  have havo := hh' i
  rw [← he] at havo
  have mk (z) := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i z
  have image {b z : R} (hz : z ∈ Ideal.span {b}) : q z ∈ Ideal.span {q b} := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul]
    exact (Ideal.span {q b}).mul_mem_left _ (Ideal.mem_span_singleton_self _)
  by_cases hsi : s ∈ a.P i
  · exact Or.inr ⟨q t, (mk t).not.mpr (fun hm => havo (add_mem hsi hm)), by
      rw [← map_mul]; exact image (Submodule.mem_colon_singleton.mp ht)⟩
  · exact Or.inl ⟨q s, (mk s).not.mpr hsi, by rw [← map_mul]; exact image (Submodule.mem_colon_singleton.mp hs)⟩

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_closed_separator (J : Ideal L) {x : L} (hx : x ∉ B * J) :
    ∃ (d : L), B * J ≤ leftMulPreimage (quotientDuo a) (B * Ideal.span {x}) d ∧
      x ∉ leftMulPreimage (quotientDuo a) (B * Ideal.span {x}) d := by
  -- The left coefficient ideal uses right multiplication by x.
  let K := (B * J).colon ({x} : Set L)
  have hK (z : L) : z ∈ K ↔ z * x ∈ B * J := Submodule.mem_colon_singleton
  have hsome : ∃ i, K ≤ Q i := by
    by_contra! hnone
    obtain ⟨s, hs, hm⟩ := adjust_quotient_denominator (hr := hr) (hi := hi) (hd := hd)
      a (I := K) (s := 0) fun i _ => hnone i
    rw [sub_zero] at hm
    exact hx (quotientCore_mul_saturated (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' J hs ((hK s).mp hm))
  obtain ⟨i, hiK⟩ := hsome
  obtain ⟨d, hdi, hsep⟩ := exists_support_separator (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' i
  have hB (j) : B ≤ Q j := by
    rw [quotientSupport_split (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' j]
    exact le_sup_left
  have hmove (y : L) (hy : y ∈ J) : supportLE a i y x := by
    by_contra hdeny
    obtain ⟨b, hb, hbx⟩ := (supportLE_total (hr := hr) (hi := hi) (hd := hd) a hh hh' i x y).resolve_right hdeny
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hbx
    have hci : c ∈ Q i := by
      by_contra hc'
      exact hdeny ⟨c, hc', hc ▸ (Ideal.span {x}).mul_mem_left _ (Ideal.mem_span_singleton_self _)⟩
    rw [quotientSupport_split (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' i] at hci
    obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hci
    have hdc : d * (w + t) ∈ B := by
      rw [mul_add, support_separator_mul_zero (hr := hr) (hi := hi) (hd := hd) a hsep ht, add_zero]
      exact (B).mul_mem_left _ hw
    have hdb : (d * b) * x ∈ B * J := by
      rw [mul_assoc, ← hc, ← mul_assoc]
      exact Ideal.mul_mem_mul hdc hy
    exact (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a i _ _ (hiK ((hK _).mpr hdb))).elim hdi hb
  refine ⟨d, ?_, ?_⟩
  · intro z hz
    change d * z ∈ B * Ideal.span {x}
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro b hb y hy
      obtain ⟨t, hti, hty⟩ := hmove y hy
      obtain ⟨s, hs, hst⟩ := adjust_quotient_denominator (hr := hr) (hi := hi) (hd := hd) a
        (I := A i) (s := t) fun j htj =>
          quotientSupportTorsion_incomparable (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'
            i j (fun he => hti (he ▸ htj))
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hso (j) := (mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a j s).not.mp (hs j)
      obtain ⟨b', hb', hbs⟩ := quotientCore_divide_right (hr := hr) (hi := hi) (hd := hd)
        a ht hν hh ho hh' ((B).mul_mem_left d hb) hso
      have hbsep (j) (hji : j ≠ i) : b' ∈ A j := by
        let _ := quotientDuo a (A j)
        have hm : b' * q s ∈ A j := hbs.symm ▸ (A j).mul_mem_right b (hsep j hji)
        obtain ⟨v, hvo, hv⟩ := hm
        exact ⟨q s * v, fun he => (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd)
          a j _ _ he).elim (hs j) hvo, by rw [← mul_assoc, hv]⟩
      have heq : b' * q s = b' * t := by
        apply sub_eq_zero.mp
        rw [← mul_sub]
        exact support_separator_mul_zero (hr := hr) (hi := hi) (hd := hd) a hbsep hst
      rw [← mul_assoc, ← hbs, heq, mul_assoc]
      exact Ideal.mul_mem_mul hb' hty
    · intro z w hz hw
      rw [mul_add]
      exact add_mem hz hw
  · intro hx'
    let _ := quotientDuo a B
    obtain ⟨b, hb, he⟩ := Ideal.mem_mul_span_singleton.mp hx'
    have hz : (d - b) * x ∈ B * J := by rw [sub_mul, he, sub_self]; exact zero_mem _
    exact hdi (by simpa using (Q i).add_mem (hiK ((hK _).mpr hz)) (hB i hb))

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_mul_span_closed (hV : IsClosedIdeal V) (x : L) :
    IsClosedIdeal (Ideal.comap q (B * Ideal.span {x})) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : Ideal.comap q (B * Ideal.span {q x}) = Ideal.span {x} * (Ideal.comap q B) ⊔ V := by
    ext z
    constructor
    · intro hz
      change q z ∈ B * Ideal.span {q x} at hz
      rw [← quotientCore_commute (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'] at hz
      have ex (w : L) (hw : w ∈ Ideal.span {q x} * B) : ∃ t ∈ B, q x * t = w := by
        refine Submodule.mul_induction_on hw ?_ ?_
        · intro l hlr b hb
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hlr
          obtain ⟨t, htt⟩ := quotient_move_right (hr := hr) a r (q x)
          exact ⟨t * b, (B).mul_mem_left _ hb, by rw [← mul_assoc, ← htt]⟩
        · rintro l m ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
          exact ⟨b + c, add_mem hb hc, mul_add _ _ _⟩
      obtain ⟨b, hb, heq⟩ := ex _ hz
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine Submodule.mem_sup.mpr ⟨x * b, Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb,
        z - x * b, (Ideal.Quotient.eq_zero_iff_mem).mp ?_, by abel⟩
      rw [map_sub, map_mul, heq, sub_self]
    · rintro hz
      obtain ⟨p, hp, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      change q (p + v) ∈ B * Ideal.span {q x}
      rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hv, add_zero,
        ← quotientCore_commute (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
      obtain ⟨b, hb, rfl⟩ := (mem_principalCut hr).mp hp
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb
  rw [he]
  exact ((comap_quotientCore_closed (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh').span_singleton_mul hr hi x).sup hi hV

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_mul_closed (hV : IsClosedIdeal V) (J : Ideal L) :
    IsClosedIdeal (Ideal.comap q (B * J)) := by
  rw [isClosedIdeal_iff]
  intro z hz
  change q z ∈ B * J
  by_contra hnone
  obtain ⟨d, hle, hne⟩ := quotientCore_closed_separator (hr := hr) (hi := hi) (hd := hd)
    a ht hν hh ho hh' J hnone
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  let I := Ideal.comap q (leftMulPreimage (quotientDuo a) (B * Ideal.span {q z}) (q d))
  have hI : IsClosedIdeal I := by
    refine (quotientCore_mul_span_closed (hr := hr) (hi := hi) (hd := hd)
      a ht hν hh ho hh' hV (q z)).of_mul_mem d fun w => ?_
    change q d * q w ∈ B * Ideal.span {q z} ↔ q (d * w) ∈ B * Ideal.span {q z}
    rw [map_mul]
  have hm : z ∈ I := (isClosedIdeal_iff I).mp hI z fun w hw =>
    hz w (leftAnnihilator_antitone (Ideal.comap_mono hle) hw)
  exact hne hm

end DartLean.T102199.AnnihilatorTransport

/-! ## Countable semisimple ranks from the support comparisons -/

namespace DartLean.T102199.AnnihilatorTransport

universe u

variable {R : Type u} [Ring R]
variable {hl : P_84.left R} {hr : P_84.right R} {hi : P_80.left R} {hd : P_91.left R}
variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))

local notation "U" => supportCore hl a
local notation "V" => leftAnnihilator (supportCore hl a : Set R)
local notation "P" => ⨅ i : Fin a.indexCount, a.P i
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n
local notation "L" => R ⧸ V
local notation "q" => Ideal.Quotient.mk V
local notation "B" => quotientCore a
local notation "Q" => quotientSupport a

variable
  (ht : ∀ n : ℕ, ∀ I : Ideal R,
    doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
  {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)
  {h : R} (hh : h ∈ commutatorIdeal R) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)

local notation "A" => quotientSupportTorsion (hr := hr) (hi := hi) (hd := hd) a

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_finite_support_generators (J : Ideal L) :
    ∃ (y : Fin a.indexCount → L), Set.range y ⊆ J ∧ ∀ x ∈ J,
      ∃ s : L, (∀ i, s ∉ Q i) ∧ s * x ∈ Ideal.span (Set.range y) ⊔ B * J := by
  classical
  let HasLargest (i : Fin a.indexCount) := ∃ y ∈ J, ∀ x ∈ J, supportLE a i x y
  have choose_y (i : Fin a.indexCount) :
      ∃ y ∈ J, HasLargest i → ∀ x ∈ J, supportLE a i x y := by
    by_cases hm : HasLargest i
    · obtain ⟨y, hy, hx⟩ := hm
      exact ⟨y, hy, fun _ => hx⟩
    · exact ⟨0, zero_mem _, fun hx => (hm hx).elim⟩
  choose y hy hymax using choose_y
  choose d hdo hds using exists_support_separator (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'
  refine ⟨y, Set.range_subset_iff.mpr hy, fun x hx => ?_⟩
  let F := Ideal.span (Set.range y)
  have terms (i : Fin a.indexCount) :
      ∃ s, s ∉ Q i ∧ d i * s * x ∈ F ⊔ B * J := by
    by_cases hm : HasLargest i
    · obtain ⟨s, hs, hsx⟩ := hymax i hm x hx
      have hle : Ideal.span {y i} ≤ F :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_range_self i))
      exact ⟨s, hs, Submodule.mem_sup_left (by rw [mul_assoc]; exact F.mul_mem_left _ (hle hsx))⟩
    · have hnot : ∃ z ∈ J, ¬ supportLE a i z x := by
        by_contra! h
        exact hm ⟨x, hx, h⟩
      obtain ⟨z, hz, hzx⟩ := hnot
      obtain ⟨s, hs, hsx⟩ := (supportLE_total (hr := hr) (hi := hi) (hd := hd) a hh hh' i x z).resolve_right hzx
      obtain ⟨r, hrx⟩ := Ideal.mem_span_singleton'.mp hsx
      have hri : r ∈ Q i := by
        by_contra hro
        exact hzx ⟨r, hro, hrx ▸ (Ideal.span {x}).mul_mem_left _ (Ideal.mem_span_singleton_self _)⟩
      rw [quotientSupport_split (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' i] at hri
      obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp hri
      have hdb : d i * (b + t) ∈ B := by
        rw [mul_add, support_separator_mul_zero (hr := hr) (hi := hi) (hd := hd) a (hds i) ht, add_zero]
        exact (B).mul_mem_left _ hb
      refine ⟨s, hs, Submodule.mem_sup_right ?_⟩
      rw [mul_assoc, ← hrx, ← mul_assoc]
      exact Ideal.mul_mem_mul hdb hz
  choose s hso hsm using terms
  let t := ∑ i, d i * s i
  refine ⟨t, fun i hti => ?_, ?_⟩
  · have hsum : ∑ j ∈ Finset.univ.erase i, d j * s j ∈ Q i := by
      refine Submodule.sum_mem _ fun j hj => ?_
      let _ := quotientDuo a (Q i)
      exact (Q i).mul_mem_right _ (quotientSupportTorsion_le (hr := hr) (hi := hi) (hd := hd) a i
        (hds j i (Finset.mem_erase.mp hj).1.symm))
    unfold t at hti
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hti
    have hmem : d i * s i ∈ Q i := by
      simpa only [add_sub_cancel_left] using (Q i).sub_mem hti hsum
    exact (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a i _ _ hmem).elim (hdo i) (hso i)
  · change t * x ∈ F ⊔ B * J
    rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ => hsm i

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_power_cover (J : Ideal L) :
    ∃ (y : Fin a.indexCount → L), Set.range y ⊆ J ∧ ∀ x ∈ J,
      ∃ n : ℕ, x * q (h ^ n) ∈ Ideal.span (Set.range y) ⊔ B * J := by
  obtain ⟨y, hy, hy'⟩ := quotientCore_finite_support_generators (hr := hr) (hi := hi) (hd := hd)
    a ht hν hh ho hh' J
  refine ⟨y, hy, fun x hx => ?_⟩
  obtain ⟨s, hso, hs⟩ := hy' x hx
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hs₀ (i) := (mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i s).not.mp (hso i)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v, hvo, hsv⟩ := move_denominator_right hl hr hi hd a ht hν hh ho hh' hs₀ x
  have hm : q x * q v ∈ Ideal.span (Set.range y) ⊔ B * J := by
    rw [← map_mul, ← hsv, map_mul]
    exact hs
  obtain ⟨n, hn⟩ := cofinal_denominator hl hr hi hd a ht hν hh ho hh' hvo
  let _ := hl (commutatorIdeal R)
  have hp (k : ℕ) : h ^ k ∈ commutatorIdeal R ^ k := by
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih => rw [pow_succ', Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hh ih
  obtain ⟨p, hp, d, hD, he⟩ := Submodule.mem_sup.mp (hn (hp n))
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  obtain ⟨t', hte⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr t v
  rw [hte] at he
  have hb : q d ∈ B := by
    change d ∈ Ideal.comap q B
    rw [comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
    exact ((actual_le_separated hl hr).trans (le_iInf a.le)) hD
  refine ⟨n, ?_⟩
  rw [← he, map_add, map_mul, mul_add, ← mul_assoc]
  let _ := quotientDuo a (Ideal.span (Set.range y) ⊔ B * J)
  have hxb : q x * q d ∈ Ideal.span {q x} * B :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb
  rw [quotientCore_commute (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'] at hxb
  have hxb' := Ideal.mul_mono (I := B) le_rfl ((Ideal.span_singleton_le_iff_mem J).mpr hx) hxb
  exact add_mem ((Ideal.span (Set.range y) ⊔ B * J).mul_mem_right _ hm)
    (Submodule.mem_sup_right hxb')

private theorem span_restrictScalars (X : Set L) :
    (Ideal.span X).restrictScalars R = Submodule.span R X := by
  let I : Ideal L := {
    carrier := Submodule.span R X
    zero_mem' := zero_mem _
    add_mem' := add_mem
    smul_mem' r x hx := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (Submodule.span R X).smul_mem r hx }
  exact le_antisymm (Ideal.span_le.mpr (show X ⊆ I from Submodule.subset_span))
    (Submodule.span_le.mpr Ideal.subset_span)

private theorem compact_of_annihilated_span {M : Type u} [AddCommGroup M] [Module R M]
    (I : Ideal R) [I.IsTwoSided] (hI : IsLinearlyCompact R (R ⧸ I))
    (hM : ∀ r ∈ I, ∀ x : M, r • x = 0) (X : Finset M) :
    IsLinearlyCompact R (Submodule.span R (X : Set M)) := by
  classical
  have hc (x : M) : IsLinearlyCompact R (Submodule.span R {x}) := by
    let f := LinearMap.toSpanSingleton R M x
    have hf : f.range = Submodule.span R {x} := LinearMap.span_singleton_eq_range R M x |>.symm
    rw [← hf]
    let g : (R ⧸ I) →ₗ[R] f.range := I.liftQ f.rangeRestrict fun r hr => by
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext (hM r hr x)
    refine hI.of_surjective g fun ⟨_, r, rfl⟩ => ⟨I.mkQ r, ?_⟩
    exact I.liftQ_apply _ r
  induction X using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Submodule.span_empty]; exact IsLinearlyCompact.of_subsingleton
  | insert x X hx ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    let Y := Submodule.span R (X : Set M)
    let Z := Submodule.span R {x}
    let f := Z.subtype.coprod Y.subtype
    have hf : f.range = Z ⊔ Y := by simp [f, LinearMap.range_coprod]
    change IsLinearlyCompact R (Z ⊔ Y : Submodule R M)
    rw [← hf]
    exact ((hc x).prod ih).of_surjective f.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_right_saturated (J : Ideal L) {s x : L}
    (hs : ∀ i, s ∉ Q i) (hx : x * s ∈ B * J) : x ∈ B * J := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hm (i z) := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i z
  have hso (i) := (hm i s).not.mp (hs i)
  obtain ⟨t, hto, he⟩ := move_denominator_left hl hr hi hd a ht hν hh ho hh' hso x
  apply quotientCore_mul_saturated (hr := hr) (hi := hi) (hd := hd)
    a ht hν hh ho hh' J (s := q t) fun i => (hm i t).not.mpr (hto i)
  rwa [← map_mul, ← he, map_mul]

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_countable_rank [IsDivisionRing (R ⧸ Ring.jacobson R)] [(P).IsTwoSided]
    (hP : IsLinearlyCompact R (R ⧸ P)) (hPJ : P ≤ Ring.jacobson R)
    {κ : Cardinal.{u}} (hκ : SectionRank R L κ) : κ ≤ Cardinal.aleph0 := by
  classical
  obtain ⟨C, N, hN, rfl⟩ := hκ
  let k := R ⧸ Ring.jacobson R
  let _ := (inferInstance : IsDivisionRing k).toDivisionRing
  let _ := hN.module
  let _ : IsScalarTower R k (C ⧸ N) := hN.isScalarTower
  let J : Ideal L := {
    carrier := C
    zero_mem' := C.zero_mem
    add_mem' := C.add_mem
    smul_mem' r x hx := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact C.smul_mem r hx }
  let K := ((B * J).restrictScalars R).comap C.subtype
  let T := C ⧸ K
  let _ := quotientDuo a (B * J)
  have hK : K ≤ N := by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero N).mp
    have haux (z : L) (hz : z ∈ B * J) :
        ∃ hzC : z ∈ C, N.mkQ ⟨z, hzC⟩ = 0 := by
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro b hb j hj
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hrP : r ∈ P := by
          rw [← comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
          exact hb
        refine ⟨C.smul_mem r hj, ?_⟩
        change N.mkQ (r • (⟨j, hj⟩ : C)) = 0
        rw [map_smul]
        exact hN (x := N.mkQ ⟨j, hj⟩) (a := ⟨r, hPJ hrP⟩)
      · rintro x y ⟨hx, hxz⟩ ⟨hy, hyz⟩
        refine ⟨add_mem hx hy, ?_⟩
        change N.mkQ (⟨x, hx⟩ + ⟨y, hy⟩) = 0
        rw [map_add, hxz, hyz, add_zero]
    exact (haux x.val hx).2
  obtain ⟨y, hy, hcover⟩ := quotientCore_power_cover (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' J
  let g (i : Fin a.indexCount) : C := ⟨y i, hy (Set.mem_range_self i)⟩
  let F : Submodule R T := Submodule.span R (Set.range (K.mkQ ∘ g))
  have hT (r) (hrP : r ∈ P) (x : T) : r • x = 0 := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective x
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    change q r * x.val ∈ B * J
    have hb : q r ∈ B := by
      change r ∈ Ideal.comap q B
      rwa [comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
    exact Ideal.mul_mem_mul hb x.property
  have hF : IsLinearlyCompact R F := by
    have he : Set.range (K.mkQ ∘ g) = ↑(Finset.univ.image (K.mkQ ∘ g)) := by simp
    rw [show F = Submodule.span R (Set.range (K.mkQ ∘ g)) from rfl, he]
    exact compact_of_annihilated_span P hP hT _
  let M (n : ℕ) : C →ₗ[R] C :=
    { toFun := fun x => ⟨x.val * q (h ^ n), by
        let _ := quotientDuo a J
        exact J.mul_mem_right _ x.property⟩
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
      map_smul' := fun r x => Subtype.ext (mul_assoc (q r) x.val _) }
  let m (n : ℕ) : T →ₗ[R] T := K.mapQ K (M n) fun x hx => by
    change x.val * q (h ^ n) ∈ B * J
    exact (B * J).mul_mem_right _ hx
  have hpow (i : Fin a.indexCount) (n : ℕ) : h ^ n ∉ a.P i := by
    induction n with
    | zero => rw [pow_zero]; exact (localDenominators a i).one_mem
    | succ n ih => rw [pow_succ]; exact fun hz => (a.prime i _ _ hz).elim ih (hh' i)
  have hm (n : ℕ) : Function.Injective (m n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := K.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    change x.val ∈ B * J
    have hs (i : Fin a.indexCount) : q (h ^ n) ∉ Q i := by
      rw [mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a]
      exact hpow i n
    apply quotientCore_right_saturated (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' J hs
    exact (Submodule.Quotient.mk_eq_zero K).mp hx
  let E (n : ℕ) := F.comap (m n)
  have hE (n : ℕ) : IsLinearlyCompact R (E n) := by
    let f : E n →ₗ[R] F := ((m n).comp (E n).subtype).codRestrict F fun x => x.property
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (hm n (congrArg Subtype.val hxy))
    let e := LinearEquiv.ofInjective f hf
    exact (hF.of_le f.range).of_surjective e.symm.toLinearMap e.symm.surjective
  have hEx (x : T) : ∃ n, x ∈ E n := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective x
    obtain ⟨n, hn⟩ := hcover x.val x.property
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hn
    let G := Submodule.span R (Set.range g)
    have hG : G.map C.subtype = (Ideal.span (Set.range y)).restrictScalars R := by
      rw [Submodule.map_span, span_restrictScalars, ← Set.range_comp]
      rfl
    obtain ⟨v', hv', hv'e⟩ := Submodule.mem_map.mp (show v ∈ G.map C.subtype from hG.symm ▸ hv)
    have hdiff : M n x - v' ∈ K := by
      change (x.val * q (h ^ n) - v'.val) ∈ B * J
      change (v'.val : L) = v at hv'e
      rw [hv'e, ← he, add_sub_cancel_left]
      exact hw
    have heq : K.mkQ (M n x) = K.mkQ v' := (Submodule.Quotient.eq K).mpr hdiff
    refine ⟨n, ?_⟩
    change K.mkQ (M n x) ∈ F
    rw [heq, show F = G.map K.mkQ by rw [Submodule.map_span, ← Set.range_comp]]
    exact Submodule.mem_map_of_mem hv'
  let p : T →ₗ[R] (C ⧸ N) := Submodule.factor hK
  let Z (n : ℕ) := submoduleOverRadicalQuotient ((E n).map p)
  have hZ (n : ℕ) : Module.Finite k (Z n) := by
    let f := p.comp (E n).subtype
    have hf : f.range = (E n).map p := by rw [show f = p.comp (E n).subtype from rfl,
      LinearMap.range_comp, Submodule.range_subtype]
    have hc : IsLinearlyCompact R (Z n) := by
      change IsLinearlyCompact R ((E n).map p)
      rw [← hf]
      exact (hE n).of_surjective f.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    have : IsSemisimpleModule R (Z n) :=
      (isSemisimpleModule_quotient_iff (J := Ring.jacobson R)).mp inferInstance
    have : Module.Finite R (Z n) :=
      ((IsSemisimpleModule.finite_tfae (R := R) (M := Z n)).out 3 1).mp
        hc.isArtinian_of_isSemisimpleModule
    exact Module.Finite.of_restrictScalars_finite R k _
  have htop : ⨆ n, Z n = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨x, rfl⟩ := Submodule.factor_surjective hK z
    obtain ⟨n, hn⟩ := hEx x
    exact le_iSup Z n (show p x ∈ (E n).map p from Submodule.mem_map_of_mem hn)
  have htop' : (⨆ i : ULift.{u} ℕ, Z i.down) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← htop]
    exact iSup_le fun n => le_iSup (fun i : ULift.{u} ℕ => Z i.down) (ULift.up n)
  have he := rank_le_max_aleph0_of_finite_cover (fun i : ULift.{u} ℕ => Z i.down)
    (fun i => hZ i.down) htop'
  simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, max_self] using he

end DartLean.T102199.AnnihilatorTransport

/-! ## Compactness of the core quotient and the common denominator core -/

namespace DartLean.T102199.AnnihilatorTransport

universe u

variable {R : Type u} [Ring R]
variable {hl : P_84.left R} {hr : P_84.right R} {hi : P_80.left R} {hd : P_91.left R}
variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))

local notation "U" => supportCore hl a
local notation "V" => leftAnnihilator (supportCore hl a : Set R)
local notation "P" => ⨅ i : Fin a.indexCount, a.P i
local notation "L" => R ⧸ V
local notation "q" => Ideal.Quotient.mk V
local notation "B" => quotientCore a

variable
  (ht : ∀ n : ℕ, ∀ I : Ideal R,
    doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
  {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)
  {h : R} (hh : h ∈ commutatorIdeal R) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)

local notation "Jᵣ(" J ")" => Submodule.restrictScalars R (J : Ideal L)
local notation "K(" J ")" => Submodule.comap (Submodule.subtype (Jᵣ(J))) (Jᵣ(B * J))

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_section_compact
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] [(P).IsTwoSided]
    (hP : IsLinearlyCompact R (R ⧸ P)) (hL : FiniteSemisimpleSections R L) (J : Ideal L) :
    IsLinearlyCompact R (Jᵣ(J) ⧸ K(J)) := by
  let C := Jᵣ(J)
  let N := K(J)
  have hSF : FiniteSemisimpleSections R (C ⧸ N) :=
    (hL.of_injective C.subtype C.subtype_injective).of_surjective N.mkQ N.mkQ_surjective
  apply linearlyCompact_of_cyclic_of_finite_semisimple_sections _ hSF
  intro x
  let f := LinearMap.toSpanSingleton R (C ⧸ N) x
  have hf : f.range = Submodule.span R {x} := (LinearMap.span_singleton_eq_range R (C ⧸ N) x).symm
  rw [← hf]
  have hker : P ≤ f.rangeRestrict.ker := by
    intro r hrP
    obtain ⟨z, rfl⟩ := N.mkQ_surjective x
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change r • N.mkQ z = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    change q r * z.val ∈ B * J
    have hb : q r ∈ B := by
      change r ∈ Ideal.comap q B
      rwa [comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
    exact Ideal.mul_mem_mul hb z.property
  let g : (R ⧸ P) →ₗ[R] f.range := (P : Submodule R R).liftQ f.rangeRestrict hker
  exact hP.of_surjective g fun ⟨_, r, rfl⟩ => ⟨(P : Submodule R R).mkQ r, rfl⟩

/-- Every equation in a maximal finitely solvable system can be refined to a coset of the
product of its ideal with the quotient core. -/
private theorem refine_maximal_cosets
    (hC : ∀ J : Ideal L, IsLinearlyCompact R (Jᵣ(J) ⧸ K(J)))
    {F : Set (Ideal L × L)}
    (hF : Maximal (fun G : Set (Ideal L × L) => ∀ s : Finset (Ideal L × L), ↑s ⊆ G →
      ∃ x : L, ∀ e ∈ s, x - e.2 ∈ e.1) F)
    (e : F) : ∃ f : F, f.val.1 = B * e.val.1 ∧ f.val.2 - e.val.2 ∈ e.val.1 := by
  classical
  let J := e.val.1
  let C := Jᵣ(J)
  let N := K(J)
  let M := C ⧸ N
  have hex (s : Finset F) : ∃ x : L, x - e.val.2 ∈ J ∧ ∀ f ∈ s, x - f.val.2 ∈ f.val.1 := by
    obtain ⟨x, hx⟩ := hF.prop (insert e.val (s.image Subtype.val)) (by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact e.property
      · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hf
        exact f.property)
    exact ⟨x, hx _ (Finset.mem_insert_self _ _), fun f hf =>
      hx _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hf))⟩
  choose x hx hxfinite using hex
  let z (s : Finset F) : C := ⟨x s - e.val.2, hx s⟩
  let I (s : Finset F) : Submodule R C := ⨅ f ∈ s, (Jᵣ(f.val.1)).comap C.subtype
  let I' (s : Finset F) := (I s).map N.mkQ
  have hI (s : Finset F) (p : C) : p ∈ I s ↔ ∀ f ∈ s, p.val ∈ f.val.1 := by
    simp [I, Submodule.mem_iInf, Submodule.mem_comap]
  have hdiff {s t : Finset F} (hst : s ⊆ t) : z t - z s ∈ I s := by
    refine (hI s _).mpr fun f hf => ?_
    change (x t - e.val.2) - (x s - e.val.2) ∈ f.val.1
    rw [show (x t - e.val.2) - (x s - e.val.2) = (x t - f.val.2) - (x s - f.val.2) by abel]
    exact sub_mem (hxfinite t f (hst hf)) (hxfinite s f hf)
  obtain ⟨v, hv⟩ := (hC J).system I' (N.mkQ ∘ z) (by
    intro t
    let s := t.biUnion id
    refine ⟨N.mkQ (z s), fun r hr => ?_⟩
    change N.mkQ (z s) - N.mkQ (z r) ∈ I' r
    rw [← map_sub]
    exact Submodule.mem_map_of_mem (hdiff (Finset.subset_biUnion_of_mem id hr)))
  obtain ⟨v, rfl⟩ := N.mkQ_surjective v
  let f : Ideal L × L := (B * J, e.val.2 + v.val)
  have hext : ∀ s : Finset (Ideal L × L), ↑s ⊆ insert f F →
      ∃ x : L, ∀ e ∈ s, x - e.2 ∈ e.1 := by
    intro s hs
    let t : Finset F := (s.filter (· ∈ F)).attach.image fun p =>
      ⟨p.val, (Finset.mem_filter.mp p.property).2⟩
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (hv t)
    have huv : v - z t - w ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ (v - z t - w) = 0
      rw [map_sub, map_sub, hwe, Function.comp_apply, sub_self]
    refine ⟨x t + w.val, fun p hp => ?_⟩
    by_cases hpf : p = f
    · subst p
      change x t + w.val - (e.val.2 + v.val) ∈ B * J
      have hh : -(v - z t - w).val ∈ B * J := neg_mem huv
      convert hh using 1
      change x t + w.val - (e.val.2 + v.val) = -(v.val - (x t - e.val.2) - w.val)
      abel
    · have hpF := (Set.mem_insert_iff.mp (hs hp)).resolve_left hpf
      have hpfin : ⟨p, hpF⟩ ∈ t := by
        apply Finset.mem_image.mpr
        exact ⟨⟨p, Finset.mem_filter.mpr ⟨hp, hpF⟩⟩, Finset.mem_attach _ _, rfl⟩
      rw [show x t + w.val - p.2 = (x t - p.2) + w.val by abel]
      exact add_mem (hxfinite t ⟨p, hpF⟩ hpfin) ((hI t w).mp hw _ hpfin)
  have hf : f ∈ F := hF.2 hext (Set.subset_insert _ _) (Set.mem_insert _ _)
  refine ⟨⟨f, hf⟩, rfl, ?_⟩
  change e.val.2 + v.val - e.val.2 ∈ J
  rw [add_sub_cancel_left]
  exact v.property

include hi in
theorem quotientCore_linearCompact_of_compact_sections
    (hC : ∀ J : Ideal L, IsLinearlyCompact R (Jᵣ(J) ⧸ K(J)))
    (hClosed : ∀ J : Ideal L, IsClosedIdeal (Ideal.comap q (B * J))) :
    IsLinearlyCompact R L := by
  classical
  intro ι N c hfin
  let I (i : ι) : Ideal L := {
    carrier := N i
    zero_mem' := (N i).zero_mem
    add_mem' := (N i).add_mem
    smul_mem' r x hx := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (N i).smul_mem r hx }
  let E := Ideal L × L
  let Fam : Set (Set E) := {F | ∀ s : Finset E, ↑s ⊆ F →
    ∃ x : L, ∀ e ∈ s, x - e.2 ∈ e.1}
  have hFam : Order.IsOfFiniteCharacter Fam := by
    intro F
    constructor
    · intro hF G hGF _ s hs
      exact hF s (hs.trans hGF)
    · intro hF s hs
      exact hF (↑s) hs s.finite_toSet s le_rfl
  let Orig : Set E := Set.range fun i => (I i, c i)
  have hOrig : Orig ∈ Fam := by
    intro s hs
    have hex (e : s) : ∃ i, (I i, c i) = e.val := hs e.property
    choose i hi using hex
    obtain ⟨x, hx⟩ := hfin (s.attach.image i)
    refine ⟨x, fun e he => ?_⟩
    have hm := hx (i ⟨e, he⟩) (Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)
    change x - ((I (i ⟨e, he⟩), c (i ⟨e, he⟩)) : E).2 ∈ ((I (i ⟨e, he⟩), c (i ⟨e, he⟩)) : E).1 at hm
    rwa [hi ⟨e, he⟩] at hm
  obtain ⟨F, hOF, hF⟩ := hFam.exists_maximal hOrig
  choose f hfI hfc using refine_maximal_cosets a hC hF
  let J (e : F) := Ideal.comap q (f e).val.1
  have hJ (e : F) : IsClosedIdeal (J e) := by
    change IsClosedIdeal (Ideal.comap q (f e).val.1)
    rw [hfI e]
    exact hClosed _
  choose b hb using fun e : F => Ideal.Quotient.mk_surjective (f e).val.2
  obtain ⟨y, hy⟩ := exists_mem_cosets_of_isClosedIdeal hi J b hJ (by
    intro s
    obtain ⟨x, hx⟩ := hF.prop (s.image (fun e => (f e).val)) (by
      rintro e he
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
      exact (f z).property)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨x, fun e he => ?_⟩
    change q (x - b e) ∈ (f e).val.1
    rw [map_sub, hb e]
    exact hx _ (Finset.mem_image_of_mem _ he))
  refine ⟨q y, fun i => ?_⟩
  let e : F := ⟨(I i, c i), hOF (Set.mem_range_self i)⟩
  have hm := hy e
  change q (y - b e) ∈ (f e).val.1 at hm
  rw [map_sub, hb e, hfI e] at hm
  have hmem : q y - e.val.2 ∈ e.val.1 := by
    rw [show q y - e.val.2 = (q y - (f e).val.2) + ((f e).val.2 - e.val.2) by abel]
    exact add_mem (Ideal.mul_le_right hm) (hfc e)
  exact hmem

local notation "W" => leftAnnihilator ((⨅ n : ℕ, commutatorIdeal R ^ n : Ideal R) : Set R)
local notation:max "rAnn(" I ")" => duoRightAnnihilator hl I

private theorem finiteSections_of_compact {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsLinearlyCompact R M) : FiniteSemisimpleSections R M := by
  intro C D hs
  have hc := (hM.of_le C).of_surjective D.mkQ D.mkQ_surjective
  exact ((IsSemisimpleModule.finite_tfae (R := R) (M := C ⧸ D)).out 3 1).mp
    hc.isArtinian_of_isSemisimpleModule

include hr hi hd ht hν hh ho hh' in
theorem supportCore_linearCompact [IsLocalRing R]
    (hsoc : IsSimpleModule R (Ring.socle R)) (hP : IsLinearlyCompact R (R ⧸ (P : Ideal R)))
    (hW : IsLinearlyCompact R (W : Ideal R)) {s : R}
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s) :
    IsLinearlyCompact R (U : Ideal R) := by
  classical
  by_cases hsupports : Nonempty (Fin a.indexCount)
  swap
  · have hU : U = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro x hx
      have hm := (mem_supportCore hl a).mp hx ⟨0, fun i => (hsupports ⟨i⟩).elim⟩
      simpa only [Ideal.span_singleton_zero] using hm
    rw [hU]
    exact IsLinearlyCompact.of_subsingleton
  let _ := hl (P : Ideal R)
  let _ : IsDivisionRing (R ⧸ Ring.jacobson R) := ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  have hPJ : P ≤ Ring.jacobson R := by
    obtain ⟨i⟩ := hsupports
    apply (iInf_le a.P i).trans
    intro x hx
    by_contra hn
    have hu := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hn
    have hp : a.P i = ⊤ := Ideal.eq_top_of_isUnit_mem _ hx hu
    exact a.avoid i (hp.symm ▸ Submodule.mem_top)
  obtain ⟨hVU, hUVW⟩ := core_ann_closed hl hr hi hd a ht hν hh ho hh' hs0 hs
  have hRV : rAnn(V) = U := by
    ext x
    exact ⟨(isClosedIdeal_iff U).mp (supportCore_closed hl hr hi a) x, fun hx z hz => hz x hx⟩
  have hV : IsClosedIdeal V := by
    rw [hVU]
    let _ := hl U
    exact isClosedIdeal_rightAnnihilatorIdeal U
  have hcl {κ : Cardinal.{u}} (hκ : SectionRank R L κ) : κ ≤ Cardinal.aleph0 :=
    quotientCore_countable_rank (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' hP hPJ hκ
  let f : U →ₗ[R] L := (V : Submodule R R).mkQ.comp (U : Submodule R R).subtype
  let g₀ : f.ker →ₗ[R] R := (U : Submodule R R).subtype.comp f.ker.subtype
  let g : f.ker →ₗ[R] (W : Ideal R) := g₀.codRestrict W fun x =>
    hUVW ⟨x.val.property, (Submodule.Quotient.mk_eq_zero V).mp x.property⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have he : g₀ x = g₀ y := congrArg (fun z : W => z.val) hxy
    exact ((U : Submodule R R).subtype_injective.comp f.ker.subtype_injective) he
  let ge := LinearEquiv.ofInjective g hg
  have hkerLC := (hW.of_le g.range).of_surjective ge.symm.toLinearMap ge.symm.surjective
  have hkerSF := finiteSections_of_compact hkerLC
  let e := f.quotKerEquivRange
  let j : (U ⧸ f.ker) →ₗ[R] L := f.range.subtype.comp e.toLinearMap
  have hj : Function.Injective j := f.range.subtype_injective.comp e.injective
  have hcu {κ : Cardinal.{u}} (hκ : SectionRank R U κ) : κ ≤ Cardinal.aleph0 := by
    obtain ⟨l, m, hl', hm', rfl⟩ := hκ.cut f.ker
    have hlc := (finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hkerSF _ hl').le
    have hmc := hcl (hm'.of_injective j hj)
    exact Cardinal.aleph0_add_aleph0 ▸ add_le_add hlc hmc
  have hSF : FiniteSemisimpleSections R L := by
    apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
    intro κ hκ
    by_contra! hκ'
    let e := idealSection_topEquiv V
    obtain ⟨μ, hμ, hμ'⟩ := (hκ.of_injective e.symm.toLinearMap e.symm.injective).annihilator_growth
      hl hr hi hsoc le_top hκ'
    have hrt : rAnn((⊤ : Ideal R)) = ⊥ := by
      ext x
      exact ⟨fun hx => (Submodule.mem_bot R).mpr (by simpa using hx 1 Submodule.mem_top),
        fun hx z _ => by rw [(Submodule.mem_bot R).mp hx, mul_zero]⟩
    have e' : IdealSection (rAnn(V)) (rAnn((⊤ : Ideal R))) ≃ₗ[R] U := by
      rw [hrt, hRV]
      exact idealSection_botEquiv _
    exact (hκ'.trans_lt hμ).not_ge (hcu (hμ'.of_injective e'.toLinearMap e'.injective))
  have hLC : IsLinearlyCompact R L :=
    quotientCore_linearCompact_of_compact_sections (hi := hi) a
      (quotientCore_section_compact (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' hP hSF)
      (quotientCore_mul_closed (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' hV)
  have hquot := (hLC.of_le f.range).of_surjective e.symm.toLinearMap e.symm.surjective
  exact IsLinearlyCompact.of_submodule_quotient hkerLC hquot

end DartLean.T102199.AnnihilatorTransport
