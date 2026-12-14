module

public import DartLean.Slop.RingTheorems.T_102199.AnnihilatorTransport
public import DartLean.Slop.RingTheorems.T_102199.ResidualStructure

@[expose] public section

/-! # Denominators and their common principal core -/

/-! ## Denominators characterized by commutator cuts -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

/-- Elements whose right multiple by a power of (h) lies in the ideal. -/
def saturation (I : Ideal R) (h : R) (hI : I.IsTwoSided) : Ideal R where
  carrier := {x | ∃ n : ℕ, x * h ^ n ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} := by
    rintro ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    change (x + y) * h ^ (n + m) ∈ I
    rw [add_mul]
    refine add_mem ?_ ?_
    · rw [pow_add, ← mul_assoc]
      exact I.mul_mem_right _ hn
    · rw [Nat.add_comm, pow_add, ← mul_assoc]
      exact I.mul_mem_right _ hm
  smul_mem' r x := by
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (r * x) * h ^ n ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left _ hn

theorem le_saturation (I : Ideal R) (h : R) (hI : I.IsTwoSided) : I ≤ saturation I h hI :=
  fun x hx => ⟨0, by simpa using hx⟩

theorem saturation_sat (I : Ideal R) (h : R) (hI : I.IsTwoSided)
    (x : R) (hx : x * h ∈ saturation I h hI) : x ∈ saturation I h hI := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, ?_⟩
  rwa [pow_succ', ← mul_assoc]

include hr hi hd ht hν in
theorem cofinal_denominator {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)
    (hs : ∀ i, s ∉ a.P i) : ∃ n : ℕ, H ^ n ≤ Ideal.span {s} ⊔ D := by
  let I := Ideal.span {s} ⊔ D
  let J := saturation I h (hl I)
  have hD : D ≤ J := le_sup_right.trans (le_saturation _ _ _)
  have hsJ : s ∈ J := le_saturation _ _ _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨f, hf⟩ := exists_inf_supports_of_saturated hl hr hi hd a ht hν hh ho hh'
    J hD (saturation_sat _ _ _)
  have hEmpty : f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i he
    exact hs i ((Finset.inf_le (f := a.P) he) (hf.symm ▸ hsJ))
  have h1 : (1 : R) ∈ J := by
    rw [← hf, hEmpty, Finset.inf_empty]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := h1
  have hn' : h ^ n ∈ I := by simpa using hn
  obtain ⟨d, hc⟩ := cofinal_actual hl hr hi hd a ht hν hh ho
  exact ⟨d * n, (pow_cofinal_actual hl hc n).trans
    (sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hn') le_sup_right)⟩

include hl in
theorem avoid_prime_family {ι : Type*} [Finite ι]
    (P : ι → Ideal R) (prime : ∀ i x y, x * y ∈ P i → x ∈ P i ∨ y ∈ P i)
    (proper : ∀ i, (1 : R) ∉ P i)
    (incomparable : ∀ i j, i ≠ j → ¬ P i ≤ P j) {s : R} {I : Ideal R}
    (hs : ∀ i, s ∈ P i → ¬ I ≤ P i) :
    ∃ t, (∀ i, t ∉ P i) ∧ t - s ∈ I := by
  classical
  let _ := Fintype.ofFinite ι
  have hp (i : ι) (hi : s ∈ P i) :
      ∃ c ∈ I, c ∉ P i ∧ ∀ j, j ≠ i → c ∈ P j := by
    obtain ⟨x, hx, hxo⟩ := not_le_iff_exists_mem_notMem.mp (hs i hi)
    let f := Finset.univ.erase i
    have hne : ¬ f.inf P ≤ P i := by
      have aux (g : Finset ι) (hg : i ∉ g) : ¬ g.inf P ≤ P i := by
        induction g using Finset.induction_on with
        | empty =>
          intro hh
          exact proper i (hh (by simp))
        | insert j g hj ih =>
          intro hh
          have hji : j ≠ i := fun h => hg (h ▸ Finset.mem_insert_self _ _)
          have hig : i ∉ g := fun h => hg (Finset.mem_insert_of_mem h)
          obtain ⟨x, hx, hxo⟩ := not_le_iff_exists_mem_notMem.mp (incomparable j i hji)
          obtain ⟨y, hy, hyo⟩ := not_le_iff_exists_mem_notMem.mp (ih hig)
          let _ := hl (P j)
          rw [Finset.inf_insert] at hh
          have hm : x * y ∈ P j ⊓ g.inf P :=
            ⟨(P j).mul_mem_right _ hx, (g.inf P).mul_mem_left _ hy⟩
          exact (prime i _ _ (hh hm)).elim hxo hyo
      exact aux f (Finset.notMem_erase _ _)
    obtain ⟨y, hy, hyo⟩ := not_le_iff_exists_mem_notMem.mp hne
    let _ := hl I
    exact ⟨x * y, I.mul_mem_right _ hx, fun h => (prime i _ _ h).elim hxo hyo,
      fun j hj => (P j).mul_mem_left _ ((Finset.inf_le (f := P)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) : f.inf P ≤ P j) hy)⟩
  let f := Finset.univ.filter (fun i => s ∈ P i)
  choose c hc hco hsep using hp
  let v (i : ι) := if h : s ∈ P i then c i h else 0
  have hvI (i) : v i ∈ I := by
    by_cases h : s ∈ P i
    · simpa [v, h] using hc i h
    · simp [v, h]
  have hvsep (i j) (hij : i ≠ j) : v i ∈ P j := by
    by_cases h : s ∈ P i
    · simpa [v, h] using hsep i h j hij.symm
    · simp [v, h]
  let t := s + ∑ i ∈ f, v i
  refine ⟨t, fun i hti => ?_, ?_⟩
  · by_cases hsi : s ∈ P i
    · have hif : i ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩
      have hsum : ∑ j ∈ f.erase i, v j ∈ P i :=
        Submodule.sum_mem _ fun j hj => hvsep j i (Finset.mem_erase.mp hj).1
      have hm := (P i).sub_mem ((P i).sub_mem hti hsi) hsum
      change ((s + ∑ j ∈ f, v j) - s) - ∑ j ∈ f.erase i, v j ∈ P i at hm
      rw [add_sub_cancel_left, ← Finset.sum_erase_add _ _ hif, add_sub_cancel_left] at hm
      exact hco i hsi (by simpa [v, hsi] using hm)
    · apply hsi
      have hsum : ∑ j ∈ f, v j ∈ P i :=
        Submodule.sum_mem _ fun j hj => hvsep j i (fun h => by
          have hjp : s ∈ P j := (Finset.mem_filter.mp hj).2
          exact hsi (h ▸ hjp))
      simpa [t] using (P i).sub_mem hti hsum
  · simpa [t] using (Submodule.sum_mem I fun i (_ : i ∈ f) => hvI i)

include hl in
theorem adjust_to_denominator {s : R} {I : Ideal R}
    (hs : ∀ i, s ∈ a.P i → ¬ I ≤ a.P i) :
    ∃ t, (∀ i, t ∉ a.P i) ∧ t - s ∈ I :=
  avoid_prime_family hl a.P a.prime
    (fun i hi => a.avoid i (by simpa using (a.P i).mul_mem_left a.h hi)) a.incomparable hs

include hl hr in
theorem denominator_of_cut {s : R} {I : Ideal R} {n : ℕ}
    (hh' : ∀ i, a.h ∉ a.P i) (hcut : H ^ n ≤ Ideal.span {s} ⊔ D ⊔ I) :
    ∃ t, (∀ i, t ∉ a.P i) ∧ t - s ∈ I := by
  let _ := hl H
  refine adjust_to_denominator hl a fun i hs hI => ?_
  have hpow (m : ℕ) : a.h ^ m ∈ H ^ m := by
    induction m with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul a.mem ih
  have havoid (m : ℕ) : a.h ^ m ∉ a.P i := by
    induction m with
    | zero =>
      intro hone
      exact hh' i (by simpa using (a.P i).mul_mem_left a.h hone)
    | succ m ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (hh' i)
  apply havoid n
  have hdP : D ≤ a.P i := (actual_le_separated hl hr).trans (a.le i)
  exact (sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hs) hdP) hI)
    (hcut (hpow n))

include hr hi hd ht hν in
theorem move_denominator_right {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i) (hs : ∀ i, s ∉ a.P i) (x : R) :
    ∃ t, (∀ i, t ∉ a.P i) ∧ s * x = x * t := by
  obtain ⟨t, hst⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr s x
  obtain ⟨n, hn⟩ := cofinal_denominator hl hr hi hd a ht hν hh ho hh' hs
  let I := @rightAnnihilatorIdeal R _ (Ideal.span {x}) (hl _)
  have hcut : H ^ n ≤ Ideal.span {t} ⊔ D ⊔ I := by
    intro y hy
    have hm := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hy
    rw [(commute_commutatorIdeal_pow hl hr x n).eq] at hm
    have hm' := Ideal.mul_mono hn le_rfl hm
    rw [Ideal.sup_mul, span_mul hl, hst, ← span_mul hl,
      ← commute_intersection_left hl hr hi hd a ht hν hh ho, ← Ideal.mul_sup] at hm'
    obtain ⟨z, hz, he⟩ := (mem_principalCut hr).mp hm'
    refine Submodule.mem_sup.mpr ⟨z, hz, y - z, (mem_rightAnn_span hl).mpr ?_, by abel⟩
    rw [mul_sub, he, sub_self]
  obtain ⟨t', havo, hdiff⟩ := denominator_of_cut hl hr a a.avoid hcut
  refine ⟨t', havo, ?_⟩
  have he := (mem_rightAnn_span hl).mp hdiff
  rw [mul_sub, sub_eq_zero] at he
  rw [hst, he]

include hr hi hd ht hν in
theorem move_denominator_left {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i) (hs : ∀ i, s ∉ a.P i) (x : R) :
    ∃ t, (∀ i, t ∉ a.P i) ∧ x * s = t * x := by
  obtain ⟨t, hst⟩ := DuoDistributive.exists_mul_eq_of_duo hl x s
  obtain ⟨n, hn⟩ := cofinal_denominator hl hr hi hd a ht hν hh ho hh' hs
  let I := leftAnnihilator ({x} : Set R)
  have hcut : H ^ n ≤ Ideal.span {t} ⊔ D ⊔ I := by
    intro y hy
    have hm := Ideal.mul_mem_mul hy (Ideal.mem_span_singleton_self x)
    rw [← (commute_commutatorIdeal_pow hl hr x n).eq] at hm
    have hm' := Ideal.mul_mono le_rfl hn hm
    rw [Ideal.mul_sup, span_mul hl, ← hst, ← span_mul hl,
      commute_intersection_left hl hr hi hd a ht hν hh ho, ← Ideal.sup_mul] at hm'
    let _ := hl (Ideal.span {t} ⊔ D)
    obtain ⟨z, hz, he⟩ := Ideal.mem_mul_span_singleton.mp hm'
    refine Submodule.mem_sup.mpr ⟨z, hz, y - z, mem_leftAnnihilator_singleton.mpr ?_, by abel⟩
    rw [sub_mul, he, sub_self]
  obtain ⟨t', havo, hdiff⟩ := denominator_of_cut hl hr a a.avoid hcut
  refine ⟨t', havo, ?_⟩
  have he := mem_leftAnnihilator_singleton.mp hdiff
  rw [sub_mul, sub_eq_zero] at he
  rw [he, hst]

end AnnihilatorTransport

end DartLean.T102199

/-! ## The common principal core of the denominators -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

/-- Elements outside every support of the separated quotient. -/
def Denominator := {s : R // ∀ i, s ∉ a.P i}

/-- The intersection of the principal ideals generated by all denominators. -/
def supportCore : Ideal R := ⨅ s : Denominator hl a, Ideal.span {s.val}

local notation "S" => Denominator hl a
local notation "U" => supportCore hl a
local notation "P" => ⨅ i : Fin a.indexCount, a.P i

theorem mem_supportCore {x : R} : x ∈ U ↔ ∀ s : S, x ∈ Ideal.span {s.val} :=
  Submodule.mem_iInf _

include hi hr in
theorem supportCore_closed : IsClosedIdeal U :=
  IsClosedIdeal.iInf fun s : S => by simpa using isClosedIdeal_span_finset hl hr hi {s.val}

instance : Nonempty S := ⟨⟨a.h, a.avoid⟩⟩

def Denominator.mul (s t : S) : S :=
  ⟨s.val * t.val, fun i h => (a.prime i _ _ h).elim (s.property i) (t.property i)⟩

include hl in
theorem denominator_directed : Directed (· ≥ ·) (fun s : S => (Ideal.span {s.val} : Ideal R)) := by
  intro s t
  refine ⟨Denominator.mul hl a s t, ?_, ?_⟩
  · change Ideal.span {s.val * t.val} ≤ Ideal.span {s.val}
    rw [← span_mul hl]
    let _ := hl (Ideal.span {s.val})
    exact Ideal.mul_le_left
  · change Ideal.span {s.val * t.val} ≤ Ideal.span {t.val}
    rw [← span_mul hl]
    exact Ideal.mul_le_right

include hi in
theorem inter_sup_directed {ι : Type u} [Nonempty ι] (F : ι → Ideal R)
    (hF : Directed (· ≥ ·) F) (hFc : ∀ i, IsClosedIdeal (F i))
    {I : Ideal R} (hI : IsClosedIdeal I) {x : R} (hx : ∀ i, x ∈ I ⊔ F i) :
    x ∈ I ⊔ ⨅ i, F i := by
  classical
  let L : Option ι → Ideal R := fun i => i.elim I F
  let c : Option ι → R := fun i => i.elim x (fun _ => 0)
  have hc : ∀ i, IsClosedIdeal (L i) := by
    rintro (_|i)
    · exact hI
    · exact hFc i
  obtain ⟨d, hd⟩ := exists_mem_cosets_of_isClosedIdeal hi L c hc (by
    intro f
    let j (i : Option ι) := i.getD (Classical.choice ‹Nonempty ι›)
    obtain ⟨k, hk⟩ := hF.finset_le (f.image j)
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hx k)
    refine ⟨q, ?_⟩
    rintro (_|i) hi
    · change q - x ∈ I
      rwa [← hpq, sub_add_cancel_right, neg_mem_iff]
    · change q - 0 ∈ F i
      rw [sub_zero]
      exact hk (j (some i)) (Finset.mem_image_of_mem j hi) hq)
  refine Submodule.mem_sup.mpr ⟨-(d - x), neg_mem (hd none), d, ?_, by abel⟩
  exact (Submodule.mem_iInf _).mpr fun i => by simpa [L, c] using hd (some i)

include hl hr hi in
theorem divide_principal_intersection {E : Submonoid R} {x : R}
    (hx : x ∈ ⨅ s : E, (Ideal.span {s.val} : Ideal R)) (s : E) :
    ∃ y ∈ (⨅ t : E, (Ideal.span {t.val} : Ideal R)), s.val * y = x := by
  classical
  let B := leftMulPreimage hl (⊥ : Ideal R) s.val
  have hcB : IsClosedIdeal B :=
    IsClosedIdeal.of_mul_mem (by simpa using isClosedIdeal_span_finset hl hr hi {0}) s.val
      fun _ => Iff.rfl
  have hxspan (t : E) : x ∈ Ideal.span {s.val} * Ideal.span {t.val} := by
    rw [span_mul hl]
    exact (Submodule.mem_iInf _).mp hx (s * t)
  obtain ⟨z, _, hsz⟩ := (mem_principalCut hr).mp (hxspan s)
  let L : Option E → Ideal R := fun i => i.elim B (fun t => Ideal.span {t.val})
  let c : Option E → R := fun i => i.elim z (fun _ => 0)
  have hc (i : Option E) : IsClosedIdeal (L i) := by
    cases i with
    | none => exact hcB
    | some t => simpa [L] using isClosedIdeal_span_finset hl hr hi {t.val}
  have hdir : Directed (· ≥ ·) (fun t : E => (Ideal.span {t.val} : Ideal R)) := by
    intro t k
    refine ⟨t * k, ?_, ?_⟩
    · change Ideal.span {t.val * k.val} ≤ Ideal.span {t.val}
      rw [← span_mul hl]
      let _ := hl (Ideal.span {t.val})
      exact Ideal.mul_le_left
    · change Ideal.span {t.val * k.val} ≤ Ideal.span {k.val}
      rw [← span_mul hl]
      exact Ideal.mul_le_right
  obtain ⟨y, hy⟩ := exists_mem_cosets_of_isClosedIdeal hi L c hc (by
    intro f
    let j (i : Option E) := i.getD s
    obtain ⟨k, hk⟩ := hdir.finset_le (f.image j)
    obtain ⟨w, hw, hsw⟩ := (mem_principalCut hr).mp (hxspan k)
    refine ⟨w, ?_⟩
    rintro (_|t) ht
    · change s.val * (w - z) ∈ (⊥ : Ideal R)
      rw [mul_sub, hsw, hsz, sub_self]
      exact zero_mem _
    · change w - 0 ∈ Ideal.span {t.val}
      rw [sub_zero]
      exact hk (j (some t)) (Finset.mem_image_of_mem j ht) hw)
  refine ⟨y, (Submodule.mem_iInf _).mpr fun t => by simpa [L, c] using hy (some t), ?_⟩
  have h : s.val * (y - z) ∈ (⊥ : Ideal R) := hy none
  rwa [Submodule.mem_bot, mul_sub, hsz, sub_eq_zero] at h

/-- The submonoid of elements outside every support. -/
def fullDenominators : Submonoid R where
  carrier := {t | ∀ i, t ∉ a.P i}
  one_mem' i hi := a.avoid i (by simpa using (a.P i).mul_mem_left a.h hi)
  mul_mem' hs ht i hi := (a.prime i _ _ hi).elim (hs i) (ht i)

include hl hr hi in
theorem divide_supportCore {x : R} (hx : x ∈ U) (s : S) : ∃ y ∈ U, s.val * y = x :=
  divide_principal_intersection hl hr hi (E := fullDenominators hl a) hx s

include hl in
theorem supportCore_le_actual {h : R} (hh : h ∈ H) (ho : ∀ i, h ∉ a.P i) : U ≤ D := by
  let _ := hl H
  refine le_iInf fun n x hx => ?_
  have havo (k : ℕ) : ∀ i, h ^ k ∉ a.P i := by
    intro i
    induction k with
    | zero =>
      intro hone
      exact ho i (by simpa using (a.P i).mul_mem_left h hone)
    | succ k ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (ho i)
  apply (Ideal.span_singleton_le_iff_mem _).mpr (show h ^ n ∈ H ^ n from by
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hh ih) ((mem_supportCore hl a).mp hx ⟨_, havo n⟩)

include hl hr hi hd in
theorem mem_leftAnn_core_iff {x : R} :
    x ∈ leftAnnihilator (U : Set R) ↔ ∃ s : S, x * s.val = 0 := by
  let F (s : S) := leftAnnihilator (Ideal.span {s.val} : Set R)
  have hdir : Directed (· ≤ ·) F := fun s t => by
    obtain ⟨k, hs, ht⟩ := denominator_directed hl a s t
    exact ⟨k, leftAnnihilator_antitone hs, leftAnnihilator_antitone ht⟩
  let V := ⨆ s, F s
  have hV : x ∈ V ↔ ∃ s : S, x * s.val = 0 := by
    rw [Submodule.mem_iSup_of_directed F hdir]
    exact exists_congr fun s => mem_leftAnn_span hr
  let _ := hl V
  have hU : @rightAnnihilatorIdeal R _ V (hl V) = U := by
    ext y
    constructor
    · intro hy
      refine (mem_supportCore hl a).mpr fun s => ?_
      apply (isClosedIdeal_iff _).mp
        (show IsClosedIdeal (Ideal.span {s.val}) from by
          simpa using isClosedIdeal_span_finset hl hr hi {s.val}) y
      exact fun z hz => hy z (le_iSup F s hz)
    · intro hy z hz
      have hVz : z ∈ V ↔ ∃ s : S, z * s.val = 0 := by
        rw [Submodule.mem_iSup_of_directed F hdir]
        exact exists_congr fun s => mem_leftAnn_span hr
      obtain ⟨s, hs⟩ := hVz.mp hz
      exact (mem_leftAnn_span hr).mpr hs y ((mem_supportCore hl a).mp hy s)
  have he : leftAnnihilator ((@rightAnnihilatorIdeal R _ V (hl V)) : Set R) = V :=
    SetLike.coe_injective (hd V)
  rw [hU] at he
  rwa [he]

include hl hr hi hd ht hν in
theorem core_leftAnn_le_rightAnn {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i) :
    leftAnnihilator (U : Set R) ≤ @rightAnnihilatorIdeal R _ U (hl U) := by
    intro x hx
    obtain ⟨s, hs⟩ := (mem_leftAnn_core_iff hl hr hi hd a).mp hx
    obtain ⟨t, hto, he⟩ := move_denominator_left hl hr hi hd a ht hν hh ho hh' s.property x
    have htx : t * x = 0 := he.symm.trans hs
    intro u hu
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp
      ((mem_supportCore hl a).mp hu ⟨t, hto⟩)
    rw [mul_assoc, htx, mul_zero]
end AnnihilatorTransport

end DartLean.T102199

/-! ## Splitting the support intersection -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

local notation "S" => Denominator hl a
local notation "U" => supportCore hl a
local notation "P" => ⨅ i : Fin a.indexCount, a.P i
local notation "V" => leftAnnihilator (supportCore hl a : Set R)

include hl hr in
theorem mixed_left_mul (x y : R) :
    H ≤ leftMulPreimage hl (Ideal.span {y}) x ⊔ leftMulPreimage hl (Ideal.span {x}) y := by
  let op : R → Rᵐᵒᵖ := MulOpposite.op
  let unop : Rᵐᵒᵖ → R := MulOpposite.unop
  have huv {z : Rᵐᵒᵖ} {w : R} (hz : z ∈ Ideal.span {op w}) :
      unop z ∈ Ideal.span {w} := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
    have he : w * unop r = unop z := congrArg unop hr
    let _ := hl (Ideal.span {w})
    exact he ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self w)
  apply Ideal.span_le.mpr
  rintro _ ⟨b, c, rfl⟩
  have hr' : P_84.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hl
  have he := commutatorIdeal_le_sup_colon hr hr' (op x) (op y)
    (sub_mul_comm_mem_commutatorIdeal (op c) (op b))
  obtain ⟨r, hrm, s, hsm, hrs⟩ := Submodule.mem_sup.mp he
  exact Submodule.mem_sup.mpr ⟨unop r, huv (Submodule.mem_colon_singleton.mp hrm),
    unop s, huv (Submodule.mem_colon_singleton.mp hsm), congrArg unop hrs⟩

include hr hi ht in
theorem correct_into_core {y x : R} (hy : y ∈ P) (hx : x ∈ H) :
    ∃ t, x - t ∈ P ∧ y * t ∈ U := by
  let F (s : S) := leftMulPreimage hl (Ideal.span {s.val}) y
  have hDir : Directed (· ≥ ·) F := by
    intro s t
    obtain ⟨k, hs, ht'⟩ := denominator_directed hl a s t
    exact ⟨k, fun x hx => hs hx, fun x hx => ht' hx⟩
  have hFc (s : S) : IsClosedIdeal (F s) :=
    IsClosedIdeal.of_mul_mem (by simpa using isClosedIdeal_span_finset hl hr hi {s.val})
      y (fun _ => Iff.rfl)
  have hcP : IsClosedIdeal P := closed_above_intersection hl a ht (le_iInf a.le)
  have hfin (s : S) : x ∈ P ⊔ F s := by
    rw [sup_comm]
    have hle : leftMulPreimage hl (Ideal.span {y}) s.val ≤ P := by
      intro z hz
      apply (Submodule.mem_iInf _).mpr
      intro i
      have hmem : s.val * z ∈ a.P i :=
        (Ideal.span_singleton_le_iff_mem _).mpr ((Submodule.mem_iInf _).mp hy i) hz
      exact (a.prime i _ _ hmem).resolve_left (s.property i)
    exact (sup_le_sup_left hle (F s) : F s ⊔ _ ≤ F s ⊔ P) (mixed_left_mul hl hr y s.val hx)
  obtain ⟨p, hp, t, ht', rfl⟩ := Submodule.mem_sup.mp
    (inter_sup_directed hi F hDir hFc hcP hfin)
  exact ⟨t, by simpa using hp, (mem_supportCore hl a).mpr fun s => (Submodule.mem_iInf F).mp ht' s⟩

include hr hi hd ht hν in
theorem support_split {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i) :
    P = U ⊔ V := by
  let _ := hl U
  have hUP : U ≤ P := (supportCore_le_actual hl a hh hh').trans
    ((actual_le_separated hl hr).trans (le_iInf a.le))
  have hVP : V ≤ P := by
    intro x hx
    obtain ⟨s, hs⟩ := (mem_leftAnn_core_iff hl hr hi hd a).mp hx
    exact (Submodule.mem_iInf _).mpr fun i =>
      (a.prime i _ _ (hs ▸ zero_mem _)).resolve_right (s.property i)
  refine le_antisymm ?_ (sup_le hUP hVP)
  intro x hx
  obtain ⟨t, htP, hxt⟩ := correct_into_core hl hr hi a ht hx hh
  have htS (i) : t ∉ a.P i := fun hti =>
    hh' i (by simpa using (a.P i).add_mem ((Submodule.mem_iInf _).mp htP i) hti)
  obtain ⟨s, hs, hst⟩ := move_denominator_left hl hr hi hd a ht hν hh ho hh' htS x
  rw [hst] at hxt
  obtain ⟨u, hu, he⟩ := divide_supportCore hl hr hi a hxt ⟨s, hs⟩
  have hzero : s * (x - u) = 0 := by
    change s * u = s * x at he
    rw [mul_sub, he, sub_self]
  obtain ⟨t', ht', he'⟩ := move_denominator_right hl hr hi hd a ht hν hh ho hh' hs (x - u)
  exact Submodule.mem_sup.mpr ⟨u, hu, x - u, (mem_leftAnn_core_iff hl hr hi hd a).mpr
    ⟨⟨t', ht'⟩, he'.symm.trans hzero⟩, by abel⟩

include hr hi hd ht hν in
theorem actual_square_sup_core {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i) : D = D * D ⊔ U := by
  let _ := hl P
  let _ := hl H
  let _ := hl D
  let _ := hl U
  have hPP : P * H ≤ P * P ⊔ U := by
    apply Ideal.mul_le.mpr
    intro y hy x hx
    obtain ⟨t, htP, hxt⟩ := correct_into_core hl hr hi a ht hy hx
    refine Submodule.mem_sup.mpr ⟨y * (x - t), Ideal.mul_mem_mul hy htP, y * t, hxt, ?_⟩
    rw [mul_sub, sub_add_cancel]
  obtain ⟨m, hm⟩ := eventual_support_products hl hr hi hd a ht hν hh ho hh'
  have hD (n : ℕ) (hn : m ≤ n) : H ^ n * P = D := (hm n hn).1
  have he : H ^ (m + m) * (P * H) = D := by
    rw [← (show H * P = P * H from by
          simpa [Ideal.IsTwoSided.pow_succ, Submodule.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
            using commute_power_ideal hl hr 1 P),
      ← Ideal.mul_assoc, ← (show H ^ (m + m + 1) = H ^ (m + m) * H from
        Submodule.pow_succ _)]
    exact hD _ (by omega)
  have he' : H ^ (m + m) * (P * P) = D * D := calc
    _ = (H ^ m * H ^ m) * (P * P) := by rw [Ideal.IsTwoSided.pow_add]
    _ = H ^ m * (H ^ m * P) * P := by simp only [Ideal.mul_assoc]
    _ = H ^ m * (P * H ^ m) * P := by rw [commute_power_ideal hl hr m P]
    _ = (H ^ m * P) * (H ^ m * P) := by simp only [Ideal.mul_assoc]
    _ = D * D := by rw [hD m le_rfl]
  refine le_antisymm ?_ (sup_le Ideal.mul_le_right (supportCore_le_actual hl a hh hh'))
  have hle := Ideal.mul_mono (I := H ^ (m + m)) (K := H ^ (m + m)) le_rfl hPP
  rw [he, Ideal.mul_sup, he'] at hle
  exact hle.trans (sup_le_sup_left Ideal.mul_le_right _)

end AnnihilatorTransport

end DartLean.T102199

/-! ## The annihilator and closed envelope of the actual intersection -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)
local notation "W" => leftAnnihilator ((⨅ n : ℕ, commutatorIdeal R ^ n : Ideal R) : Set R)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

include hl hr hi hd ht hν in
theorem mem_actual_leftAnn_iff {h s x : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s) :
    x ∈ W ↔ ∃ n : ℕ, ∀ y ∈ H ^ n, x * y = 0 := by
  constructor
  · intro hx
    by_contra! hne
    have hex (n : ℕ) : ∃ t ∈ H ^ n, x * t = s := by
      obtain ⟨y, hy, hxy⟩ := hne n
      obtain ⟨b, hb⟩ := hs (x * y) hxy
      obtain ⟨c, hc⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr b x
      exact ⟨c * y, (H ^ n).mul_mem_left _ hy, by rw [← mul_assoc, ← hc, mul_assoc, hb]⟩
    obtain ⟨t, _, he⟩ := hex 0
    let I := @rightAnnihilatorIdeal R _ (Ideal.span {x}) (hl _)
    have hD : D ≤ I := fun u hu => (mem_rightAnn_span hl).mpr (hx u hu)
    have htI : t ∈ I := by
      refine (sup_le le_rfl hD) (actual_closed hl hr hi hd a ht hν hh ho fun n => ?_)
      obtain ⟨v, hv, hve⟩ := hex n
      refine Submodule.mem_sup.mpr ⟨t - v, (mem_rightAnn_span hl).mpr ?_, v, hv, by abel⟩
      rw [mul_sub, he, hve, sub_self]
    exact hs0 (he.symm.trans ((mem_rightAnn_span hl).mp htI))
  · rintro ⟨n, hn⟩ y hy
    exact hn y ((Submodule.mem_iInf _).mp hy n)

include hl hr hi hd ht hν in
theorem actual_ann_eq {h : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i) :
    W = @rightAnnihilatorIdeal R _ D (hl D) := by
  have he (x : R) := commute_intersection_left hl hr hi hd a ht hν hh ho x
  let _ := hl D
  ext x
  constructor
  · intro hx y hy
    have hp := Ideal.mul_mem_mul hy (Ideal.mem_span_singleton_self x)
    rw [← he] at hp
    obtain ⟨z, hz, hz'⟩ := (mem_principalCut hr).mp hp
    exact hz'.symm.trans (hx z hz)
  · intro hx y hy
    have hp := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hy
    rw [he] at hp
    obtain ⟨z, hz, hz'⟩ := Ideal.mem_mul_span_singleton.mp hp
    exact hz'.symm.trans (hx z hz)

include hr hi hd ht hν in
theorem actual_envelope {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s) :
    T = @rightAnnihilatorIdeal R _ W (hl W) := by
  ext x
  constructor
  · intro hx y hy
    obtain ⟨n, hn⟩ := (mem_actual_leftAnn_iff hl hr hi hd a ht hν hh ho hs0 hs).mp hy
    exact ((Submodule.mem_iInf _).mp hx n) y
      ((mul_pow_commutatorIdeal_eq_zero_iff hl hr n y).mpr hn)
  · intro hx
    apply (Submodule.mem_iInf _).mpr
    intro n y hy
    exact hx y ((mem_actual_leftAnn_iff hl hr hi hd a ht hν hh ho hs0 hs).mpr
      ⟨n, (mul_pow_commutatorIdeal_eq_zero_iff hl hr n y).mp hy⟩)

include hr hi hd ht hν in
theorem actual_envelope_min {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s)
    {I : Ideal R} (hI : IsClosedIdeal I) (hDI : D ≤ I) : T ≤ I := by
  rw [actual_envelope hl hr hi hd a ht hν hh ho hs0 hs]
  intro x hx
  exact (isClosedIdeal_iff _).mp hI x fun y hy => hx y (leftAnnihilator_antitone hDI hy)

end AnnihilatorTransport

end DartLean.T102199

/-! ## Closedness of the annihilator of the common core -/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace AnnihilatorTransport

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n

variable (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R) (hd : P_91.left R)

local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)
local notation "W" => leftAnnihilator ((⨅ n : ℕ, commutatorIdeal R ^ n : Ideal R) : Set R)

variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))
variable (ht : ∀ n : ℕ, ∀ I : Ideal R,
  doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
variable {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)

local notation "U" => supportCore hl a
local notation "P" => ⨅ i : Fin a.indexCount, a.P i
local notation "V" => leftAnnihilator (supportCore hl a : Set R)

include hr hi hd ht hν in
theorem leftAnn_support_le_core {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i)
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s) :
    leftAnnihilator ((P : Ideal R) : Set R) ≤ U := by
  let _ := hl H
  let _ := hl W
  let _ := hl P
  obtain ⟨m, hm⟩ := eventual_support_products hl hr hi hd a ht hν hh ho hh'
  have hann (n : ℕ) (hn : m ≤ n) : @rightAnnihilatorIdeal R _ (W * H ^ n) (hl _) = P := by
    ext x
    constructor
    · intro hx
      apply (Submodule.mem_iInf _).mpr
      intro i
      have hhpow (k : ℕ) : h ^ k ∈ H ^ k := by
        induction k with
        | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k ih => rw [pow_succ', Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hh ih
      have havoid (k : ℕ) : h ^ k ∉ a.P i := by
        induction k with
        | zero =>
          intro hone
          exact hh' i (by simpa using (a.P i).mul_mem_left h hone)
        | succ k ih => rw [pow_succ]; exact fun hm => (a.prime i _ _ hm).elim ih (hh' i)
      have hT : h ^ n * x ∈ T := by
        rw [actual_envelope hl hr hi hd a ht hν hh ho hs0 hs]
        intro w hw
        rw [← mul_assoc]
        exact hx _ (Ideal.mul_mem_mul hw (hhpow n))
      exact (a.prime i _ _ (a.le i hT)).resolve_left (havoid n)
    · intro hx y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro w hw z hz
        rw [mul_assoc]
        apply hw
        rw [← (hm n hn).1]
        exact Ideal.mul_mem_mul hz hx
      · intro x y hx hy
        rw [add_mul, hx, hy, zero_add]
  have hleft (n : ℕ) (hn : m ≤ n) : leftAnnihilator ((P : Ideal R) : Set R) = W * H ^ n := by
    rw [← hann n hn]
    exact SetLike.coe_injective (hd (W * H ^ n))
  intro x hx
  refine (mem_supportCore hl a).mpr fun t => ?_
  obtain ⟨n, hn⟩ := cofinal_denominator hl hr hi hd a ht hν hh ho hh' t.property
  have hk : H ^ max n m ≤ Ideal.span {t.val} ⊔ D :=
    (Ideal.pow_le_pow_right (le_max_left _ _)).trans hn
  rw [hleft (max n m) (le_max_right n m)] at hx
  have hle : W * H ^ max n m ≤ Ideal.span {t.val} :=
    (Ideal.mul_mono le_rfl hk).trans (by
      rw [Ideal.mul_sup]
      apply sup_le Ideal.mul_le_right
      exact Ideal.mul_le.mpr fun w hw z hz => by
        have hzero : w * z = 0 := hw z hz
        rw [hzero]
        exact zero_mem _)
  exact hle hx

include hr hi hd ht hν in
theorem core_ann_closed {h s : R} (hh : h ∈ H) (ho : ∀ i, ν h ∉ a.P i)
    (hh' : ∀ i, h ∉ a.P i)
    (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ b : R, b * t = s) :
    V = @rightAnnihilatorIdeal R _ U (hl U) ∧ U ⊓ V ≤ W := by
  have hVU := core_leftAnn_le_rightAnn hl hr hi hd a ht hν hh ho hh'
  have hUD := supportCore_le_actual hl a hh hh'
  have hDP : D ≤ P := (actual_le_separated hl hr).trans (le_iInf a.le)
  have hsplit := support_split hl hr hi hd a ht hν hh ho hh'
  have hWV : W ≤ V := leftAnnihilator_antitone hUD
  have hPr : @rightAnnihilatorIdeal R _ U (hl U) ≤ P := by
    intro x hx
    apply (isClosedIdeal_iff P).mp (closed_above_intersection hl a ht (le_iInf a.le)) x
    exact fun y hy => hx y (leftAnn_support_le_core hl hr hi hd a ht hν hh ho hh' hs0 hs hy)
  have hann {u : R} (hu : u ∈ U) (hu' : u ∈ @rightAnnihilatorIdeal R _ U (hl U)) : u ∈ W := by
    rw [actual_ann_eq hl hr hi hd a ht hν hh ho]
    intro d dh
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (hsplit ▸ hDP dh)
    rw [add_mul, hu' p hp, hq u hu, zero_add]
  refine ⟨le_antisymm hVU ?_, fun x hx => hann hx.1 (hVU hx.2)⟩
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsplit ▸ hPr hx)
  exact add_mem (hWV (hann hu (add_mem_cancel_right (hVU hv) |>.mp hx))) hv

end AnnihilatorTransport

end DartLean.T102199

/-! ## Denominators at individual supports and in the core quotient -/

namespace DartLean.T102199.AnnihilatorTransport

universe u

variable {R : Type u} [Ring R]
variable {hl : P_84.left R} {hr : P_84.right R} {hi : P_80.left R} {hd : P_91.left R}
variable (a : SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (commutatorIdeal R ^ n)))

local notation "H" => commutatorIdeal R
local notation "D" => ⨅ n : ℕ, commutatorIdeal R ^ n
local notation "T" => ⨅ n : ℕ, doubleRightAnnihilator hl (commutatorIdeal R ^ n)
local notation "U" => supportCore hl a
local notation "V" => leftAnnihilator (supportCore hl a : Set R)
local notation "P" => ⨅ i : Fin a.indexCount, a.P i

variable
  (ht : ∀ n : ℕ, ∀ I : Ideal R,
    doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤ I → IsClosedIdeal I)
  {ν : R → R} (hν : ∀ x z, z * ν x = 0 ↔ x * z = 0)
  {h : R} (hh : h ∈ commutatorIdeal R) (ho : ∀ i, ν h ∉ a.P i) (hh' : ∀ i, h ∉ a.P i)

/-- The complement of one completely prime support. -/
def localDenominators (i : Fin a.indexCount) : Submonoid R where
  carrier := {t | t ∉ a.P i}
  one_mem' hi := a.avoid i (by simpa using (a.P i).mul_mem_left a.h hi)
  mul_mem' hs ht hp := (a.prime i _ _ hp).elim hs ht

/-- The common principal core for the complement of a single support. -/
def localCore (i : Fin a.indexCount) : Ideal R :=
  ⨅ t : localDenominators a i, Ideal.span {t.val}

theorem localCore_le (i : Fin a.indexCount) : localCore a i ≤ U := by
  intro x hx
  refine (mem_supportCore hl a).mpr fun t => ?_
  exact (Submodule.mem_iInf _).mp hx (⟨t.val, t.property i⟩ : localDenominators a i)

include hr hi ht in
theorem correct_into_localCore (i : Fin a.indexCount) {y x : R}
    (hy : y ∈ a.P i) (hx : x ∈ H) :
    ∃ t, x - t ∈ a.P i ∧ y * t ∈ localCore a i := by
  let E := localDenominators a i
  let F (s : E) := leftMulPreimage hl (Ideal.span {s.val}) y
  have hDir : Directed (· ≥ ·) F := by
    intro s t
    have e : (Ideal.span {s.val * t.val} : Ideal R) = Ideal.span {s.val} * Ideal.span {t.val} :=
      (span_mul hl s.val t.val).symm
    let _ := hl (Ideal.span {s.val})
    refine ⟨s * t, ?_, ?_⟩
    · intro z hz
      change y * z ∈ Ideal.span {s.val * t.val} at hz
      rw [e] at hz
      exact (Ideal.mul_le_left (I := Ideal.span {s.val}) (J := Ideal.span {t.val})) hz
    · intro z hz
      change y * z ∈ Ideal.span {s.val * t.val} at hz
      rw [e] at hz
      exact (Ideal.mul_le_right (I := Ideal.span {s.val}) (J := Ideal.span {t.val})) hz
  have hFc (s : E) : IsClosedIdeal (F s) :=
    IsClosedIdeal.of_mul_mem (by simpa using isClosedIdeal_span_finset hl hr hi {s.val})
      y (fun _ => Iff.rfl)
  have hc : IsClosedIdeal (a.P i) := closed_above_intersection hl a ht (a.le i)
  have hfin (s : E) : x ∈ a.P i ⊔ F s := by
    rw [sup_comm]
    have hle : leftMulPreimage hl (Ideal.span {y}) s.val ≤ a.P i := by
      intro z hz
      have hm : s.val * z ∈ a.P i := (Ideal.span_singleton_le_iff_mem _).mpr hy hz
      exact (a.prime i _ _ hm).resolve_left s.property
    exact (sup_le_sup_left hle (F s) : F s ⊔ _ ≤ F s ⊔ a.P i) (mixed_left_mul hl hr y s.val hx)
  obtain ⟨p, hp, t, ht', rfl⟩ := Submodule.mem_sup.mp
    (inter_sup_directed hi F hDir hFc hc hfin)
  exact ⟨t, by simpa using hp, (Submodule.mem_iInf _).mpr fun s => (Submodule.mem_iInf F).mp ht' s⟩

instance : (V).IsTwoSided := hl V

local notation "L" => R ⧸ V
local notation "q" => Ideal.Quotient.mk V

/-- The core viewed as an ideal in the quotient by its annihilator. -/
def quotientCore : Ideal L := Ideal.map q U

/-- The completely prime supports viewed in the quotient by the core annihilator. -/
def quotientSupport (i : Fin a.indexCount) : Ideal L := (a.P i).map q

local notation "B" => quotientCore a
local notation "Q" => quotientSupport a

include hr hi hd in
theorem core_ann_le_support (i : Fin a.indexCount) : V ≤ a.P i := by
  intro x hx
  obtain ⟨s, hs⟩ := (mem_leftAnn_core_iff hl hr hi hd a).mp hx
  exact (a.prime i _ _ (hs ▸ zero_mem _)).resolve_right (s.property i)

include hr hi hd in
theorem mk_mem_quotientSupport (i : Fin a.indexCount) (x : R) : q x ∈ Q i ↔ x ∈ a.P i := by
  change x ∈ Ideal.comap q ((a.P i).map q) ↔ _
  rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.mpr (core_ann_le_support (hr := hr) (hi := hi) (hd := hd) a i)]

theorem quotientDuo : P_84.left L := by
  apply (P_84_iff L).mpr
  intro x y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := (P_84_iff R).mp hl x y
  exact ⟨q z, by simpa only [map_mul] using congrArg q hz⟩

theorem mem_quotientCore {x : L} : x ∈ B ↔ ∃ u ∈ U, q u = x :=
  Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective

include hr hi hd ht hν hh ho hh' in
theorem comap_quotientCore : Ideal.comap q B = P := by
  rw [quotientCore, Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  exact (support_split hl hr hi hd a ht hν hh ho hh').symm

include hr hi hd ht hν hh ho hh' in
theorem comap_quotientCore_closed : IsClosedIdeal (Ideal.comap q B) := by
  rw [comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
  exact closed_above_intersection hl a ht (le_iInf a.le)

include hr hi hd in
theorem quotient_right_regular {s : R} (hs : ∀ i, s ∉ a.P i) (x : L)
    (hx : x * q s = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : x * s ∈ V := (Ideal.Quotient.eq_zero_iff_mem).mp (by rwa [map_mul])
  obtain ⟨t, hst⟩ := (mem_leftAnn_core_iff hl hr hi hd a).mp he
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  exact (mem_leftAnn_core_iff hl hr hi hd a).mpr
    ⟨Denominator.mul hl a ⟨s, hs⟩ t, by simpa [Denominator.mul, mul_assoc] using hst⟩

include hr hi hd ht hν hh ho hh' in
theorem quotient_left_regular {s : R} (hs : ∀ i, s ∉ a.P i) (x : L)
    (hx : q s * x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, hto, he⟩ := move_denominator_right hl hr hi hd a ht hν hh ho hh' hs x
  apply quotient_right_regular (hr := hr) (hi := hi) (hd := hd) a hto (q x)
  have heq : q (s * x) = q (x * t) := congrArg q he
  rwa [map_mul, map_mul, hx, eq_comm] at heq

include hr in
theorem quotient_move_right (x y : L) : ∃ z, x * y = y * z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr x y
  exact ⟨q z, by simpa only [map_mul] using congrArg q hz⟩

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_commute (x : L) : Ideal.span {x} * B = B * Ideal.span {x} := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hDP : D ≤ P := (actual_le_separated hl hr).trans (le_iInf a.le)
  have hm : Ideal.map q D = B := by
    apply le_antisymm _
      (Ideal.map_mono (supportCore_le_actual hl a hh hh'))
    change Ideal.map q D ≤ B
    rw [Ideal.map_le_iff_le_comap, comap_quotientCore (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh']
    exact hDP
  let _ := hl D
  let _ := quotientDuo a B
  have he := commute_intersection_left hl hr hi hd a ht hν hh ho x
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro w hw b hb
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [← hm] at hb
    obtain ⟨d, hdD, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hb
    have hxd : x * d ∈ Ideal.span {x} * D :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hdD
    rw [he] at hxd
    obtain ⟨v, hv, hve⟩ := Ideal.mem_mul_span_singleton.mp hxd
    have hvB : q v ∈ B := hm ▸ Ideal.mem_map_of_mem q hv
    have hvq := congrArg q hve
    rw [map_mul, map_mul] at hvq
    rw [mul_assoc, ← hvq, ← mul_assoc]
    exact Ideal.mul_mem_mul ((B).mul_mem_left _ hvB) (Ideal.mem_span_singleton_self _)
  · apply Ideal.mul_le.mpr
    intro b hb w hw
    -- Use a right multiple representation of a member of the principal ideal.
    obtain ⟨l, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    obtain ⟨r, hre⟩ := quotient_move_right (hr := hr) a l (q x)
    rw [hre, ← mul_assoc]
    have hbw : b * q x ∈ Ideal.span {q x} * B := by
      rw [← hm] at hb
      obtain ⟨d, hdD, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hb
      have hdx : d * x ∈ D * Ideal.span {x} :=
        Ideal.mul_mem_mul hdD (Ideal.mem_span_singleton_self _)
      rw [← he] at hdx
      obtain ⟨v, hv, hve⟩ := (mem_principalCut hr).mp hdx
      have hvB : q v ∈ B := hm ▸ Ideal.mem_map_of_mem q hv
      have hvq := congrArg q hve
      rw [map_mul, map_mul] at hvq
      rw [← hvq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hvB
    let _ := quotientDuo a (Ideal.span {q x} * B)
    exact Ideal.mul_mem_right _ _ hbw

include hr hi in
theorem quotientCore_divide_left {x : L} (hx : x ∈ B) {s : R}
    (hs : ∀ i, s ∉ a.P i) : ∃ y ∈ B, q s * y = x := by
  obtain ⟨u, hu, rfl⟩ := (mem_quotientCore a).mp hx
  obtain ⟨v, hv, he⟩ := divide_supportCore hl hr hi a hu ⟨s, hs⟩
  exact ⟨q v, Ideal.mem_map_of_mem q hv, by simpa only [map_mul] using congrArg q he⟩

include hr hi hd ht hν hh ho hh' in
theorem quotientCore_divide_right {x : L} (hx : x ∈ B) {s : R}
    (hs : ∀ i, s ∉ a.P i) : ∃ y ∈ B, y * q s = x := by
  obtain ⟨y, hy, he⟩ := quotientCore_divide_left (hr := hr) (hi := hi) a hx hs
  have hm : x ∈ Ideal.span {q s} * B := he ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy
  rw [quotientCore_commute (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'] at hm
  let _ := quotientDuo a B
  exact Ideal.mem_mul_span_singleton.mp hm

include hr hi hd in
theorem quotientSupport_prime (i : Fin a.indexCount) (x y : L)
    (hxy : x * y ∈ Q i) : x ∈ Q i ∨ y ∈ Q i := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i
  rw [← map_mul, he] at hxy
  rw [he, he]
  exact a.prime i _ _ hxy

/-- The elements killed on the right by a denominator at one support. -/
def quotientSupportTorsion (i : Fin a.indexCount) : Ideal L where
  carrier := {x | ∃ s ∉ Q i, x * s = 0}
  zero_mem' := ⟨q a.h, fun hh => a.avoid i
    ((mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i a.h).mp hh), zero_mul _⟩
  add_mem' := by
    rintro x y ⟨s, hs, hxs⟩ ⟨t, ht, hyt⟩
    obtain ⟨w, hw⟩ := quotient_move_right (hr := hr) a s t
    refine ⟨s * t, fun he => (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a i _ _ he).elim hs ht, ?_⟩
    rw [add_mul, ← mul_assoc x, hxs, zero_mul, zero_add, hw, ← mul_assoc, hyt, zero_mul]
  smul_mem' r x := by
    rintro ⟨s, hs, hxs⟩
    exact ⟨s, hs, by change (r * x) * s = 0; rw [mul_assoc, hxs, mul_zero]⟩

local notation "A" => quotientSupportTorsion (hr := hr) (hi := hi) (hd := hd) a

include hr hi hd in
theorem quotientSupportTorsion_le (i : Fin a.indexCount) : A i ≤ Q i := by
  rintro x ⟨s, hs, hxs⟩
  exact (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a i _ _ (hxs ▸ zero_mem _)).resolve_right hs

include hr hi hd ht hν hh ho hh' in
theorem quotientSupport_split (i : Fin a.indexCount) : Q i = B ⊔ A i := by
  refine le_antisymm ?_ (sup_le (Ideal.map_mono ?_) (quotientSupportTorsion_le a i))
  · intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have he := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i
    obtain ⟨t, htt, hyt⟩ := correct_into_localCore (hr := hr) (hi := hi) a ht i ((he y).mp hy) hh
    have hto : t ∉ a.P i := fun hm =>
      hh' i (by simpa using (a.P i).add_mem htt hm)
    have hm : q y * q t ∈ Ideal.span {q t} * B := by
      obtain ⟨v, hv, htv⟩ := divide_principal_intersection hl hr hi
        (E := localDenominators a i) hyt ⟨t, hto⟩
      change t * v = y * t at htv
      rw [← map_mul, ← htv, map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_map_of_mem q (localCore_le a i hv))
    rw [quotientCore_commute (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh'] at hm
    let _ := quotientDuo a B
    obtain ⟨b, hb, hbt⟩ := Ideal.mem_mul_span_singleton.mp hm
    refine Submodule.mem_sup.mpr ⟨b, hb, q y - b, ⟨q t, (he t).not.mpr hto, ?_⟩, by abel⟩
    rw [sub_mul, hbt, sub_self]
  · exact (supportCore_le_actual hl a hh hh').trans ((actual_le_separated hl hr).trans (a.le i))

include hr hi hd in
theorem quotientSupport_proper (i : Fin a.indexCount) : (1 : L) ∉ Q i := by
  rw [← map_one q, mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a]
  exact (localDenominators a i).one_mem

include hr hi hd in
theorem quotientSupport_incomparable (i j : Fin a.indexCount) (hne : i ≠ j) : ¬ Q i ≤ Q j := by
  intro hij
  apply a.incomparable i j hne
  intro x hx
  have he := mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a
  exact (he j x).mp (hij ((he i x).mpr hx))

include hr hi hd in
theorem adjust_quotient_denominator {I : Ideal L} {s : L}
    (hs : ∀ i, s ∈ Q i → ¬ I ≤ Q i) :
    ∃ t, (∀ i, t ∉ Q i) ∧ t - s ∈ I :=
  avoid_prime_family (quotientDuo a) Q
    (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a)
    (quotientSupport_proper (hr := hr) (hi := hi) (hd := hd) a)
    (quotientSupport_incomparable (hr := hr) (hi := hi) (hd := hd) a) hs

include hr hi hd in
theorem quotientSupportTorsion_joint {x : L} (hx : ∀ i, x ∈ A i) : x = 0 := by
  let I := @rightAnnihilatorIdeal L _ (Ideal.span {x}) (quotientDuo a _)
  have he (y : L) : y ∈ I ↔ x * y = 0 := mem_rightAnn_span (quotientDuo a)
  have hI (i : Fin a.indexCount) : ¬ I ≤ Q i := by
    obtain ⟨s, hs, hxs⟩ := hx i
    exact fun h => hs (h ((he s).mpr hxs))
  obtain ⟨t, hto, htI⟩ := adjust_quotient_denominator (hr := hr) (hi := hi) (hd := hd)
    a (I := I) (s := 0) fun i _ => hI i
  rw [sub_zero] at htI
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  apply quotient_right_regular (hr := hr) (hi := hi) (hd := hd) a _ x ((he _).mp htI)
  exact fun i hm => hto i ((mk_mem_quotientSupport (hr := hr) (hi := hi) (hd := hd) a i t).mpr hm)

include hr hi hd ht hν hh ho hh' in
theorem quotientSupportTorsion_incomparable (i j : Fin a.indexCount) (hne : i ≠ j) :
    ¬ A i ≤ Q j := by
  intro hij
  apply quotientSupport_incomparable (hr := hr) (hi := hi) (hd := hd) a i j hne
  rw [quotientSupport_split (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' i]
  exact sup_le (Ideal.map_mono ((supportCore_le_actual hl a hh hh').trans
    ((actual_le_separated hl hr).trans (a.le j)))) hij

include hr hi hd ht hν hh ho hh' in
theorem exists_support_separator (i : Fin a.indexCount) :
    ∃ d : L, d ∉ Q i ∧ ∀ j, j ≠ i → d ∈ A j := by
  classical
  have aux (F : Finset (Fin a.indexCount)) (hiF : i ∉ F) :
      ∃ d : L, d ∉ Q i ∧ ∀ j ∈ F, d ∈ A j := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, quotientSupport_proper (hr := hr) (hi := hi) (hd := hd) a i, by simp⟩
    | insert j F hj ih =>
      have hji : j ≠ i := fun h => hiF (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨x, hx, hxo⟩ := not_le_iff_exists_mem_notMem.mp
        (quotientSupportTorsion_incomparable (hr := hr) (hi := hi) (hd := hd) a ht hν hh ho hh' j i hji)
      obtain ⟨y, hyo, hy⟩ := ih fun h => hiF (Finset.mem_insert_of_mem h)
      refine ⟨x * y, fun hm => (quotientSupport_prime (hr := hr) (hi := hi) (hd := hd) a i _ _ hm).elim hxo hyo, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · let _ := quotientDuo a (A k)
        exact (A k).mul_mem_right _ hx
      · exact (A k).mul_mem_left _ (hy k hk)
  obtain ⟨d, hdo, hsep⟩ := aux (Finset.univ.erase i) (Finset.notMem_erase _ _)
  exact ⟨d, hdo, fun j hj => hsep j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)⟩

include hr hi hd in
theorem support_separator_mul_zero {i : Fin a.indexCount} {d x : L}
    (hsep : ∀ j, j ≠ i → d ∈ A j) (hx : x ∈ A i) : d * x = 0 := by
  apply quotientSupportTorsion_joint (hr := hr) (hi := hi) (hd := hd) a
  intro j
  by_cases hji : j = i
  · subst j
    exact (A i).mul_mem_left _ hx
  · let _ := quotientDuo a (A j)
    exact (A j).mul_mem_right _ (hsep j hji)

end DartLean.T102199.AnnihilatorTransport
