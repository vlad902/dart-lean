module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_121
public import DartLean.Slop.RingTheorems.T_100664

import DartLean.Slop.Socle.SocleAtom
import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace DartLean

/-! # Same-side serial dual rings are CS

The socle is essential by the serial–Kasch theorem. If a summand containing `N`
has a nonzero submodule disjoint from `N`, its minimal left ideal is detected by
right multiplication by an element annihilating `N`. Project this map to a
uniserial column. The column of the source with largest image maps injectively:
a minimal element detected by the map lifts to a minimal element there, and
uniseriality then rules out a nonzero kernel on that column. Removing this
column replaces the summand by the kernel, with one fewer uniserial column.
This is a direct proof; no published source is known.
-/

open ContKasch
open NoethSerial (CU)

private abbrev column {R : Type*} [Ring R] (e : R) : Ideal R := Ideal.span {e}

variable {R : Type*} [Ring R] {ι : Type*}

private theorem sum_mul_column (s : Finset ι) (a : ι → R)
    (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0)
    {j : ι} (hj : j ∈ s) : (∑ i ∈ s, a i) * a j = a j := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j hj
    (fun i hi hij => horth i hi j hj hij), (hidem j hj).eq]

private theorem mul_sum_column (s : Finset ι) (a : ι → R)
    (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0)
    {j : ι} (hj : j ∈ s) : a j * (∑ i ∈ s, a i) = a j := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j hj
    (fun i hi hij => horth j hj i hi hij.symm), (hidem j hj).eq]

private theorem sum_idempotent (s : Finset ι) (a : ι → R)
    (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0) :
    IsIdempotentElem (∑ i ∈ s, a i) := by
  change (∑ i ∈ s, a i) * (∑ i ∈ s, a i) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hj => sum_mul_column s a hidem horth hj

private theorem remove_column (s : Finset ι) (a : ι → R) {b k : R}
    (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0)
    (hchain : ∀ i ∈ s, CU (a i))
    (hkb : b * k = b) (hk : CU k)
    {x : R} (hx : IsMinElt x) (hxe : x * (∑ i ∈ s, a i) = x) (hxb : x * b ≠ 0) :
    ∃ j ∈ s, ∃ d : R, let e := ∑ i ∈ s, a i
      d * b = e * b ∧ (∀ z : R, z * a j = z → z * b = 0 → z = 0) ∧
      d * a j = d ∧ a j * d = a j ∧ e * d = d := by
  classical
  have hfixed (i : ι) : (a i * b) * k = a i * b := by rw [mul_assoc, hkb]
  have hxsum : ∑ i ∈ s, x * a i * b = x * b := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hxe]
  obtain ⟨i, hi, hib⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxsum.symm ▸ hxb)
  obtain ⟨j, hj, hmax⟩ := s.exists_maximalFor (fun j => column (a j * b)) ⟨i, hi⟩
  have hle (l : ι) (hl : l ∈ s) : column (a l * b) ≤ column (a j * b) := by
    have hspan {p q : R} (hpq : p ∈ column q) : column p ≤ column q :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpq)
    rcases hk (a l * b) (a j * b) (hfixed l) (hfixed j) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hspan (Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩)
    · exact hmax hl (hspan (Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle i hi (Ideal.mem_span_singleton_self _))
  have hvb : (x * r * a j) * b = x * a i * b := by
    simp only [mul_assoc, hr]
  have hvb0 : (x * r * a j) * b ≠ 0 := hvb.symm ▸ hib
  have hv : IsMinElt (x * r * a j) := by
    rw [mul_assoc]
    exact hx.mul_right (fun h => hvb0 (by rw [mul_assoc x r, h, zero_mul]))
  have hinj (z : R) (hzj : z * a j = z) (hzb : z * b = 0) : z = 0 := by
    by_contra hz
    obtain ⟨v, hvz⟩ := SerialKaschSocle.exists_mul_eq_of_chain (hchain j hj)
      hv (by rw [mul_assoc, (hidem j hj).eq]) hz hzj
    exact hvb0 (by rw [← hvz, mul_assoc, hzb, mul_zero])
  have hsum : (∑ l ∈ s, a l) * b ∈ column (a j * b) := by
    rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun l hl => hle l hl (Ideal.mem_span_singleton_self _)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hsum
  let e := ∑ l ∈ s, a l
  have he := sum_idempotent s a hidem horth
  let d := e * t * a j
  have hdb : d * b = e * b := by
    dsimp [d]
    rw [mul_assoc, mul_assoc, ht, ← mul_assoc, he.eq]
  have hdj : d * a j = d := by dsimp [d]; rw [mul_assoc, (hidem j hj).eq]
  refine ⟨j, hj, d, hdb, hinj, hdj, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply hinj
    · rw [sub_mul, mul_assoc, hdj, (hidem j hj).eq]
    · rw [sub_mul, mul_assoc, hdb, ← mul_assoc, mul_sum_column s a hidem horth hj, sub_self]
  · dsimp [d]; rw [← mul_assoc e, ← mul_assoc e, he.eq]

private theorem erase_decomposition [DecidableEq ι] (s : Finset ι) (a : ι → R)
    {j : ι} (hj : j ∈ s) {d : R} (hdj : d * a j = d) (hjd : a j * d = a j)
    (hed : (∑ i ∈ s, a i) * d = d)
    (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
    (horth : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → a i * a l = 0)
    (hchain : ∀ i ∈ s, CU (a i)) :
    let a' := fun i => a i - a i * d
    (∑ i ∈ s.erase j, a' i) = (∑ i ∈ s, a i) - d ∧
    (∀ i ∈ s.erase j, IsIdempotentElem (a' i)) ∧
    (∀ i ∈ s.erase j, ∀ l ∈ s.erase j, i ≠ l → a' i * a' l = 0) ∧
    (∀ i ∈ s.erase j, CU (a' i)) := by
  let a' := fun i => a i - a i * d
  have hsum : ∑ i ∈ s.erase j, a' i = (∑ i ∈ s, a i) - d := by
    have hzero : a' j = 0 := by simp [a', hjd]
    rw [← zero_add (∑ i ∈ s.erase j, a' i), ← hzero, Finset.add_sum_erase s a' hj]
    simp only [a', Finset.sum_sub_distrib, ← Finset.sum_mul, hed]
  have hda (l : ι) (hl : l ∈ s.erase j) : d * a l = 0 := by
    calc d * a l = d * (a j * a l) := by rw [← mul_assoc, hdj]
      _ = 0 := by rw [horth j hj l (Finset.mem_of_mem_erase hl)
        (Finset.ne_of_mem_erase hl).symm, mul_zero]
  have ha'a (i l : ι) (hl : l ∈ s.erase j) : a' i * a l = a i * a l := by
    simp [a', sub_mul, mul_assoc, hda l hl]
  have hprod (i l : ι) (hl : l ∈ s.erase j) :
      a' i * a' l = a i * a l - a i * a l * d := by
    change a' i * (a l - a l * d) = _
    rw [mul_sub, ← mul_assoc, ha'a i l hl]
  refine ⟨hsum, ?_, ?_, ?_⟩
  · intro i hi
    change a' i * a' i = a' i
    rw [hprod i i hi, (hidem i (Finset.mem_of_mem_erase hi)).eq]
  · intro i hi l hl hil
    change a' i * a' l = 0
    rw [hprod i l hl, horth i (Finset.mem_of_mem_erase hi) l (Finset.mem_of_mem_erase hl) hil,
      zero_mul, sub_self]
  · intro i hi u v hu hv
    have hi' := (hidem i (Finset.mem_of_mem_erase hi)).eq
    have hfix (z : R) : (z * a i) * a i = z * a i := by rw [mul_assoc, hi']
    have htransport (z w r : R) (hz : z * a' i = z) (hw : w * a' i = w)
        (h : z * a i = r * (w * a i)) : z = r * w := by
      have hmul (p : R) : p * a' i = p * a i - p * a i * d := by
        change p * (a i - a i * d) = _
        rw [mul_sub, mul_assoc]
      calc z = z * a' i := hz.symm
        _ = r * (w * a' i) := by rw [hmul z, hmul w, h, mul_sub, mul_assoc]
        _ = r * w := congrArg (r * ·) hw
    rcases hchain i (Finset.mem_of_mem_erase hi) _ _ (hfix u) (hfix v) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, htransport u v r hu hv hr⟩
    · exact Or.inr ⟨r, htransport v u r hv hu hr⟩

/-- A left serial, left dual ring is left CS. -/
@[dart_ring_theorem]
theorem T_101461 : P_77.left R ∧ P_91.left R → P_110.left R := by
  classical
  rintro ⟨hserial, hdual⟩ N _
  have hsoc : IsEssential (Ring.socle R) := T_100664 ⟨hserial, T_121 hdual⟩
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := hserial
  obtain ⟨s, a, ha, hidem, hsum⟩ := exists_idempotents_of_iSupIndep hindep hsup
  have hcu (i : ι) : CU (a i) := SerialKaschSocle.chain_of_le (ha i) (hchain i)
  have horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0 := by
    intro i hi j hj hij
    have hz : ∑ l ∈ s.erase i, a i * a l = 0 := by
      apply add_left_cancel (a := a i)
      calc a i + ∑ l ∈ s.erase i, a i * a l =
          a i * a i + ∑ l ∈ s.erase i, a i * a l := by rw [(hidem i hi).eq]
        _ = a i + 0 := by
          rw [Finset.add_sum_erase s (fun l => a i * a l) hi,
            ← Finset.mul_sum, hsum, mul_one, add_zero]
    exact eq_zero_of_sum_eq_zero_of_iSupIndep hindep
      (fun l _ => (f l).mul_mem_left _ (ha l)) hz (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  have descend (n : ℕ) (t : Finset ι) (c : ι → R) (ht : t.card = n)
      (hc : ∀ i ∈ t, IsIdempotentElem (c i))
      (ho : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → c i * c j = 0)
      (hu : ∀ i ∈ t, CU (c i)) (hN : N ≤ column (∑ i ∈ t, c i)) :
      ∃ D : Ideal R, (∃ D' : Ideal R, IsCompl D D') ∧ IsEssentialIn N D := by
    induction n using Nat.strong_induction_on generalizing t c with
    | ind n ih =>
      let e := ∑ i ∈ t, c i
      have he := sum_idempotent t c hc ho
      by_cases hess : IsEssentialIn N (column e)
      · exact ⟨column e, ⟨_, isCompl_span_singleton_idempotent he⟩, hess⟩
      · have hnot : ¬ ∀ K : Ideal R, K ≤ column e → K ≠ ⊥ → N ⊓ K ≠ ⊥ :=
          fun h => hess ⟨hN, h⟩
        push Not at hnot
        obtain ⟨K, hKe, hK, hNK⟩ := hnot
        obtain ⟨A, hA, hAK⟩ := SocleAtom.exists_isAtom_le_of_le_socle
          (inf_le_left : Ring.socle R ⊓ K ≤ _) (hsoc K hK)
        obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
        have hxK : x ∈ K := (hAK hxA).2
        have hxN : x ∉ N := by
          intro hxN
          have hm : x ∈ N ⊓ K := ⟨hxN, hxK⟩
          rw [hNK, Submodule.mem_bot] at hm
          exact hx0 hm
        have hdetect : ¬ ∀ y : R, (∀ z ∈ N, z * y = 0) → x * y = 0 := by
          intro hx
          exact hxN (show x ∈ (N : Set R) from hdual N ▸ hx)
        push Not at hdetect
        obtain ⟨y, hy, hxy⟩ := hdetect
        have hxySum : ∑ k ∈ s, x * (y * a k) = x * y := by
          simp only [← Finset.mul_sum, hsum, mul_one]
        obtain ⟨k, hk, hxyk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxySum.symm ▸ hxy)
        let b := y * a k
        have hbk : b * a k = b := by dsimp [b]; rw [mul_assoc, (hidem k hk).eq]
        obtain ⟨j, hj, d, hdb, hinj, hdj, hjd, hed⟩ := remove_column t c hc ho hu hbk (hcu k)
          (isMinElt_of_isAtom hA hxA hx0) ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
            (hKe hxK)) hxyk
        obtain ⟨hs, hci, hoi, hui⟩ := erase_decomposition t c hj hdj hjd hed hc ho hu
        have hlt : (t.erase j).card < n := ht ▸ Finset.card_erase_lt_of_mem hj
        apply ih _ hlt (t.erase j) (fun i => c i - c i * d) rfl hci hoi hui
        have he' := sum_idempotent _ _ hci hoi
        intro z hz
        apply (TauCeti.mem_span_singleton_iff_mul_eq_self he').mpr
        have hze : z * e = z := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN hz)
        have hzd : z * d = 0 := hinj _ (by rw [mul_assoc, hdj]) (by
          rw [mul_assoc, hdb, ← mul_assoc, hze]
          dsimp [b]
          rw [← mul_assoc, hy z hz, zero_mul])
        rw [hs, mul_sub, hze, hzd, sub_zero]
  exact descend s.card s a rfl hidem horth (fun i _ => hcu i) (by
    rw [hsum]
    exact fun z _ => Ideal.mem_span_singleton'.mpr ⟨z, mul_one z⟩)

/-- A right serial, right dual ring is right CS. -/
theorem T_101461_right : P_77.right R ∧ P_91.right R → P_110.right R :=
  T_101461 (R := Rᵐᵒᵖ)

end DartLean
