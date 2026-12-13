module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingTheorems.T_118
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_151
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Left Bézout rings with DCC on left annihilators have finite left uniform dimension

The quotient acting faithfully on a left ideal inherits DCC on left annihilators and is
directly finite. If a cyclic left ideal and a nonzero left ideal are disjoint, the
annihilator of the cyclic generator cannot kill the other ideal. Indeed, principalizing
the sum of two disjoint cyclics and projecting the new generator to the two summands
would otherwise contradict direct finiteness of the quotient. One can thus adjoin a
point from a fresh summand of an independent family to strictly shrink the point
annihilator, ruling out an infinite independent family.

This is a proof developed for the project; no published source is known for the exact
implication.
-/

namespace DartLean.BezoutAnnihilator

open T_120
open scoped Pointwise

variable {R : Type*} [Ring R]

theorem dcc_of_leftAnnihilator_quotient {H : Ideal R} [H.IsTwoSided] {Y : Set R}
    (hH : H = leftAnnihilator Y) (hdcc : P_90.left R) : P_90.left (R ⧸ H) := by
  let q := Ideal.Quotient.mk H
  have hpull (X : Set (R ⧸ H)) : q ⁻¹' lann X = lann ((q ⁻¹' X) * Y) := by
    ext a
    change (∀ x ∈ X, q a * x = 0) ↔ ∀ z ∈ (q ⁻¹' X) * Y, a * z = 0
    constructor
    · intro ha z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
      rw [← mul_assoc]
      have hax : a * x ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact ha _ hx)
      rw [hH] at hax
      exact hax y hy
    · intro ha x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) x
      rw [← map_mul]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [hH]
      intro y hy
      rw [mul_assoc]
      exact ha _ (Set.mul_mem_mul hx hy)
  intro f hf hmono
  obtain ⟨n, hn⟩ := hdcc (fun n => q ⁻¹' f n) (fun n => by
    obtain ⟨X, hX⟩ := hf n
    exact ⟨(q ⁻¹' X) * Y, by rw [hX]; exact hpull X⟩)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) a
  exact hn ha

theorem directlyFinite_of_dcc (h : P_90.left R) : IsDedekindFiniteMonoid R :=
  T_151 (T_118 (Or.inr (T_120.mpr h)))

theorem lann_not_le [IsBezout R] (hdcc : P_90.left R) {Y : Ideal R} (hY : Y ≠ ⊥)
    {x : R} (hdisj : Disjoint (Ideal.span {x}) Y) :
    ¬ lann ({x} : Set R) ⊆ lann (Y : Set R) := by
  classical
  intro hle
  let H := leftAnnihilator (Y : Set R)
  let : H.IsTwoSided := ⟨fun _ {_} ha y hy => by
    rw [mul_assoc]
    exact ha _ (Y.mul_mem_left _ hy)⟩
  let : IsDedekindFiniteMonoid (R ⧸ H) :=
    directlyFinite_of_dcc (dcc_of_leftAnnihilator_quotient rfl hdcc)
  let q := Ideal.Quotient.mk H
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
  obtain ⟨z, hz⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {x, y})
    ⟨({x, y} : Finset R), by simp⟩).principal
  change Ideal.span {x, y} = Ideal.span {z} at hz
  have hzmem : z ∈ Ideal.span {x, y} := by rw [hz]; exact Ideal.subset_span (by simp)
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hzmem
  change u * x + v * y = z at huv
  have hxz : x ∈ Ideal.span {z} := by rw [← hz]; exact Ideal.subset_span (by simp)
  have hyz : y ∈ Ideal.span {z} := by rw [← hz]; exact Ideal.subset_span (by simp)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hxz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hyz
  have hau : (a * u - 1) * x = 0 := by
    have he : (a * u - 1) * x = -(a * v * y) := by
      apply eq_neg_of_add_eq_zero_left
      rw [show (a * u - 1) * x + a * v * y = a * (u * x + v * y) - x by noncomm_ring,
        huv, ha, sub_self]
    exact Submodule.disjoint_def.mp hdisj _ (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
      (he.symm ▸ Y.neg_mem (Y.mul_mem_left _ hy))
  have hbu : (b * u) * x = 0 := by
    have he : b * u * x = y - b * v * y := by
      apply eq_sub_of_add_eq
      rw [show b * u * x + b * v * y = b * (u * x + v * y) by noncomm_ring, huv, hb]
    exact Submodule.disjoint_def.mp hdisj _ (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
      (he.symm ▸ Y.sub_mem hy (Y.mul_mem_left _ hy))
  have hauq : q a * q u = 1 := by
    have h : a * u - 1 ∈ H := hle (by simpa [lann] using hau)
    simpa [map_sub, map_mul, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hbuq : q b * q u = 0 := by
    have h : b * u ∈ H := hle (by simpa [lann] using hbu)
    simpa [map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hbq : q b = 0 := by
    rw [← mul_one (q b), ← mul_eq_one_symm hauq, ← mul_assoc, hbuq, zero_mul]
  have hbH : b ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp hbq
  apply hy0
  calc y = b * z := hb.symm
    _ = b * u * x + b * (v * y) := by rw [← huv, mul_add, mul_assoc]
    _ = 0 := by rw [hbu, hbH _ (Y.mul_mem_left _ hy), add_zero]

private theorem exists_shrink [IsBezout R] (hdcc : P_90.left R) {S Y : Ideal R}
    (hdisj : Disjoint S Y) (hY : Y ≠ ⊥) {x : R} (hx : x ∈ S) :
    ∃ x' ∈ S ⊔ Y, lann {x'} ⊂ lann {x} := by
  have hspan : Ideal.span {x} ≤ S := (Ideal.span_singleton_le_iff_mem _).mpr hx
  obtain ⟨a, ha, haY⟩ := Set.not_subset.mp (lann_not_le hdcc hY (hdisj.mono_left hspan))
  change ¬ ∀ y ∈ Y, a * y = 0 at haY
  push Not at haY
  obtain ⟨y, hy, hay⟩ := haY
  have hxzero : a * x = 0 := ha _ (by simp)
  refine ⟨x + y, Submodule.add_mem_sup hx hy, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · intro b hb z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hab : b * x + b * y = 0 := by
      rw [← mul_add]; exact hb _ (by simp)
    exact Submodule.disjoint_def.mp hdisj _ (S.mul_mem_left _ hx)
      ((eq_neg_of_add_eq_zero_left hab).symm ▸ Y.neg_mem (Y.mul_mem_left _ hy))
  · intro h
    have : a ∈ lann {x + y} := h.symm ▸ ha
    apply hay
    simpa [mul_add, hxzero] using this (x + y) (by simp)

theorem finiteUniformDimension [IsBezout R] (hdcc : P_90.left R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  let S : ℕ → Ideal R := fun n => ⨆ j ∈ Set.Iio n, f j
  have hstep (n : ℕ) {x : R} (hx : x ∈ S n) :
      ∃ y ∈ S (n + 1), lann {y} ⊂ lann {x} := by
    have hd : Disjoint (S n) (f n) := (hind.disjoint_biSup (show n ∉ Set.Iio n by simp)).symm
    obtain ⟨y, hy, hyx⟩ := exists_shrink hdcc hd (hne n) hx
    refine ⟨y, ?_, hyx⟩
    refine (sup_le (biSup_mono fun j hj => ?_) (le_biSup f (show n ∈ Set.Iio (n + 1) by simp))) hy
    exact Nat.lt_trans hj (Nat.lt_succ_self n)
  choose next hnext using hstep
  let seq : (n : ℕ) → S n := fun n => Nat.rec (motive := fun n => S n) ⟨0, zero_mem _⟩
    (fun k a => ⟨next k a.property, (hnext k a.property).1⟩) n
  have hlt (n : ℕ) : lann {(seq (n + 1) : R)} ⊂ lann {(seq n : R)} :=
    (hnext n (seq n).property).2
  obtain ⟨n, hn⟩ := hdcc (fun n => lann {(seq n : R)}) (fun n => ⟨{(seq n : R)}, rfl⟩)
    (fun n => (hlt n).subset)
  exact (hlt n).not_subset hn

end DartLean.BezoutAnnihilator

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_102128 : P_67.left R ∧ P_90.left R → P_85.left R := by
  rintro ⟨hb, ha⟩
  let : IsBezout R := hb
  exact BezoutAnnihilator.finiteUniformDimension ha

theorem T_102128_mirror : P_67.right R ∧ P_90.right R → P_85.right R :=
  T_102128 (R := Rᵐᵒᵖ)

end DartLean
