module

public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import Mathlib.RingTheory.AdicCompletion.Basic

@[expose] public section

/-! # Countable covers in a complete adic ring

A hand-rolled adic Baire argument (nested cosets and sequential precompleteness, no topology):
a countable cover of an ideal `I` of an `I`-adically precomplete ring by arbitrary sets has a
member dense in some open coset. Consequence: if `(x)` has radical `I` and its root ideals are
finitely generated, then `(x)` contains a power of `I`.
-/

namespace DartLean.AdicBaire

variable {R : Type*} [CommRing R]

/-- A countable cover of a coset of an open ideal by arbitrary sets has a member that meets
every finer coset inside some open subcoset. This is the adic Baire argument, expressed
using nested cosets and the sequential definition of adic completeness. -/
theorem exists_dense_coset {I : Ideal R} [IsPrecomplete I R] (V : ℕ → Set R)
    (hcover : ∀ x ∈ I, ∃ e, x ∈ V e) :
    ∃ e k : ℕ, ∃ z ∈ I, ∀ y : R, y - z ∈ I ^ k →
      ∀ l : ℕ, ∃ w ∈ V e, w - y ∈ I ^ l := by
  classical
  by_contra! h
  have step (e k : ℕ) (z : R) (hz : z ∈ I) :
      ∃ (l : ℕ) (y : R), k ≤ l ∧ 1 ≤ l ∧ e + 1 ≤ l ∧ y - z ∈ I ^ k ∧
        ∀ w ∈ V e, w - y ∉ I ^ l := by
    obtain ⟨y, hy, l, hl⟩ := h e k z hz
    refine ⟨max l (max k (e + 1)), y, by omega, by omega, by omega, hy, ?_⟩
    exact fun w hw hyw => hl w hw (Ideal.pow_le_pow_right (by omega) hyw)
  let C := ℕ × I
  have next (e : ℕ) (s : C) (hs : 1 ≤ s.1) :
      ∃ t : C, s.1 ≤ t.1 ∧ e + 1 ≤ t.1 ∧ (t.2 : R) - s.2 ∈ I ^ s.1 ∧
        ∀ w ∈ V e, w - t.2 ∉ I ^ t.1 := by
    obtain ⟨l, y, hkl, _, hel, hy, hdisj⟩ := step e s.1 s.2 s.2.property
    have hym : y ∈ I := by
      have hsub : y - (s.2 : R) ∈ I := by
        simpa using Ideal.pow_le_pow_right hs hy
      have hy' := I.add_mem hsub s.2.property
      simpa using hy'
    exact ⟨(l, ⟨y, hym⟩), hkl, hel, hy, hdisj⟩
  let seq : (e : ℕ) → {s : C // 1 ≤ s.1} := fun e =>
    Nat.rec ⟨(1, 0), le_rfl⟩ (fun n s =>
      ⟨(next n s.val s.property).choose, by
        have := (next n s.val s.property).choose_spec.2.1
        omega⟩) e
  let k (e : ℕ) := (seq e).val.1
  let z (e : ℕ) : R := (seq e).val.2
  have hk (e : ℕ) : e ≤ k e := by
    cases e with
    | zero => exact Nat.zero_le _
    | succ e => exact (next e (seq e).val (seq e).property).choose_spec.2.1
  have hmono : Monotone k := monotone_nat_of_le_succ fun e =>
    (next e (seq e).val (seq e).property).choose_spec.1
  have hdiff (e : ℕ) : z (e + 1) - z e ∈ I ^ k e :=
    (next e (seq e).val (seq e).property).choose_spec.2.2.1
  have hd {i j : ℕ} (hij : i ≤ j) : z j - z i ∈ I ^ k i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [show z (j + 1) - z i = (z (j + 1) - z j) + (z j - z i) by abel]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (hmono hij) (hdiff j)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := z)
    (by
      intro i j hij
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
      exact Ideal.pow_le_pow_right (hk i) (hd hij))
  have hL' (i : ℕ) : L - z i ∈ I ^ k i := by
    let j := max i (k i)
    have hlim : L - z j ∈ I ^ j := by
      have h := hL j
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub] at h
      exact h
    rw [show L - z i = (L - z j) + (z j - z i) by abel]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (le_max_right _ _) hlim)
      (hd (le_max_left _ _))
  have hLm : L ∈ I := by
    have hsub : L - z 0 ∈ I := by
      simpa using Ideal.pow_le_pow_right (seq 0).property (hL' 0)
    have h0 := I.add_mem hsub (seq 0).val.2.property
    simpa [z] using h0
  obtain ⟨e, he⟩ := hcover L hLm
  exact (next e (seq e).val (seq e).property).choose_spec.2.2.2 L he (hL' (e + 1))

/-- Finite generators that approximate a power of an ideal in the next degree already
generate that power in an adically complete ring. -/
theorem pow_le_of_le_sup_next {I J : Ideal R} [IsAdicComplete I R] (hJ : J.FG) {k : ℕ}
    (h : I ^ k ≤ J ⊔ I ^ (k + 1)) : I ^ k ≤ J := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  let g : s → R := Subtype.val
  have hg : Set.range g = (s : Set R) := Subtype.range_coe_subtype
  rw [← hg] at h ⊢
  refine J2Noetherian.le_span_of_isAdicComplete (I := I) (J := I ^ k) g k fun n x hx => ?_
  change x ∈ (I ^ k : Ideal R) ∧ x ∈ (I ^ n : Ideal R) at hx
  by_cases hn : k ≤ n
  · have H := Ideal.mul_mono (I := I ^ (n - k)) le_rfl h
    simp only [Ideal.mul_sup, ← pow_add] at H
    rw [show n - k + k = n by omega, show n - k + (k + 1) = n + 1 by omega] at H
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (H hx.2)
    rw [← smul_eq_mul] at ha
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ g a).mp ha
    rw [c.sum_fintype (fun i b => b • g i) (fun _ => zero_smul _ _)]
    simp only [smul_eq_mul] at *
    refine ⟨c, hc, ?_, ?_⟩
    · simp only [add_sub_cancel_left]
      exact Ideal.pow_le_pow_right (by omega) hb
    · change _ ∈ (I ^ (n + 1) : Ideal R)
      simpa only [add_sub_cancel_left] using hb
  · exact ⟨0, by simp, by simpa using hx.1,
      by simpa using Ideal.pow_le_pow_right (show n + 1 ≤ k by omega) hx.1⟩

/-- If the radical of a principal ideal is the defining ideal and its root conditions
are finitely generated ideals at exponents tending to infinity, then the principal
ideal contains a power of the defining ideal. -/
theorem exists_pow_le_principal {I : Ideal R} [IsAdicComplete I R] {x : R}
    (hrad : (Ideal.span {x}).radical = I) (d : ℕ) (hd : 1 < d)
    (hfg : ∀ e : ℕ, ∃ J : Ideal R, J.FG ∧ ∀ y, y ∈ J ↔ y ^ (d ^ e) ∈ Ideal.span {x}) :
    ∃ k : ℕ, I ^ k ≤ Ideal.span {x} := by
  classical
  choose J hJ hroot using hfg
  have hcover (y : R) (hy : y ∈ I) : ∃ e, y ∈ J e := by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hrad.symm ▸ hy)
    refine ⟨n, (hroot n y).mpr ?_⟩
    have hnd : n ≤ d ^ n := le_trans (Nat.le_succ _) (Nat.lt_pow_self (by omega))
    rw [← Nat.sub_add_cancel hnd, pow_add]
    exact Ideal.mul_mem_left _ _ hn
  obtain ⟨e, k, z, hz, h⟩ := exists_dense_coset (I := I) (fun e => J e) hcover
  have happrox : I ^ k ≤ J e ⊔ I ^ (k + 1) := by
    intro u hu
    obtain ⟨a, ha, hda⟩ := h (z + u) (by simpa [add_comm] using hu) (k + 1)
    obtain ⟨b, hb, hdb⟩ := h z (by simp) (k + 1)
    refine Submodule.mem_sup.mpr ⟨a - b, (J e).sub_mem ha hb, b - z - (a - (z + u)),
      (I ^ (k + 1)).sub_mem hdb hda, ?_⟩
    abel
  have hle : J e ≤ (Ideal.span {x}).radical := fun y hy =>
    Ideal.mem_radical_iff.mpr ⟨d ^ e, (hroot e y).mp hy⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (hJ e)
  exact ⟨k * N, by
    rw [pow_mul]
    exact (pow_le_pow_left' (pow_le_of_le_sup_next (hJ e) happrox) N).trans hN⟩

end DartLean.AdicBaire
