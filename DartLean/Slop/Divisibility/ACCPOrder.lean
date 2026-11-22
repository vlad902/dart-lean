module

public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

namespace DartLean

universe u

/-! # Proving ACC on principal ideals from an adic order function

`DartLean/Slop/Divisibility/ACCPChain.lean` packages the *refutation* of DART's `PROP_000088`
("ACC principal") from a strictly ascending divisibility chain.  This file packages the
opposite direction, in the form used by `RING_000212` and `RING_000214`: both are (semi)local
rings in which an `𝔪`-adic order function is finite on every nonzero element, and both fail to
be Noetherian, so the order has to be produced by hand.

The pieces are

* `wellFoundedGT_of_measure` — a strictly antitone measure into a `WellFoundedLT` order proves
  `WellFoundedGT`;
* `idealOrder 𝔪 I` — the `𝔪`-adic order of an ideal, `⊤` when `I ≤ 𝔪ⁿ` for every `n`, with the
  defining equivalence `I ≤ 𝔪ⁿ ↔ n < idealOrder 𝔪 I`;
* `wellFoundedGT_isPrincipal_of_isLocal` — the resulting ACCP criterion for a local ring whose
  maximal-adic filtration is separated;
* `mem_pow_ker_of_mul_mem` — the cancellation lemma that lets one divide by a unit modulo
  `𝔪 = ker ev` without leaving `𝔪ⁿ`.
-/

section Measure

/-- A measure into a well-founded order that strictly *decreases* along `<` witnesses
`WellFoundedGT`. -/
theorem wellFoundedGT_of_measure {α : Type*} {β : Type*} [Preorder α] [Preorder β]
    [WellFoundedLT β] (μ : α → β) (h : ∀ x y : α, x < y → μ y < μ x) : WellFoundedGT α :=
  Subrelation.wf (q := fun a b : α => a > b) (fun {a b} hab => h b a hab)
    (InvImage.wf μ wellFounded_lt)

end Measure

section IdealOrder

variable {R : Type u} [CommRing R]

open Classical in
/-- The `𝔪`-adic order of an ideal: the least `n` with `I ≰ 𝔪ⁿ`, and `⊤` if there is none. -/
noncomputable def idealOrder (𝔪 I : Ideal R) : ℕ∞ :=
  if h : ∃ n, ¬ I ≤ 𝔪 ^ n then (Nat.find h : ℕ∞) else ⊤

theorem le_pow_iff_lt_idealOrder (𝔪 I : Ideal R) (n : ℕ) :
    I ≤ 𝔪 ^ n ↔ (n : ℕ∞) < idealOrder 𝔪 I := by
  classical
  unfold idealOrder
  split_ifs with h
  · rw [Nat.cast_lt, Nat.lt_find_iff]
    constructor
    · intro hI k hk
      simpa using le_trans hI (Ideal.pow_le_pow_right hk)
    · intro hk
      simpa using hk n le_rfl
  · rw [not_exists] at h
    simp only [not_not] at h
    simp [h n]

theorem idealOrder_anti {𝔪 I J : Ideal R} (h : I ≤ J) : idealOrder 𝔪 J ≤ idealOrder 𝔪 I := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hcon)
  have hJ : J ≤ 𝔪 ^ N := (le_pow_iff_lt_idealOrder 𝔪 J N).mpr (hN ▸ hcon)
  have hI : (N : ℕ∞) < idealOrder 𝔪 I := (le_pow_iff_lt_idealOrder 𝔪 I N).mp (le_trans h hJ)
  rw [← hN] at hI
  exact lt_irrefl _ hI

/-- The order is finite as soon as the filtration separates the generator. -/
theorem idealOrder_ne_top_of_notMem {𝔪 : Ideal R} {I : Ideal R} {n : ℕ} (h : ¬ I ≤ 𝔪 ^ n) :
    idealOrder 𝔪 I ≠ ⊤ := by
  intro htop
  exact h ((le_pow_iff_lt_idealOrder 𝔪 I n).mpr (htop ▸ (by simp)))

/-- The basic step: if `idealOrder 𝔪 J = N < ⊤` and `I = J · 𝔪`-ish (`a = b * c` with `c ∈ 𝔪`),
then `I ≤ 𝔪 ^ N`, so `idealOrder 𝔪 J < idealOrder 𝔪 I`. -/
theorem idealOrder_lt_of_mul_mem {𝔪 : Ideal R} {a b c : R} (hab : a = b * c) (hc : c ∈ 𝔪)
    (hb : idealOrder 𝔪 (Ideal.span {b}) ≠ ⊤) :
    idealOrder 𝔪 (Ideal.span {b}) < idealOrder 𝔪 (Ideal.span {a}) := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hb
  rw [← hN]
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hle : (Ideal.span {b} : Ideal R) ≤ 𝔪 ^ 0 := by simp
      have := (le_pow_iff_lt_idealOrder 𝔪 (Ideal.span {b}) 0).mp hle
      rw [← hN, h0] at this
      exact lt_irrefl _ this
    · exact h0
  have hbmem : b ∈ 𝔪 ^ (N - 1) := by
    have : Ideal.span {b} ≤ 𝔪 ^ (N - 1) := by
      refine (le_pow_iff_lt_idealOrder 𝔪 (Ideal.span {b}) (N - 1)).mpr ?_
      rw [← hN]
      exact_mod_cast Nat.sub_lt hNpos Nat.one_pos
    exact this (Ideal.subset_span rfl)
  have hamem : a ∈ 𝔪 ^ N := by
    have : b * c ∈ 𝔪 ^ (N - 1) * 𝔪 := Ideal.mul_mem_mul hbmem hc
    rw [← pow_succ] at this
    rw [hab]
    have hN1 : N - 1 + 1 = N := by omega
    rwa [hN1] at this
  refine (le_pow_iff_lt_idealOrder 𝔪 (Ideal.span {a}) N).mp ?_
  rwa [Ideal.span_le, Set.singleton_subset_iff]

end IdealOrder

section LocalACCP

variable {R : Type u} [CommRing R]

/-- **ACCP from a separated adic filtration in a local ring.**  If every non-unit lies in `𝔪`
and `⋂ₙ 𝔪ⁿ = 0`, then `R` satisfies DART's `PROP_000088`. -/
theorem wellFoundedGT_isPrincipal_of_isLocal (𝔪 : Ideal R)
    (hnonunit : ∀ c : R, ¬ IsUnit c → c ∈ 𝔪)
    (hsep : ∀ x : R, (∀ n : ℕ, x ∈ 𝔪 ^ n) → x = 0) :
    WellFoundedGT {I : Ideal R // Submodule.IsPrincipal I} := by
  refine wellFoundedGT_of_measure (fun I => idealOrder 𝔪 I.val) ?_
  rintro ⟨I, hI⟩ ⟨J, hJ⟩ hlt
  have hlt' : I < J := hlt
  set a := Submodule.IsPrincipal.generator (R := R) I with ha
  set b := Submodule.IsPrincipal.generator (R := R) J with hbgen
  have hIa : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hJb : J = Ideal.span {b} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  obtain ⟨c, hc⟩ : ∃ c, a = b * c := by
    have hmem : a ∈ J := hlt'.le (by rw [hIa]; exact Ideal.subset_span rfl)
    rw [hJb, Ideal.mem_span_singleton'] at hmem
    obtain ⟨d, hd⟩ := hmem
    exact ⟨d, by rw [← hd]; ring⟩
  have hcnonunit : ¬ IsUnit c := by
    intro hu
    refine hlt'.ne ?_
    rw [hIa, hJb, hc, Ideal.span_singleton_mul_right_unit hu]
  have hJbot : J ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlt')
  have hbtop : idealOrder 𝔪 (Ideal.span {b}) ≠ ⊤ := by
    intro htop
    refine hJbot ?_
    have hb0 : b = 0 := by
      refine hsep b fun n => ?_
      have : Ideal.span ({b} : Set R) ≤ 𝔪 ^ n :=
        (le_pow_iff_lt_idealOrder 𝔪 _ n).mpr (htop ▸ (by simp))
      exact this (Ideal.subset_span rfl)
    rw [hJb, hb0]
    simp
  change idealOrder 𝔪 J < idealOrder 𝔪 I
  rw [hIa, hJb]
  exact idealOrder_lt_of_mul_mem hc (hnonunit c hcnonunit) hbtop

end LocalACCP

section Cancellation

variable {S : Type u} {K : Type*} [CommRing S] [Field K]

/-- **Cancellation by a unit modulo `𝔪`.**  Let `ev : S → K` be a ring map onto a field admitting
a section `sec`, and put `𝔪 = ker ev`.  If `ev u ≠ 0` — i.e. `u ∉ 𝔪` — then multiplication by `u`
reflects membership in every power `𝔪ⁿ`.

This is the "graded nonzerodivisor" step of Heinzer–Lantz's argument, done without any grading:
write `u = sec (ev u) + v` with `v ∈ 𝔪`, so that on `𝔪ⁿ` the element `u` differs from the unit
`sec (ev u)` by something that raises the filtration degree. -/
theorem mem_pow_ker_of_mul_mem (ev : S →+* K) (sec : K →+* S) (hsec : ∀ c, ev (sec c) = c)
    {u : S} (hu : ev u ≠ 0) (f : S) :
    ∀ n : ℕ, u * f ∈ (RingHom.ker ev) ^ n → f ∈ (RingHom.ker ev) ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro h
      have hfn : f ∈ (RingHom.ker ev) ^ n := ih (Ideal.pow_le_pow_right (Nat.le_succ n) h)
      have hv : u - sec (ev u) ∈ RingHom.ker ev := by
        rw [RingHom.mem_ker, map_sub, hsec, sub_self]
      have hvf : (u - sec (ev u)) * f ∈ (RingHom.ker ev) ^ (n + 1) := by
        rw [pow_succ, show (u - sec (ev u)) * f = f * (u - sec (ev u)) from mul_comm _ _]
        exact Ideal.mul_mem_mul hfn hv
      have hcf : sec (ev u) * f ∈ (RingHom.ker ev) ^ (n + 1) := by
        have hrw : sec (ev u) * f = u * f - (u - sec (ev u)) * f := by ring
        rw [hrw]
        exact Ideal.sub_mem _ h hvf
      have hcunit : sec ((ev u)⁻¹) * sec (ev u) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hu, map_one]
      have : f = sec ((ev u)⁻¹) * (sec (ev u) * f) := by
        rw [← mul_assoc, hcunit, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ hcf

/-- The same cancellation, read through a localization: if `ev` does not vanish on the
multiplicative set `M`, then the powers of `ker ev` are saturated with respect to `M`, so
`𝔪ⁿ` can be detected after localizing. -/
theorem mem_pow_ker_of_algebraMap_mem_map {B : Type*} [CommRing B] [Algebra S B]
    (M : Submonoid S) [IsLocalization M B] (ev : S →+* K) (sec : K →+* S)
    (hsec : ∀ c, ev (sec c) = c) (hM : ∀ s ∈ M, ev s ≠ 0) (n : ℕ) (f : S)
    (h : algebraMap S B f ∈ Ideal.map (algebraMap S B) ((RingHom.ker ev) ^ n)) :
    f ∈ (RingHom.ker ev) ^ n := by
  rw [IsLocalization.mem_map_algebraMap_iff M B] at h
  obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hEq⟩ := h
  rw [← map_mul, IsLocalization.eq_iff_exists M B] at hEq
  obtain ⟨⟨c, hc⟩, hcEq⟩ := hEq
  have hu : ev (c * t) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hM c hc) (hM t ht)
  refine mem_pow_ker_of_mul_mem ev sec hsec hu f n ?_
  have hrw : (c * t) * f = c * a := by
    rw [← hcEq]; ring
  rw [hrw]
  exact Ideal.mul_mem_left _ _ ha

end Cancellation

end DartLean
