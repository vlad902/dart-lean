module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

open Quaternion

namespace DartLean

/-! # `RING_000075` (the Lipschitz quaternions) is not primitive

DART records `has_on_left = has_on_right = false` for `PROP_000074` with the reason *"every
nonzero ideal contains an integer (multiply with the conjugate) and that generates a nontrivial
ideal.  No simple module can be faithful."*

Let `M` be a simple faithful left `ℍ[ℤ]`-module and `m ≠ 0`.

* `2` is not left invertible (`normSq 2 = 4` does not divide `1`), so some `s ≠ 0` kills `m`:
  either `s = 2` (if `2 • m = 0`), or `s = r·2 - 1` with `r • (2 • m) = m`, available by
  simplicity.
* `t := s̄ s = normSq s` is a nonzero **integer**, hence central, and it kills `m`, hence all of
  `M = R • m`.  Faithfulness forces `t = 0`, contradicting `normSq s ≠ 0` for `s ≠ 0`.

This is the same argument as `RING_000074` (the Hurwitz quaternions), but over the Lipschitz
order it is shorter: `ℍ[ℤ]` is literally `Quaternion ℤ`, so `star s * s` is the integer
`normSq s` on the nose and no subring-membership bookkeeping is needed.
-/

namespace R_75

/-- `s̄ s = normSq s`, an integer scalar. -/
theorem star_mul_self_eq (s : Quaternion ℤ) : star s * s = ((normSq s : ℤ) : Quaternion ℤ) :=
  Quaternion.star_mul_self s

theorem star_mul_self_ne_zero {s : Quaternion ℤ} (hs : s ≠ 0) : star s * s ≠ 0 := by
  rw [star_mul_self_eq]
  intro h
  have h1 : normSq s = 0 := by
    have := congrArg QuaternionAlgebra.re h
    simpa using this
  exact hs (Quaternion.normSq_eq_zero.mp h1)

/-- An integer scalar is central in `ℍ[ℤ]`. -/
theorem star_mul_self_central (s r : Quaternion ℤ) :
    (star s * s) * r = r * (star s * s) := by
  rw [star_mul_self_eq]
  exact (Int.cast_commute (normSq s) r).eq

theorem normSq_two : normSq (2 : Quaternion ℤ) = 4 := by
  rw [show (2 : Quaternion ℤ) = ((2 : ℤ) : Quaternion ℤ) by norm_cast,
    Quaternion.normSq_intCast]
  norm_num

/-- `2` has no left inverse in `ℍ[ℤ]`: `normSq 2 = 4` does not divide `1` in `ℤ`. -/
theorem two_not_left_invertible (r : Quaternion ℤ) : r * 2 ≠ 1 := by
  intro h
  have h1 : normSq r * normSq (2 : Quaternion ℤ) = 1 := by
    rw [← map_mul, h]; simp
  rw [normSq_two] at h1
  omega

theorem two_ne_zero' : (2 : Quaternion ℤ) ≠ 0 := by
  intro h
  have h4 := normSq_two
  rw [h, map_zero] at h4
  norm_num at h4

end R_75

/-- **`PROP_000074` (primitive) fails for `RING_000075` on the left.** -/
@[dart_ring_property]
theorem not_P_74_left_R_75 : ¬ P_74.left R_75 := by
  dsimp [R_75, RingProperty.left]
  rintro ⟨M, _, _, hsimple, hfaithful⟩
  have := hsimple
  have : Nontrivial M := IsSimpleModule.nontrivial (Quaternion ℤ) M
  obtain ⟨m, hm⟩ : ∃ m : M, m ≠ 0 := exists_ne 0
  have hspan : ∀ x : M, x ≠ 0 → Submodule.span (Quaternion ℤ) {x} = ⊤ := by
    intro x hx
    rcases hsimple.eq_bot_or_eq_top (Submodule.span (Quaternion ℤ) {x}) with hb | ht
    · refine absurd ?_ hx
      have hmem : x ∈ Submodule.span (Quaternion ℤ) ({x} : Set M) :=
        Submodule.subset_span (Set.mem_singleton _)
      rw [hb, Submodule.mem_bot] at hmem
      exact hmem
    · exact ht
  obtain ⟨s, hs0, hsm⟩ : ∃ s : Quaternion ℤ, s ≠ 0 ∧ s • m = 0 := by
    by_cases h2 : (2 : Quaternion ℤ) • m = 0
    · exact ⟨2, R_75.two_ne_zero', h2⟩
    · have hmem : m ∈ Submodule.span (Quaternion ℤ) ({(2 : Quaternion ℤ) • m} : Set M) := by
        rw [hspan _ h2]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      refine ⟨r * 2 - 1, ?_, ?_⟩
      · intro hz
        exact R_75.two_not_left_invertible r (sub_eq_zero.mp hz)
      · rw [sub_smul, one_smul, mul_smul, hr, sub_self]
  set t : Quaternion ℤ := star s * s with ht
  have htm : t • m = 0 := by rw [ht, mul_smul, hsm, smul_zero]
  have hall : ∀ x : M, t • x = 0 := by
    intro x
    have hmem : x ∈ Submodule.span (Quaternion ℤ) ({m} : Set M) := by rw [hspan _ hm]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨r, rfl⟩ := hmem
    rw [← mul_smul, ht, R_75.star_mul_self_central s r, mul_smul, ← ht, htm, smul_zero]
  have hzero : t = 0 := eq_of_smul_eq_smul (α := M) fun x => by rw [hall x, zero_smul]
  exact R_75.star_mul_self_ne_zero hs0 hzero

/-- **`PROP_000074` fails for `RING_000075` on the right too.**  Quaternion conjugation is an
involution of `ℍ[ℤ]` (`PROP_000163`), so `ℍ[ℤ] ≃+* ℍ[ℤ]ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_74_right_R_75 : ¬ P_74.right R_75 :=
  RingProperty.not_right_of_starRing (R := R_75)
    (by change StarRing (Quaternion ℤ); infer_instance) not_P_74_left_R_75

end DartLean
