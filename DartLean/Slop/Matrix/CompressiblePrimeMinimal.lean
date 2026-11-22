module

public import DartLean.Slop.Matrix.Compressible
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.GroupWithZero.Center

@[expose] public section

universe u

namespace DartLean

/-! # Prime rings with a minimal idempotent whose corner is the centre: compressible

The rank-one argument for compressibility, in ring-theoretic form.  Let `R` be prime and `ε` an idempotent whose corner
`εRε` is a *field* (commutative, every nonzero element invertible), every element of which is
`z ε` for a central `z`.  Then `R` is compressible (`PROP_000144`).

The vector space of RO is the minimal left ideal `Rε` (over `εRε`), and the rank-one maps are the
products `x · (ε r)` with `x ∈ Rε`.  For an idempotent `e` and `c ∈ Z(eRe)`: fix `0 ≠ x₀ ∈ eRε`
and `ε r` with `d₁ = ε r x₀ ≠ 0`.  Commuting `c` with `e x (ε r) e` and applying the result to `x₀`
gives `c x d₁ = x (ε r c x₀)` for every `x ∈ eRε`, so `c x = x δ` with one `δ = z ε ∈ εRε`
(`z` central), i.e. `(c - z e) e R ε = 0`, and primeness gives `c = z e = e z e`. -/

variable {R : Type u} [Ring R]

theorem p144_of_prime_of_corner_field
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    {ε : R} (hε : IsIdempotentElem ε) (hε0 : ε ≠ 0)
    (hcomm : ∀ a b : R, (ε * a * ε) * (ε * b * ε) = (ε * b * ε) * (ε * a * ε))
    (hinv : ∀ a : R, ε * a * ε ≠ 0 → ∃ b, (ε * b * ε) * (ε * a * ε) = ε)
    (hcent : ∀ a : R, ∃ z ∈ Set.center R, z * ε = ε * a * ε) : P_144 R := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro _ ⟨⟨r₀, rfl⟩, hc⟩
  set c := e * r₀ * e with hcdef
  have hεε : ε * ε = ε := hε.eq
  have hee : e * e = e := he.eq
  have hce : c * e = c := by rw [hcdef, mul_assoc, hee]
  have hec : e * c = c := by rw [hcdef, ← mul_assoc, ← mul_assoc, hee]
  have hc' : ∀ w : R, c * (e * w * e) = e * w * e * c := fun w => hc _ ⟨w, rfl⟩
  by_cases hx : ∃ x₀ : R, e * x₀ * ε = x₀ ∧ x₀ ≠ 0
  · obtain ⟨x₀, hx₀, hx₀0⟩ := hx
    have hex₀ : e * x₀ = x₀ := by rw [← hx₀, ← mul_assoc, ← mul_assoc, hee]
    have hx₀ε : x₀ * ε = x₀ := by rw [← hx₀, mul_assoc, hεε]
    obtain ⟨r, hr⟩ : ∃ r, ε * r * x₀ ≠ 0 := by
      by_contra h
      push Not at h
      rcases hprime ε x₀ h with h' | h'
      · exact hε0 h'
      · exact hx₀0 h'
    -- `d₁ = ε r x₀ = ε (r x₀) ε`, invertible in the corner
    have hd₁ : ε * r * x₀ = ε * (r * x₀) * ε := by
      conv_rhs => rw [mul_assoc, mul_assoc, hx₀ε]
      rw [mul_assoc]
    obtain ⟨b, hb⟩ := hinv (r * x₀) (by rw [← hd₁]; exact hr)
    set w := ε * b * ε
    have hwd : (ε * (r * x₀) * ε) * w = ε := by rw [hcomm, hb]
    -- the key identity: `c x d₁ = x (ε r c x₀)` for `x ∈ eRε`
    have key : ∀ x : R, e * x = x → c * x * (ε * r * x₀) = x * (ε * r * c * x₀) := by
      intro x hex
      have h1 := congrArg (· * x₀) (hc' (x * (ε * r)))
      calc c * x * (ε * r * x₀) = c * (e * (x * (ε * r)) * e) * x₀ := by
            rw [show c * (e * (x * (ε * r)) * e) * x₀ = c * (e * x) * (ε * r) * (e * x₀) by
              noncomm_ring, hex, hex₀]
            noncomm_ring
        _ = e * (x * (ε * r)) * e * c * x₀ := h1
        _ = x * (ε * r * c * x₀) := by
            rw [show e * (x * (ε * r)) * e * c * x₀ = (e * x) * (ε * r) * (e * c) * x₀ by
              noncomm_ring, hex, hec]
            noncomm_ring
    -- `c x₀ = x₀ δ`, `δ = ε (r c x₀ ε b) ε`
    have hcx₀ε : c * x₀ * ε = c * x₀ := by rw [mul_assoc, hx₀ε]
    set δ := ε * (r * c * x₀ * ε * b) * ε with hδ
    have hd₂w : (ε * r * c * x₀) * w = δ := by
      simp only [w, hδ]
      noncomm_ring
    obtain ⟨a, ha⟩ : ∃ a, ε * a * ε = δ := ⟨r * c * x₀ * ε * b, rfl⟩
    obtain ⟨z, hz, hzε⟩ := hcent a
    rw [ha] at hzε
    have hzc := Semigroup.mem_center_iff.mp hz
    -- `c x = z x` on `eRε`
    have hcx : ∀ x : R, e * x = x → x * ε = x → c * x = z * x := by
      intro x hex hxε
      have hk := key x hex
      calc c * x = c * x * ε := by conv_rhs => rw [mul_assoc, hxε]
        _ = c * x * ((ε * (r * x₀) * ε) * w) := by rw [hwd]
        _ = c * x * (ε * r * x₀) * w := by rw [hd₁]; noncomm_ring
        _ = x * (ε * r * c * x₀) * w := by rw [hk]
        _ = x * δ := by rw [mul_assoc, hd₂w]
        _ = x * (z * ε) := by rw [hzε]
        _ = z * x := by rw [← mul_assoc, hzc x, mul_assoc, hxε]
    have hzero : ∀ r', (c - z * e) * r' * ε = 0 := by
      intro r'
      have h1 := hcx (e * r' * ε) (by rw [← mul_assoc, ← mul_assoc, hee])
        (by rw [mul_assoc, hεε])
      calc (c - z * e) * r' * ε = c * (e * r' * ε) - z * (e * r' * ε) := by
            rw [show c * (e * r' * ε) = c * e * r' * ε by noncomm_ring, hce]
            noncomm_ring
        _ = 0 := by rw [h1, sub_self]
    rcases hprime _ _ hzero with h | h
    · refine ⟨z, hz, ?_⟩
      change e * z * e = c
      rw [show e * z * e = z * e * e by rw [← hzc e], mul_assoc, hee]
      exact (sub_eq_zero.mp h).symm
    · exact absurd h hε0
  · push Not at hx
    have he0 : e = 0 := by
      rcases hprime e ε (fun r => hx _ (by
        rw [show e * (e * r * ε) * ε = (e * e) * r * (ε * ε) by noncomm_ring, hee, hεε])) with
        h | h
      · exact h
      · exact absurd h hε0
    refine ⟨0, Set.zero_mem_center, ?_⟩
    simp [he0]

end DartLean
