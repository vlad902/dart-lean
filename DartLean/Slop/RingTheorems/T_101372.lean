module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Matrix.CompressibleInjective
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101372` — semiprime ∧ left FPF ⟹ compressible

**Proof.**  Let `e` be an idempotent and `I = R e R`.  The finitely generated left module
`M = R e ⊕ R ⧸ I ≅ R ⧸ l(e) ⊕ R ⧸ I` (where `l(e) = {r | r e = 0}`) is faithful: if `r R e = 0`
and `r R ⊆ I`, then `r ∈ I` and `r I = 0`, so `r R r ⊆ r I = 0` and `r = 0` by semiprimeness.
Left FPF makes `M` a generator, so `1 = ∑ᵢ (sᵢ zᵢ + s'ᵢ z'ᵢ)` with `l(e) zᵢ = 0` (so `zᵢ = e zᵢ`,
taking `1 - e ∈ l(e)`) and `I z'ᵢ = 0` (`FPFRegular.exists_sum_eq_one_of_faithful`).  Put
`g = ∑ sᵢ e zᵢ ∈ I` and `h = ∑ s'ᵢ z'ᵢ ∈ r(I)`.  Then `e h = 0`, so `e g = e`; and for `r ∈ R`,
`d = g r - r g = r h - h r` lies in `I ∩ r(I)`, so `d R d = 0` and `d = 0`: `g` is central.
The Morita step `cornerCenter_eq_centerCorner_of_sum` (a central `u ∈ R e R` with `e u = e`)
gives `Z(eRe) = e Z(R) e`.

Only FPF for the single cyclic-sum module `R e ⊕ R ⧸ R e R` and semiprimeness are used.
Byproduct: in a semiprime left FPF ring every ideal `R e R` (`e = e²`) is `R g`, `g` central.

**Citation.**  No published source is known.  C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture
Note Series 88 (1984), Thm 3.4 uses the same annihilator splitting. -/

variable {R : Type u} [Ring R]

/-- **Semiprime left FPF rings are compressible.** -/
theorem p144_of_semiprime_of_fpf (hsemi : P_11 R) (hfpf : P_79.left R) : P_144 R := by
  intro e he
  have hsemi' : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := hsemi
  have hee : e * e = e := he.eq
  set L₁ : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R e) with hL₁
  have hmemL₁ : ∀ l, l ∈ L₁ ↔ l * e = 0 := fun l => by
    simp [hL₁, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set I : Ideal R := twoSidedIdealOf e with hI
  -- `r ∈ I`, `r R e = 0` ⟹ `r t w = 0` for all `w ∈ I`
  have hfaith : ∀ r : R, (∀ s, r * s ∈ L₁) → (∀ s, r * s ∈ I) → r = 0 := by
    intro r h1 h2
    have hre : ∀ s, r * s * e = 0 := fun s => (hmemL₁ _).mp (h1 s)
    refine hsemi' r fun t => ?_
    obtain ⟨c, hc⟩ := (by simpa using h2 1 : r ∈ I)
    have key : ∀ c : R × R →₀ R,
        r * t * Finsupp.linearCombination R (fun p : R × R => p.1 * e * p.2) c = 0 := by
      intro c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp
      · intro c₁ c₂ h₁ h₂; simp [map_add, mul_add, h₁, h₂]
      · rintro ⟨a, b⟩ k
        simp only [Finsupp.linearCombination_single, smul_eq_mul]
        calc r * t * (k * (a * e * b)) = r * (t * k * a) * e * b := by noncomm_ring
          _ = 0 := by rw [hre]; simp
    have := key c
    rwa [hc] at this
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf L₁ I hfaith
  -- `z₁ = e z₁`
  have hez₁ : ∀ i, e * z₁ i = z₁ i := by
    intro i
    have h := hz₁ i (1 - e) ((hmemL₁ _).mpr (by rw [sub_mul, one_mul, hee, sub_self]))
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  -- `I z₂ = 0`, in the form `e b z₂ = 0`
  have hez₂ : ∀ i b, e * b * z₂ i = 0 := by
    intro i b
    simpa using hz₂ i (1 * e * b) (mem_twoSidedIdealOf e 1 b)
  set g : R := ∑ i, s₁ i * z₁ i with hg
  set h : R := ∑ i, s₂ i * z₂ i with hh
  have hgh : g + h = 1 := by rw [hg, hh, ← Finset.sum_add_distrib]; exact hsum
  -- `h ∈ r(I)` and `r(I)` is a two-sided ideal
  have hAh : ∀ b, e * b * h = 0 := by
    intro b
    rw [hh, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show e * b * (s₂ i * z₂ i) = e * (b * s₂ i) * z₂ i by noncomm_ring, hez₂]
  have heh : e * h = 0 := by simpa using hAh 1
  have heg : e * g = e := by
    have : e * g + e * h = e := by rw [← mul_add, hgh, mul_one]
    rwa [heh, add_zero] at this
  have hgsum : ∑ i, s₁ i * e * z₁ i = g := by
    rw [hg]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_assoc, hez₁]
  -- `g` is central
  have hgc : g ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro r
    set d : R := g * r - r * g with hd
    have hd' : d = r * h - h * r := by
      have h1 : r = r * g + r * h := by rw [← mul_add, hgh, mul_one]
      have h2 : r = g * r + h * r := by rw [← add_mul, hgh, one_mul]
      rw [hd, ← sub_eq_zero]
      calc g * r - r * g - (r * h - h * r) = (g * r + h * r) - (r * g + r * h) := by abel
        _ = 0 := by rw [← h1, ← h2, sub_self]
    have hAd : ∀ b, e * b * d = 0 := by
      intro b
      rw [hd', mul_sub]
      have h1 : e * b * (r * h) = e * (b * r) * h := by noncomm_ring
      have h2 : e * b * (h * r) = e * b * h * r := by noncomm_ring
      rw [h1, h2, hAh, hAh, zero_mul, sub_self]
    have hd0 : d = 0 := by
      clear_value d
      refine hsemi' d fun t => ?_
      rw [show d * t * d = (g * r - r * g) * t * d by rw [← hd], ← hgsum, Finset.sum_mul,
        Finset.mul_sum, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have : ∀ i, s₁ i * e * z₁ i * r * t * d = 0 := fun i => by
        calc s₁ i * e * z₁ i * r * t * d = s₁ i * (e * (z₁ i * r * t) * d) := by noncomm_ring
          _ = 0 := by rw [hAd]; simp
      have h' : ∀ i, r * (s₁ i * e * z₁ i) * t * d = 0 := fun i => by
        calc r * (s₁ i * e * z₁ i) * t * d = r * s₁ i * (e * (z₁ i * t) * d) := by noncomm_ring
          _ = 0 := by rw [hAd]; simp
      simp [Finset.sum_mul, this, h']
    rw [hd, sub_eq_zero] at hd0
    exact hd0.symm
  exact cornerCenter_eq_centerCorner_of_sum Finset.univ s₁ z₁ he hgc heg hgsum

/-- **T_101372**: semiprime ∧ finitely pseudo-Frobenius (left) ⟹ compressible. -/
@[dart_ring_theorem]
theorem T_101372 : P_79.left R ∧ P_11 R → P_144 R :=
  fun ⟨h79, h11⟩ => p144_of_semiprime_of_fpf h11 h79

/-- The opposite-ring form of `T_101372`. -/
theorem T_101372_right : P_79.right R ∧ P_11 R → P_144 R :=
  fun ⟨h79, h11⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101372 (R := Rᵐᵒᵖ) ⟨h79, P_11.symmetric h11⟩)

end DartLean
