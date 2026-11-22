module

public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.PI.CyclicAlgebraAntiAut
public import DartLean.Slop.Rings.R_156.Properties
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # `RING_000156` is **not** anti-automorphic (`PROP_000162` is false)

DART records, for the degree-3 cyclic division algebra `R = (K/ℚ, σ, 2)` with
`K = ℚ(ζ₇ + ζ₇⁻¹)`:

> `PROP_000162` (anti-automorphic) **false**, reason: *"As a `ℚ` algebra, Brauer group is size 3,
> precluding anti-isomorphisms.  Any ring anti-isomorphism will be `ℚ` linear."*

The textbook argument is `[R] = [Rᵒᵖ] = [R]⁻¹` in `Br(ℚ)` together with `[R]³ = 1`, hence `[R] = 1`,
contradicting `R` being a division ring; concretely it goes through `Rᵒᵖ ≅ (K/ℚ, σ², 2)`,
the relabelling `(K/ℚ, σ², 2) ≅ (K/ℚ, σ, 4)`, and the isomorphism criterion
`(K/F,σ,u) ≅ (K/F,σ,v) ↔ u/v ∈ N_{K/F}(Kˣ)`, whose hard direction is Skolem–Noether.

**None of that is needed here.**  The proof below is elementary and direct; it reuses
`two_not_norm` (`P_2.lean`), which is the same input the division-ring proof used:

1. An anti-automorphism `ψ` of `R` sends `T := ψ (ι τ)` to an element satisfying `τ`'s own cubic
   `X³ + X² − 2X − 1`, because `ψ` is additive, unital and (anti)multiplicative — no `ℚ`-linearity
   argument, and hence no appeal to the centre, is required, the cubic having integer coefficients.
2. The cubic factors over `K` as `(X − τ)(X − στ)(X − σ²τ)`, so by `exists_eigenvector_of_cubic`
   one of the three equations `r · T = ι (σⁱτ) · r` has a **nonzero** solution `r`; as `R` is a
   division ring (`P_2_R_156`), `r` is a unit.  *This replaces Skolem–Noether*: conjugating `ψ` by
   `r` normalises it on the subfield `K`, which is all Skolem–Noether was wanted for.
3. `Cyclic3.exists_norm_eq_of_antiAut` then converts the normalised anti-automorphism into the
   equation `2 = N_{K/ℚ}(μ)` — the image of `x` must be `ι m · x²`, and cubing `x³ = 2` gives
   `2 = 4 · N m`.
4. `two_not_norm` says that is impossible.

So the ingredient DART's reason names ("Brauer group of size 3") enters only through the single
fact that `2` is not a norm from `K`, exactly as for `PROP_000002`.
-/

/-- The copy of `K = ℚ(ζ₇ + ζ₇⁻¹)` inside `R_156`, at the type `R_156` itself rather than at its
unfolding `Cyclic3 K156 σ156 2` (which the `*` elaborator will not see through). -/
noncomputable abbrev ι156 : K156 →+* R_156 := Cyclic3.ι

/-- `t` is one of the three conjugates `τ, στ, σ²τ`, recorded by the two properties of it that the
argument uses: `σ` acts on it by DART's own formula `t ↦ t² − 2`, and it is moved by both `σ` and
`σ²` (so that `Cyclic3.eq_ι_of_commute` applies to it). -/
def σ156Root (t : K156) : Prop :=
  σ156 t = t ^ 2 - 2 ∧ σ156 t ≠ t ∧ σ156 (σ156 t) ≠ t

theorem σ156Root_τ156 : σ156Root τ156 := by
  refine ⟨σ156_τ, σ156_ne_id, ?_⟩
  intro h
  have h2 : σ156 (σ156 (σ156 τ156)) = σ156 τ156 := congrArg σ156 h
  rw [IsCubeId.σ_cube] at h2
  exact σ156_ne_id h2.symm

/-- The conjugates are permuted by `σ`, so all three of `τ`, `στ`, `σ²τ` are `σ156Root`s. -/
theorem σ156Root.map {t : K156} (h : σ156Root t) : σ156Root (σ156 t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    simp only [map_sub, map_pow, map_ofNat, h1]
  · intro h'
    have := congrArg σ156 h'
    rw [IsCubeId.σ_cube] at this
    exact h3 this.symm
  · rw [IsCubeId.σ_cube]
    exact fun h' => h2 h'.symm

/-! ### `τ`, `στ` and `σ²τ` are the three roots of `X³ + X² − 2X − 1` -/

/-- `σ²τ = −τ² − τ + 1`. -/
theorem σ156_sq_τ : σ156 (σ156 τ156) = -τ156 ^ 2 - τ156 + 1 := by
  rw [σ156_τ]
  simp only [map_sub, map_pow, map_ofNat, σ156_τ]
  linear_combination (τ156 - 1) * τ156_cubic

/-- The first elementary symmetric function of the conjugates: `τ + στ + σ²τ = −1`. -/
theorem σ156_esymm1 : τ156 + σ156 τ156 + σ156 (σ156 τ156) = -1 := by
  rw [σ156_sq_τ, σ156_τ]; ring

/-- The second elementary symmetric function of the conjugates: `−2`. -/
theorem σ156_esymm2 : σ156 τ156 * τ156 + σ156 (σ156 τ156) * τ156
    + σ156 (σ156 τ156) * σ156 τ156 = -2 := by
  rw [σ156_sq_τ, σ156_τ]; linear_combination (-τ156) * τ156_cubic

/-- The third elementary symmetric function of the conjugates, i.e. `N_{K/ℚ}(τ) = 1`. -/
theorem σ156_esymm3 : σ156 (σ156 τ156) * σ156 τ156 * τ156 = 1 := by
  rw [σ156_sq_τ, σ156_τ]; linear_combination (1 - τ156 ^ 2) * τ156_cubic

/-! ### The refutation -/

/-- **`PROP_000162` is false for `RING_000156`**, as DART records: the cyclic division algebra
`(K/ℚ, σ, 2)` admits no anti-automorphism. -/
@[dart_ring_property]
theorem not_P_162_R_156 : ¬ P_162 R_156 := by
  rintro ⟨φ⟩
  -- Read `φ : R ≃+* Rᵐᵒᵖ` back inside `R` as an anti-automorphism `ψ`.
  obtain ⟨ψ, hadd, hmul, hone⟩ : ∃ ψ : R_156 → R_156, (∀ a b, ψ (a + b) = ψ a + ψ b) ∧
      (∀ a b, ψ (a * b) = ψ b * ψ a) ∧ ψ 1 = 1 :=
    ⟨fun a => (φ a).unop, fun a b => by simp, fun a b => by simp, by simp⟩
  have hzero : ψ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h2 : ψ 0 + ψ 0 = ψ 0 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hsub : ∀ a b : R_156, ψ (a - b) = ψ a - ψ b := by
    intro a b
    have h := hadd (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have htwo : ψ 2 = 2 := by
    have h := hadd 1 1
    rw [one_add_one_eq_two, hone, one_add_one_eq_two] at h
    exact h
  -- `T = ψ (ι τ)` satisfies the cubic of `τ`.
  set T : R_156 := ψ (ι156 τ156) with hT
  have hTcubic : T * (T * T) + T * T - T * 2 - 1 = 0 := by
    have h0 : ((ι156 τ156 : R_156) * ι156 τ156 * ι156 τ156
        + ι156 τ156 * ι156 τ156 - 2 * ι156 τ156 - 1) = 0 := by
      have hpush : ((ι156 τ156 : R_156) * ι156 τ156 * ι156 τ156
          + ι156 τ156 * ι156 τ156 - 2 * ι156 τ156 - 1)
          = ι156 (τ156 * τ156 * τ156 + τ156 * τ156 - 2 * τ156 - 1) := by
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
      rw [hpush, show τ156 * τ156 * τ156 + τ156 * τ156 - 2 * τ156 - 1 = 0 from by
        linear_combination τ156_cubic, map_zero]
    have hψ : ψ ((ι156 τ156 : R_156) * ι156 τ156 * ι156 τ156
        + ι156 τ156 * ι156 τ156 - 2 * ι156 τ156 - 1)
        = T * (T * T) + T * T - T * 2 - 1 := by
      simp only [hsub, hadd, hmul, hone, htwo, ← hT]
    rw [h0, hzero] at hψ
    exact hψ.symm
  -- The three conjugates of `τ` have the elementary symmetric functions of its cubic.
  have he1 : (ι156 τ156 + ι156 (σ156 τ156)
      + ι156 (σ156 (σ156 τ156)) : R_156) = -1 := by
    have hpush : (ι156 τ156 + ι156 (σ156 τ156)
        + ι156 (σ156 (σ156 τ156)) : R_156)
        = ι156 (τ156 + σ156 τ156 + σ156 (σ156 τ156)) := by simp only [map_add]
    rw [hpush, σ156_esymm1, map_neg, map_one]
  have he2 : (ι156 (σ156 τ156) * ι156 τ156
      + ι156 (σ156 (σ156 τ156)) * ι156 τ156
      + ι156 (σ156 (σ156 τ156)) * ι156 (σ156 τ156) : R_156) = -2 := by
    have hpush : (ι156 (σ156 τ156) * ι156 τ156
        + ι156 (σ156 (σ156 τ156)) * ι156 τ156
        + ι156 (σ156 (σ156 τ156)) * ι156 (σ156 τ156) : R_156)
        = ι156 (σ156 τ156 * τ156 + σ156 (σ156 τ156) * τ156
          + σ156 (σ156 τ156) * σ156 τ156) := by simp only [map_add, map_mul]
    rw [hpush, σ156_esymm2, map_neg, map_ofNat]
  have he3 : (ι156 (σ156 (σ156 τ156)) * ι156 (σ156 τ156)
      * ι156 τ156 : R_156) = 1 := by
    have hpush : (ι156 (σ156 (σ156 τ156)) * ι156 (σ156 τ156)
        * ι156 τ156 : R_156)
        = ι156 (σ156 (σ156 τ156) * σ156 τ156 * τ156) := by simp only [map_mul]
    rw [hpush, σ156_esymm3, map_one]
  -- The cubic factors over `K`: apply the eigenvector lemma.
  obtain ⟨r, hr0, hcase⟩ := exists_eigenvector_of_cubic T (ι156 τ156 : R_156)
    (ι156 (σ156 τ156)) (ι156 (σ156 (σ156 τ156))) (by
      rw [he1, he2, he3, show T * T * T - (-1 : R_156) * (T * T) + (-2 : R_156) * T - 1
          = T * (T * T) + T * T - T * 2 - 1 from by noncomm_ring]
      exact hTcubic)
  -- Name the conjugate that `T` is an eigenvector for.
  obtain ⟨t, hgood, hr⟩ : ∃ t : K156, σ156Root t ∧ r * T = (ι156 t * r : R_156) := by
    rcases hcase with h | h | h
    · exact ⟨τ156, σ156Root_τ156, h⟩
    · exact ⟨σ156 τ156, σ156Root_τ156.map, h⟩
    · exact ⟨σ156 (σ156 τ156), σ156Root_τ156.map.map, h⟩
  -- `R_156` is a division ring, so `r` is invertible: conjugating by it normalises `ψ` on `K`.
  -- This is the step that Skolem-Noether performs in the textbook account.
  obtain ⟨s, hrs, hsr⟩ : ∃ s : R_156, r * s = 1 ∧ s * r = 1 := by
    obtain ⟨Ru, hRu⟩ := Cyclic3.isUnit_of_ne_zero two_not_norm r hr0
    exact ⟨((Ru⁻¹ : (Cyclic3 K156 σ156 2)ˣ) : Cyclic3 K156 σ156 2),
      by rw [← hRu]; exact Ru.mul_inv, by rw [← hRu]; exact Ru.inv_mul⟩
  set χ : R_156 → R_156 := fun a => r * ψ a * s with hχ
  have hχmul : ∀ a b, χ (a * b) = χ b * χ a := by
    intro a b
    simp only [hχ, hmul]
    rw [show (r * ψ b * s) * (r * ψ a * s) = r * ψ b * (s * r) * ψ a * s from by noncomm_ring,
      hsr, mul_one]
    noncomm_ring
  have hχadd : ∀ a b, χ (a + b) = χ a + χ b := by
    intro a b; simp only [hχ, hadd]; noncomm_ring
  have hχone : χ 1 = 1 := by simp only [hχ, hone, mul_one]; exact hrs
  have hχtwo : χ 2 = 2 := by
    have h := hχadd 1 1
    rw [one_add_one_eq_two, hχone, one_add_one_eq_two] at h
    exact h
  have hχsub : ∀ a b : R_156, χ (a - b) = χ a - χ b := by
    intro a b
    have h := hχadd (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  -- `χ` fixes `ι t`, and therefore sends `ι (στ)` to `ι (σ t)`.
  have hχτ : χ (ι156 τ156) = (ι156 t : R_156) := by
    simp only [hχ, ← hT]
    rw [hr, mul_assoc, hrs, mul_one]
  have hχστ : χ (ι156 (σ156 τ156)) = (ι156 (σ156 t) : R_156) := by
    have hsplit : (ι156 (σ156 τ156) : R_156)
        = ι156 τ156 * ι156 τ156 - 2 := by
      rw [← map_mul, show (2 : R_156) = ι156 (2 : K156) from (map_ofNat _ 2).symm,
        ← map_sub, ← pow_two, ← σ156_τ]
    rw [hsplit, hχsub, hχmul, hχτ, hχtwo, ← map_mul,
      show (2 : R_156) = ι156 (2 : K156) from (map_ofNat _ 2).symm, ← map_sub, ← pow_two,
      ← hgood.1]
  have hχu : χ (ι156 (2 : K156)) = (ι156 (2 : K156) : R_156) := by
    rw [show (ι156 (2 : K156) : R_156) = 2 from map_ofNat _ 2, hχtwo]
  -- The normalised anti-automorphism exhibits `2` as a norm from `K`.
  obtain ⟨μ, hμ⟩ := Cyclic3.exists_norm_eq_of_antiAut (K := K156) (σ := σ156) (u := (2 : K156))
    (by norm_num) χ hχmul hgood.2.1 hgood.2.2 hχτ hχστ hχu
  exact two_not_norm μ hμ

end DartLean
