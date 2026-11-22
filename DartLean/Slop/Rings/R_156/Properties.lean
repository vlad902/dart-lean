module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_156.Def
public import Mathlib.Data.Rat.Encodable
public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.PI.PIStandardIdentity

@[expose] public section

/-! # `R_156`: ring-property facts

Proofs of `P_m` facts about `R_156` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-! ### `RING_000156` is a division ring (`PROP_000002`)

DART records `PROP_000002` (division ring) as **true** for `RING_000156`, on the strength of the
degree-3 cyclic algebra `(K/ℚ, σ, 2)` having Brauer class of order `3`.  The literature route to
that is a local-invariant computation (`2` is inert in `K = ℚ(ζ₇ + ζ₇⁻¹)`, so `inv₂ = ±1/3`).
Here it is done with no class field theory at all:

* `DartLean/Slop/PI/CyclicAlgebra.lean` reduces "division ring" to "`2` is not of the form
  `μ · σμ · σ²μ`", by an elementary rank-nullity argument specific to degree 3.
* `μ · σμ · σ²μ` is the field norm `N_{K/ℚ}`, and in the basis `1, τ, τ²` (`τ = ζ₇ + ζ₇⁻¹`,
  `τ³ = −τ² + 2τ + 1`) it is the explicit cubic form
  `N(a,b,c) = a³ + b³ + c³ − a²b + 5a²c − 2ab² − abc − b²c + 6ac² − 2bc²`
  (`N156`, verified in `norm_coords` by a single `linear_combination` against `τ³ + τ² − 2τ − 1`).
* `N(a,b,c) = 2` has no rational solution, by **descent**: reduced mod `2`, `N` is the norm form
  of `𝔽₈/𝔽₂` (because `x³ + x² − 2x − 1 ≡ x³ + x² + 1` is irreducible over `𝔽₂` — this *is*
  the statement that `2` is inert), so it vanishes only at the origin (`N156_int_even`, by
  `decide` over the eight points of `𝔽₂³`).  Hence `N(A,B,C) = 2m³` with `A,B,C,m` integers
  forces `2 ∣ A,B,C`, then `2 ∣ m`, and `(A/2, B/2, C/2, m/2)` is a smaller solution
  (`N156_descent`).

So the entire content of DART's entry is the mod-2 irreducibility of the cubic, plus bookkeeping.
-/

/-- The norm form of `K = ℚ(ζ₇ + ζ₇⁻¹)` in the basis `1, τ, τ²`:
`N_{K/ℚ}(a + bτ + cτ²) = a³ + b³ + c³ − a²b + 5a²c − 2ab² − abc − b²c + 6ac² − 2bc²`. -/
def N156 {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c - b ^ 2 * c
    + 6 * a * c ^ 2 - 2 * b * c ^ 2

/-! ### `2` is inert: the norm form is anisotropic mod `2` -/

/-- Mod `2`, `N156` is the norm form of `𝔽₈ = 𝔽₂[x]/(x³+x²+1)` over `𝔽₂`, hence vanishes only at
the origin.  This is exactly the statement that `2` is **inert** in `ℤ[τ] = 𝒪_K`. -/
theorem N156_zmod_two (x y z : ZMod 2) (h : N156 x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  revert x y z
  decide

theorem N156_int_even {a b c : ℤ} (h : (2 : ℤ) ∣ N156 a b c) :
    (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c := by
  have hcast : N156 ((a : ZMod 2)) ((b : ZMod 2)) ((c : ZMod 2)) = 0 := by
    have h0 : ((N156 a b c : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    simpa only [N156, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using h0
  obtain ⟨h1, h2, h3⟩ := N156_zmod_two _ _ _ hcast
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h2,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp h3⟩

/-- **Descent.**  `N156 A B C = 2 m³` in integers forces `m = 0`. -/
theorem N156_descent : ∀ m : ℕ, ∀ a b c : ℤ, N156 a b c = 2 * (m : ℤ) ^ 3 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b c h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := N156_int_even ⟨(m : ℤ) ^ 3, h⟩
    have h8 : (8 : ℤ) * N156 a' b' c' = 2 * (m : ℤ) ^ 3 := by
      rw [← h]; simp only [N156]; ring
    have hcube : (m : ℤ) ^ 3 = 4 * N156 a' b' c' := by linarith
    obtain ⟨k, hk⟩ : (2 : ℕ) ∣ m := by
      have h2 : (2 : ℤ) ∣ (m : ℤ) ^ 3 := ⟨2 * N156 a' b' c', by linarith⟩
      have h2' : (2 : ℕ) ∣ m ^ 3 := by
        have : ((2 : ℕ) : ℤ) ∣ ((m ^ 3 : ℕ) : ℤ) := by push_cast; exact h2
        exact_mod_cast this
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2'
    have hk' : N156 a' b' c' = 2 * (k : ℤ) ^ 3 := by
      have hmk : (m : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
      rw [hmk] at hcube
      linarith
    have hklt : k < m := by omega
    have := ih k hklt a' b' c' hk'
    omega

/-! ### Clearing denominators -/

private theorem den_mul_self (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have h := Rat.num_div_den q
  have hd : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast q.den_nz
  field_simp at h
  linarith

private theorem exists_common_denom (a b c : ℚ) :
    ∃ (n : ℕ) (A B C : ℤ), 0 < n ∧ (n : ℚ) * a = A ∧ (n : ℚ) * b = B ∧ (n : ℚ) * c = C := by
  refine ⟨a.den * b.den * c.den, a.num * (b.den : ℤ) * (c.den : ℤ),
    b.num * (a.den : ℤ) * (c.den : ℤ), c.num * (a.den : ℤ) * (b.den : ℤ),
    Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos, ?_, ?_, ?_⟩
  · push_cast
    linear_combination ((b.den : ℚ) * (c.den : ℚ)) * den_mul_self a
  · push_cast
    linear_combination ((a.den : ℚ) * (c.den : ℚ)) * den_mul_self b
  · push_cast
    linear_combination ((a.den : ℚ) * (b.den : ℚ)) * den_mul_self c

theorem N156_rat_ne_two (a b c : ℚ) : N156 a b c ≠ 2 := by
  intro h
  obtain ⟨n, A, B, C, hn, hA, hB, hC⟩ := exists_common_denom a b c
  have key : N156 ((A : ℚ)) ((B : ℚ)) ((C : ℚ)) = 2 * (n : ℚ) ^ 3 := by
    rw [← hA, ← hB, ← hC]
    simp only [N156] at h ⊢
    linear_combination ((n : ℚ) ^ 3) * h
  have keyZ : N156 A B C = 2 * (n : ℤ) ^ 3 := by
    have hq : ((N156 A B C : ℤ) : ℚ) = ((2 * (n : ℤ) ^ 3 : ℤ) : ℚ) := by
      push_cast [N156]
      simp only [N156] at key
      linear_combination key
    exact_mod_cast hq
  have := N156_descent n A B C keyZ
  omega

/-! ### The norm form in coordinates

(The coordinate layer itself — `exists_coords`, `σ156_coords` — lives in `Def.lean`.) -/

theorem norm_coords (a b c : ℚ) :
    (algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156 + algebraMap ℚ K156 c * τ156 ^ 2) *
      σ156 (algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156 +
        algebraMap ℚ K156 c * τ156 ^ 2) *
      σ156 (σ156 (algebraMap ℚ K156 a + algebraMap ℚ K156 b * τ156 +
        algebraMap ℚ K156 c * τ156 ^ 2)) = algebraMap ℚ K156 (N156 a b c) := by
  rw [σ156_coords, σ156_coords]
  simp only [N156, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  linear_combination
    ((algebraMap ℚ K156 b) ^ 3 - (algebraMap ℚ K156 b) ^ 2 * algebraMap ℚ K156 c
        - 2 * algebraMap ℚ K156 b * (algebraMap ℚ K156 c) ^ 2 + (algebraMap ℚ K156 c) ^ 3
      + τ156 * (-(algebraMap ℚ K156 a) * (algebraMap ℚ K156 b) ^ 2
        + algebraMap ℚ K156 a * algebraMap ℚ K156 b * algebraMap ℚ K156 c
        - algebraMap ℚ K156 a * (algebraMap ℚ K156 c) ^ 2
        + 3 * (algebraMap ℚ K156 b) ^ 2 * algebraMap ℚ K156 c
        - 2 * algebraMap ℚ K156 b * (algebraMap ℚ K156 c) ^ 2
        - 2 * (algebraMap ℚ K156 c) ^ 3)
      + τ156 ^ 2 * (-(algebraMap ℚ K156 b) ^ 3
        + (algebraMap ℚ K156 b) ^ 2 * algebraMap ℚ K156 c
        + 2 * algebraMap ℚ K156 b * (algebraMap ℚ K156 c) ^ 2 - (algebraMap ℚ K156 c) ^ 3)
      + τ156 ^ 3 * (-(algebraMap ℚ K156 b) ^ 2 * algebraMap ℚ K156 c
        + algebraMap ℚ K156 b * (algebraMap ℚ K156 c) ^ 2)) * τ156_cubic

/-- **`2` is not a norm from `K = ℚ(ζ₇ + ζ₇⁻¹)`.** -/
theorem two_not_norm (μ : K156) : μ * σ156 μ * σ156 (σ156 μ) ≠ 2 := by
  obtain ⟨a, b, c, rfl⟩ := exists_coords μ
  rw [norm_coords]
  intro h
  refine N156_rat_ne_two a b c ((algebraMap ℚ K156).injective ?_)
  rw [h, map_ofNat]

/-- `RING_000156` is a division ring. -/
theorem R_156_isDivisionRing : IsDivisionRing R_156 where
  nontrivial := inferInstance
  forall_isUnit := Cyclic3.isUnit_of_ne_zero two_not_norm

/-- **`PROP_000002` holds for `RING_000156`**, as DART records. -/
@[dart_ring_property]
theorem P_2_R_156 : P_2 R_156 := R_156_isDivisionRing

end

section

/-! ### `RING_000156` is a PI ring (`PROP_000051`)

DART records `PROP_000051` as `has_on_left = has_on_right = true` for `RING_000156`, deduced
(`relationlogic.dl`) from `RING_000156 ⊆ RING_000012 = Mₙ(ℚ)`.  That chain is unavailable here
(`RING_000012` is a Family ring and is not formalized), but the fact is cheap directly: `R₁₅₆` is a
`9`-dimensional vector space over its **centre** `ℚ` (`finrank_R_156`, `R_156_mem_center_iff`), so
the standard polynomial `s₁₀` is an identity of it (`P51.P_51_of_span_module`).

The explicit `ℚ`-spanning set is the nine products `τⁱ xʲ`, `0 ≤ i, j < 3`.
-/

namespace R_156

/-- The nine products `τⁱ xʲ` (`0 ≤ i, j < 3`), a `ℚ`-spanning set of `R₁₅₆`. -/
noncomputable def basis : Fin 3 × Fin 3 → R_156 :=
  fun e => τ156 ^ (e.1 : ℕ) • (Cyclic3.xPow e.2 : Cyclic3 K156 σ156 2)

/-- `ℚ` acts centrally on `R₁₅₆`, part 1: scalars pull out of the left factor. -/
theorem smul_mul_assoc_rat (q : ℚ) (a b : R_156) : q • a * b = q • (a * b) := by
  rw [← algebraMap_smul K156 q a, ← algebraMap_smul K156 q (a * b)]
  exact Cyclic3.smul_mul_assoc' _ a b

/-- `ℚ` acts centrally on `R₁₅₆`, part 2: scalars pull out of the right factor.  This is where
centrality of `ℚ = K^σ` is used (via `Cyclic3.ι_comm` and `σ156_algebraMap`). -/
theorem mul_smul_comm_rat (q : ℚ) (a b : R_156) : a * (q • b) = q • (a * b) := by
  rw [← algebraMap_smul K156 q b, ← algebraMap_smul K156 q (a * b)]
  exact Cyclic3.smul_mul_comm' (σ156_algebraMap q) a b

/-- `R₁₅₆` is spanned over `ℚ` by the nine elements `τⁱ xʲ`. -/
theorem span (a : R_156) : ∃ c : Fin 3 × Fin 3 → ℚ, a = ∑ e, c e • basis e := by
  obtain ⟨d, hd⟩ := Cyclic3.exists_repr_of_span (F := ℚ) (fun i : Fin 3 => τ156 ^ (i : ℕ))
    (fun c => by
      obtain ⟨a0, a1, a2, h⟩ := exists_coords c
      exact ⟨![a0, a1, a2], by simpa [Fin.sum_univ_three] using h⟩) a
  refine ⟨d, ?_⟩
  rw [hd]
  exact Finset.sum_congr rfl fun e _ => algebraMap_smul K156 (d e) (basis e)

end R_156

/-- **`PROP_000051` holds for `RING_000156`**: it satisfies the standard identity `s₁₀`, being
spanned over its central subfield `ℚ` by nine elements.  `P_51` is a `SymmetricRingProperty`, so
this covers `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_51_R_156 : P_51 R_156 :=
  P51.P_51_of_span_module ℚ R_156.smul_mul_assoc_rat R_156.mul_smul_comm_rat
    R_156.basis R_156.span

end

section

/-! ### `RING_000156` is countable (`PROP_000149`)

DART records `PROP_000149` as `has_on_left = has_on_right = true` for `RING_000156`, deduced
(`relationlogic.dl`) from `RING_000156 ⊆ RING_000012 = Mₙ(ℚ)`.  Here we get it directly from the
construction: `K₁₅₆ = ℚ(τ)` is a `3`-dimensional `ℚ`-vector space, hence in bijection with
`Fin 3 → ℚ`, and `R₁₅₆ = K₁₅₆ ⊕ K₁₅₆ x ⊕ K₁₅₆ x²` is carried by `Fin 3 → K₁₅₆`. -/

instance : Countable K156 :=
  Countable.of_equiv _
    (AdjoinRoot.powerBasis (f156_irreducible.ne_zero)).basis.equivFun.toEquiv.symm

instance : Countable R_156 :=
  inferInstanceAs (Countable (Fin 3 → K156))

/-- **`PROP_000149` holds for `RING_000156`.**  `P_149` is a `SymmetricRingProperty`, so this
covers `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_149_R_156 : P_149 R_156 := inferInstanceAs (Countable R_156)

end

end DartLean
