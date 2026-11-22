module

public import DartLean.Slop.Rings.R_169.GammaAtom
public import DartLean.Slop.Rings.R_169.PrimeAtomGoldie
public import DartLean.Slop.Rings.R_169.P2Basis

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # `RING_000169` is a Goldie ring (`PROP_000086`)

This is Kerr's theorem (J. W. Kerr, *An example of a Goldie ring whose matrix ring is not
Goldie*, J. Algebra **61** (1979) 590–592, p. 591), and his proof, formalized.

Everything reduces to the single structural fact that `P̄ = P/I` is a **prime atom** of `R_169`:

* `P = ker f` is prime because `D` is a domain (`Pker_169_prime`);
* `P̄` is the one-dimensional ideal `ℚ·γ` — the `⊇` half is trivial, and the `⊆` half is Kerr's
  `P₂` basis lemma, proved in `P2Basis.lean` (`exists_sub_smul_γ_mem_I`);
* `ℚ·γ` is a minimal ideal (`isAtom_span_γ`, already needed for `PROP_000100`).

`DartLean/Slop/Rings/R_169/PrimeAtomGoldie.lean` then does the rest, exactly along Kerr's lines: rank `2`
(*"from `J₁J₂ = 0`, `J₁` or `J₂ ⊆ P̄`, but not both since `P̄` has rank `1`"*) and only four
annihilator ideals `⊥`, `P̄`, `l(P̄)`, `⊤` (*"so, with only finitely many annihilator ideals, `R`
surely satisfies the ACC on annihilators"*).

Note that `R_169` is **not** Noetherian (`not_P_64_left_R_169`), so the cheap route
"Noetherian ⟹ Goldie" is unavailable — Kerr's whole point is that this Goldie ring is far from
Noetherian. -/

/-- `P = ker f` is prime: `D = ℚ[u, x, y]` is a domain. -/
theorem Pker_169_prime {a b : T169sub} (h : a * b ∈ Pker_169) :
    a ∈ Pker_169 ∨ b ∈ Pker_169 := by
  have h0 : f_169 a * f_169 b = 0 := by
    rw [← map_mul]
    exact f_eq_zero_of_mem_Pker h
  rcases mul_eq_zero.mp h0 with h' | h'
  · exact Or.inl (by rw [Pker_169, RingHom.mem_ker]; exact h')
  · exact Or.inr (by rw [Pker_169, RingHom.mem_ker]; exact h')

/-- **`R·γ = P/I`**: the minimal ideal `ℚ·γ` of `R_169` is exactly the image of the prime `P`.
The `←` direction is Kerr's `P₂` basis lemma (`exists_sub_smul_γ_mem_I`). -/
theorem mem_span_γ_iff (q : T169sub) :
    π_169 q ∈ Ideal.span ({γ_R169} : Set R_169) ↔ q ∈ Pker_169 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    obtain ⟨s, rfl⟩ := π_169_surjective r
    rw [γ_R169, ← map_mul] at hr
    have hsub : q - s * γ_169 0 0 ∈ I_169 := by
      have hz : π_169 (q - s * γ_169 0 0) = 0 := by rw [map_sub, hr, sub_self]
      rwa [π_169, Ideal.Quotient.eq_zero_iff_mem] at hz
    have h1 : q - s * γ_169 0 0 ∈ Pker_169 := I_169_le_Pker_169 hsub
    have h2 : s * γ_169 0 0 ∈ Pker_169 := Ideal.mul_mem_left _ _ (γ_169_mem 0 0)
    simpa using Ideal.add_mem _ h1 h2
  · intro h
    obtain ⟨k, hk⟩ := exists_sub_smul_γ_mem_I h
    refine Ideal.mem_span_singleton'.mpr ⟨π_169 (C k), ?_⟩
    rw [γ_R169, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, π_169,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hk

/-- The minimal ideal `ℚ·γ` of `R_169` is **prime**. -/
theorem prime_span_γ (a b : R_169) (hab : a * b ∈ Ideal.span ({γ_R169} : Set R_169)) :
    a ∈ Ideal.span ({γ_R169} : Set R_169) ∨ b ∈ Ideal.span ({γ_R169} : Set R_169) := by
  obtain ⟨p, rfl⟩ := π_169_surjective a
  obtain ⟨q, rfl⟩ := π_169_surjective b
  rw [← map_mul, mem_span_γ_iff] at hab
  rcases Pker_169_prime hab with h | h
  · exact Or.inl ((mem_span_γ_iff p).mpr h)
  · exact Or.inr ((mem_span_γ_iff q).mpr h)

end R_169

/-- **`PROP_000086` (Goldie) for `RING_000169`**, on the left — DART's `has_on_left = true`.

Kerr's commutative ring `T/I` has uniform dimension `2` and only four annihilator ideals, both
because the image `ℚ·γ` of the prime `P = ker f` is a minimal ideal of `R_169`. -/
@[dart_ring_property]
theorem P_86_left_R_169 : P_86.left R_169 :=
  R_169.P_86_left R_169.prime_span_γ R_169.isAtom_span_γ

/-- **`PROP_000086` (Goldie) for `RING_000169`**, on the right; `R_169` is commutative, so this
is the same statement transported along `R ≃+* Rᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_86_right_R_169 : P_86.right R_169 :=
  P_86.well_defined (RingEquiv.toOpposite R_169) P_86_left_R_169

end DartLean
