module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Products.PiCentralIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_100504` — a top simple ring is directly irreducible

**Citation.** Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), (21.23), p. 317:
the only idempotent in `rad R` is `0`.

Proof: a central idempotent `e ∉ {0, 1}` of `R` maps to a central idempotent of `R ⧸ J(R)`,
which is neither `0` nor `1` because neither `e` nor `1 - e` lies in `J(R)` (Lam (21.23)).  A
simple ring has no such idempotent (`eR` is a two-sided ideal).  The Lean proof is
`not_isSimpleRing_quotient_jacobson_of_central_idempotent` (`DartLean/Slop/Products/PiCentralIdempotent.lean`).

**Strengthening.** The same argument shows that `R` is directly irreducible as soon as
`R ⧸ J(R)` is (`P_38_of_P_38_quotient_jacobson` below).  DaRT has no "top directly
irreducible" property, so the row keeps `PROP_000029` ("top simple") as its hypothesis.  The
converse fails: `ℤ_(2) ∩ ℤ_(3) ⊂ ℚ` is a domain with `R ⧸ J(R) ≅ 𝔽₂ × 𝔽₃`. -/

variable {R : Type u} [Ring R]

/-- If `R ⧸ J(R)` has no nontrivial central idempotent, neither does `R`. -/
theorem P_38_of_P_38_quotient_jacobson (h : P_38 (R ⧸ Ring.jacobson R)) : P_38 R := by
  intro e he hc
  set q := Ideal.Quotient.mk (Ring.jacobson R)
  have hqe : IsIdempotentElem (q e) := by unfold IsIdempotentElem; rw [← map_mul, he.eq]
  have hqc : ∀ x, q e * x = x * q e := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul, hc]
  rcases h (q e) hqe hqc with h0 | h1
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson he
      (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  · have hmem : (1 : R) - e ∈ Ring.jacobson R := by
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      rw [map_sub, map_one, h1, sub_self]
    exact Or.inr (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub hmem)).symm

/-- **T_100504** (DaRT side codes `0 ⟹ 0`): a top simple ring is directly irreducible. -/
@[dart_ring_theorem]
theorem T_100504 (h : P_29 R) : P_38 R := by
  intro e he hc
  by_contra hne
  push Not at hne
  exact not_isSimpleRing_quotient_jacobson_of_central_idempotent he hc hne.1 hne.2 h

end DartLean
