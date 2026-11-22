module

public import DartLean.Slop.Valuation.FGCDecomposition
public import DartLean.Slop.RingProperties.P_39.Meta
public import DartLean.Slop.RingProperties.P_168.Def

@[expose] public section

universe u

namespace DartLean

/-! # An FGC ring is orthogonally finite

This is the step DART cites for `RING_000179 × PROP_000168` — *"Wiegand+Wiegand, …, FGC rings are
orthogonally finite"* — made precise and proved from the decomposition theory already in the repo.

`IsFGCRing.exists_idempotent_decomposition` (`DartLean/Slop/Valuation/FGCDecomposition.lean`, ultimately
Brandal–Wiegand's finiteness of the minimal-prime set) writes an FGC ring as a **finite** product
of quotients `R ⧸ (1 - eᵢ)`, each of which carries a prime contained in every prime.  Such a
prime is forced to be the nilradical, so every idempotent of such a factor is nilpotent or
co-nilpotent, i.e. `0` or `1`; a ring with only trivial idempotents is orthogonally finite; and
`MP_5_P_39` puts the finitely many factors back together.

Consequence: **any ring with an infinite orthogonal family of nonzero idempotents is not FGC** —
in particular any infinite product of nontrivial commutative rings. -/

/-- **A commutative ring with a smallest prime has only the trivial idempotents.**  A prime
contained in every prime is contained in the nilradical, and `e (1 - e) = 0` puts `e` or `1 - e`
into it. -/
theorem isIdempotentElem_eq_zero_or_one_of_least_prime {A : Type u} [CommRing A] {P : Ideal A}
    (hP : P.IsPrime) (hle : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) {e : A}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hnil : ∀ x ∈ P, IsNilpotent x := by
    intro x hx
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    exact fun Q hQ => hle Q hQ hx
  have hmul : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases hP.mem_or_mem (hmul ▸ Ideal.zero_mem P) with h | h
  · exact Or.inl (he.eq_zero_of_isNilpotent (hnil _ h))
  · refine Or.inr ?_
    have hidem : IsIdempotentElem (1 - e) := he.one_sub
    have := hidem.eq_zero_of_isNilpotent (hnil _ h)
    linear_combination -this

/-- A ring whose only idempotents are `0` and `1` is orthogonally finite. -/
theorem P_39_left_of_forall_isIdempotentElem_trivial {A : Type u} [Ring A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : P_39.left A := by
  rintro ⟨e, horth, hne⟩
  have h0 : e 0 = 1 := (h _ (horth.idem 0)).resolve_left (hne 0)
  have h1 : e 1 = 1 := (h _ (horth.idem 1)).resolve_left (hne 1)
  have hz : e 0 * e 1 = 0 := horth.ortho (by decide)
  rw [h0, h1, one_mul] at hz
  exact hne 1 (h1.trans hz)

/-- **An FGC ring is orthogonally finite** (`PROP_000168 ⟹ PROP_000039`). -/
theorem P_39_left_of_isFGCRing {R : Type u} [CommRing R] (hR : IsFGCRing R) : P_39.left R := by
  classical
  obtain ⟨ι, hfin, e, hbij, hprime⟩ := hR.exists_idempotent_decomposition
  set A : ι → Type u := fun i => R ⧸ Ideal.span {1 - e i} with hA
  set φ : R ≃+* (∀ i, A i) :=
    RingEquiv.ofBijective (RingHom.pi fun i => Ideal.Quotient.mk (Ideal.span {1 - e i})) hbij
    with hφ
  have hfactor : ∀ i, P_39.left (A i) := by
    intro i
    obtain ⟨P, hP, hle⟩ := hprime i
    exact P_39_left_of_forall_isIdempotentElem_trivial
      (fun x hx => isIdempotentElem_eq_zero_or_one_of_least_prime hP hle hx)
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- the product over an empty index set is the zero ring, so `R` is trivial
    have hsub : Subsingleton R := φ.toEquiv.subsingleton
    refine P_39_left_of_forall_isIdempotentElem_trivial fun x _ => Or.inl (Subsingleton.elim _ _)
  · exact P_39.well_defined φ.symm (MP_5_P_39 A hfactor)

/-- A commutative ring that is not orthogonally finite is not FGC. -/
theorem not_isFGCRing_of_not_P_39 {R : Type u} [CommRing R] (h : ¬ P_39.left R) :
    ¬ IsFGCRing R := fun hR => h (P_39_left_of_isFGCRing hR)

/-- `PROP_000168` fails for any ring carrying an infinite orthogonal family of nonzero
idempotents. -/
theorem not_P_168_left_of_not_P_39 {R : Type u} [CommRing R] (h : ¬ P_39.left R) :
    ¬ P_168.left R := by
  rintro ⟨hc, hR⟩
  exact h (P_39_left_of_isFGCRing hR)

end DartLean
