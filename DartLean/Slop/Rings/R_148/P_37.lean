module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Rings.R_158.Subsets

@[expose] public section

namespace DartLean

namespace R_148

/-- **An idempotent of a skew polynomial ring with vanishing constant coefficient is `0`.**
This holds over any coefficient ring and for any twist: if `m` is the least index with
`eₘ ≠ 0` then every antidiagonal pair `(i, j)` with `i + j = m` has `i < m` or `j < m`
(otherwise `m = i + j ≥ 2m > m`, using `m ≥ 1`), so `coeff (e * e) m = 0`, contradicting
`e * e = e`. -/
theorem eq_zero_of_mul_self_eq_of_coeff_zero {e : SkewPolynomial R_158}
    (he : e * e = e) (h0 : SkewPolynomial.coeff e 0 = 0) : e = 0 := by
  classical
  by_contra hne
  have hex : ∃ n, SkewPolynomial.coeff e n ≠ 0 :=
    DartLean.SkewPolynomial.exists_coeff_ne_zero hne
  have hmspec : SkewPolynomial.coeff e (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, SkewPolynomial.coeff e i = 0 := fun i hi =>
    not_not.mp (Nat.find_min hex hi)
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hmspec
    exact hmspec h0
  have hzero : SkewPolynomial.coeff (e * e) (Nat.find hex) = 0 := by
    rw [DartLean.SkewPolynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_antidiagonal] at hij
    rcases lt_or_ge i (Nat.find hex) with hi | hi
    · rw [hmin i hi, zero_mul]
    · have hj : j < Nat.find hex := by omega
      rw [hmin j hj, phi_iterate_zero, mul_zero]
  rw [he] at hzero
  exact hmspec hzero

end R_148

/-- **`PROP_000037` (strongly connected) holds for `RING_000148`.**  DART records `has = true`
citing the discussion at `rschwiebert/dart_data` issue 16.

Proof: the constant-coefficient map `R_148 ↠ T` is a ring homomorphism, so the constant
coefficient of an idempotent `e` is an idempotent of `T = R_158`, hence `0` or `1`
(`R_158_idempotents_eq`, which is DART's own recorded subset for `RING_000158`).  If it is `0`
then `e = 0` by `eq_zero_of_mul_self_eq_of_coeff_zero`; if it is `1` then the same lemma applied
to the idempotent `1 - e` gives `e = 1`.  Note the argument is purely about the *lowest*
coefficient and needs nothing about the twist `σ`. -/
@[dart_ring_property]
theorem P_37_R_148 : P_37 R_148 := by
  change ∀ e : SkewPolynomial R_158, IsIdempotentElem e → e = 0 ∨ e = 1
  intro e he
  have hcc : IsIdempotentElem (SkewPolynomial.coeff e 0) := by
    have h := congrArg (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) he
    rw [map_mul] at h
    exact h
  have hmem : SkewPolynomial.coeff e 0 ∈ idempotents R_158 := hcc
  rw [R_158_idempotents_eq] at hmem
  rcases hmem with h | h
  · exact Or.inl (R_148.eq_zero_of_mul_self_eq_of_coeff_zero he h)
  · refine Or.inr ?_
    have he' : (1 - e) * (1 - e) = 1 - e := he.one_sub
    have h0 : SkewPolynomial.coeff (1 - e : SkewPolynomial R_158) 0 = 0 := by
      change DartLean.SkewPolynomial.constantCoeffHom (1 - e : SkewPolynomial R_158) = 0
      rw [map_sub, map_one, DartLean.SkewPolynomial.constantCoeffHom_apply, h, sub_self]
    exact (sub_eq_zero.mp (R_148.eq_zero_of_mul_self_eq_of_coeff_zero he' h0)).symm

end DartLean
