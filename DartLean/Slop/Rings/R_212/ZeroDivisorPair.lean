module

public import DartLean.Slop.Rings.R_212.Separation
public import DartLean.Slop.Divisibility.ACCPOrder

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` has a pair of zero divisors (`PROP_000008` fails)

The defining relation `x₀(y₀ − 1) = 0` of Frohn's ring is a pair of zero-divisors once both
factors survive the localization at `S = R₀ ∖ (M ∪ Q)`.  Frohn gets that from his part 1
(`Z(R₀) ⊆ Q/I`, via the primary decomposition `I = ⋂ᵢ Pᵢ`); here it comes for free from the
`Q`-adic separation `⋂ₙ Qⁿ = 0` (`R_212.sepQ_base`), which already says that every element
outside `Q` — in particular every element of `S` — is a nonzerodivisor.  So `R₀ → R_212` is
injective, and it is enough to see `A₀ ∉ I` and `B₀ − 1 ∉ I`: translating by `B ↦ B + 1` turns
`I` into the monomial ideal `(A_k B_n : n ≥ k)`, which has no degree-`1` monomial, while the two
elements become `A₀` and `B₀`.

`R_213 = R_212[[X]]` inherits this, so `R_213` is not a domain. -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- Translated, `I` lives in total degrees `≥ 2`. -/
theorem map_translateHom_I_212_le_lowDegIdeal :
    Ideal.map (translateHom (φ_212 prm) : R_212Poly prm →+* R_212Poly prm) (I_212 prm)
      ≤ lowDegIdeal (ℕ ⊕ ℕ) prm.K 2 := by
  rw [I_212, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, ⟨k, n, -, rfl⟩, rfl⟩
  have hX : ∀ i : ℕ ⊕ ℕ, (X i : R_212Poly prm) ∈ lowDegIdeal (ℕ ⊕ ℕ) prm.K 1 :=
    fun i => span_X_le_lowDegIdeal (Ideal.subset_span ⟨i, rfl⟩)
  have himg : (translateHom (φ_212 prm) : R_212Poly prm →+* R_212Poly prm)
      (X (Sum.inl k) * (X (Sum.inr n) - 1))
      = (X (Sum.inl k) : R_212Poly prm) * X (Sum.inr n) := by
    change translateHom (φ_212 prm) (X (Sum.inl k) * (X (Sum.inr n) - 1)) = _
    rw [map_mul, map_sub, map_one, translateHom_X, translateHom_X]
    simp [φ_212]
  change (translateHom (φ_212 prm) : R_212Poly prm →+* R_212Poly prm) _ ∈ _
  rw [himg]
  exact lowDegIdeal_mul_le 1 1 (Ideal.mul_mem_mul (hX _) (hX _))

/-- A polynomial whose translate carries a degree-`1` monomial is not in `I`. -/
theorem notMem_I_212_of_shift_degree_one {F : R_212Poly prm} {d : (ℕ ⊕ ℕ) →₀ ℕ}
    (hd : ((translateHom (φ_212 prm) : R_212Poly prm →+* R_212Poly prm) F).coeff d ≠ 0)
    (hdeg : d.degree = 1) : F ∉ I_212 prm := by
  intro hF
  have := map_translateHom_I_212_le_lowDegIdeal prm (Ideal.mem_map_of_mem _ hF) d
    (MvPolynomial.mem_support_iff.mpr hd)
  omega

/-- Elements of `S = R₀ ∖ (M ∪ Q)` are nonzerodivisors of `R₀` (Frohn's `Z(R₀) ⊆ Q/I`). -/
theorem S_212_le_nonZeroDivisors :
    S_212 prm ≤ nonZeroDivisors (R_212Base prm) := by
  intro s hs
  have hev : evQ_212 prm s ≠ 0 := by
    intro h
    exact (mem_pairPrimeCompl.mp hs).2 (by rw [Q_212_eq_ker]; exact RingHom.mem_ker.mpr h)
  have key : ∀ z : R_212Base prm, s * z = 0 → z = 0 := by
    intro z hz
    refine sepQ_base prm z fun n => ?_
    rw [Q_212_eq_ker]
    refine mem_pow_ker_of_mul_mem (evQ_212 prm) (secBase prm) (evQ_secBase prm) hev z n ?_
    rw [hz]
    exact Ideal.zero_mem _
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

/-- `R₀ → R_212` is injective. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (R_212Base prm) (R_212 prm)) :=
  IsLocalization.injective (M := S_212 prm) _ (S_212_le_nonZeroDivisors prm)

/-- `x₀ ≠ 0` in `R_212`. -/
theorem x_zero_ne_zero : algebraMap (R_212Base prm) (R_212 prm) (x_212 prm 0) ≠ 0 := by
  intro h
  have hx : x_212 prm 0 = 0 := algebraMap_injective prm (by rw [h, map_zero])
  refine notMem_I_212_of_shift_degree_one prm (F := (X (Sum.inl 0) : R_212Poly prm))
    (d := Finsupp.single (Sum.inl 0) 1) ?_ (by simp)
    ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
  simp [φ_212]

/-- `y₀ − 1 ≠ 0` in `R_212`. -/
theorem y_zero_sub_one_ne_zero :
    algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0 - 1) ≠ 0 := by
  intro h
  have hx : y_212 prm 0 - 1 = 0 := algebraMap_injective prm (by rw [h, map_zero])
  have hmem : (X (Sum.inr 0) - 1 : R_212Poly prm) ∈ I_212 prm := by
    refine (Ideal.Quotient.eq_zero_iff_mem).mp ?_
    change π_212 prm (X (Sum.inr 0) - 1) = 0
    rw [map_sub, map_one]
    exact hx
  refine notMem_I_212_of_shift_degree_one prm (F := (X (Sum.inr 0) - 1 : R_212Poly prm))
    (d := Finsupp.single (Sum.inr 0) 1) ?_ (by simp) hmem
  simp [φ_212]

end R_212

end DartLean
