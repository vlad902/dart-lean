module

public import DartLean.Slop.Rings.R_158.Properties
public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_155.Def

@[expose] public section

/-! # `R_169`: ring-property facts

Proofs of `P_m` facts about `R_169` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000169`: Kerr's ring is a
quotient of the polynomial ring `ℚ[aᵢ, bᵢ, cᵢ, dᵢ]`. -/
@[dart_ring_property]
theorem P_1_R_169 : P_1 R_169 := by
  dsimp [P_1]
  infer_instance

end

section

open Polynomial

open R_158 in
/-- **`RING_000169` is not a Jacobson ring** (`PROP_000125`).  `R_169` maps onto every countable
`ℚ`-algebra (`R_169.exists_surjective`, via `Φ_169 : R_169 ↠ ℚ[x₀, x₁, …]`), in particular onto
the local domain `ℚ[t]_(t)`, which is not Jacobson; Jacobson rings pass to quotients. -/
@[dart_ring_property]
theorem not_P_125_R_169 : ¬ P_125 R_169 := by
  rintro ⟨_, hJ⟩
  have : IsJacobsonRing R_169 := hJ
  let p : Ideal ℚ[X] := Ideal.span {X}
  have hp : p.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have : Countable ℚ[X] := countable_polynomial_rat
  have : Countable (Localization.AtPrime p) := DartLean.Torch.countable_localization _
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  obtain ⟨f, hf⟩ := R_169.exists_surjective (Localization.AtPrime p)
  refine not_isJacobsonRing_of_isLocalRing_of_isDomain _ ?_ (isJacobsonRing_of_surjective ⟨f, hf⟩)
  intro hbot
  have hmem : algebraMap ℚ[X] (Localization.AtPrime p) X ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p X).mpr (Ideal.subset_span rfl)
  rw [hbot, Ideal.mem_bot] at hmem
  exact X_ne_zero ((IsLocalization.injective (Localization.AtPrime p)
    p.primeCompl_le_nonZeroDivisors) (by rw [hmem, map_zero]))

end

section

/-- **`RING_000169` is not universally Japanese** (`PROP_000139`).  `R_169` maps onto every
countable `ℚ`-algebra (`R_169.exists_surjective`), in particular onto the countable domain
`A = ℚ + X·ℚ[s][X]`, which is not Japanese (`R_158.not_isJapanese_A`); as a quotient,
`A` is a finite-type `R_169`-algebra. -/
@[dart_ring_property]
theorem not_P_139_R_169 : ¬ P_139 R_169 := by
  rintro ⟨_, hJ⟩
  have : Countable R_158.A := R_158.countable_A
  obtain ⟨f, hf⟩ := R_169.exists_surjective R_158.A
  let : Algebra R_169 R_158.A := f.toAlgebra
  exact R_158.not_isJapanese_A
    (hJ _ (RingHom.FiniteType.of_surjective f hf) inferInstance)

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000169`: it is a quotient of
`ℚ[A]` on the countable variable set `A = {aᵢ, bᵢ, cᵢ, dᵢ}`. -/
@[dart_ring_property]
theorem P_149_R_169 : P_149 R_169 := by
  dsimp [P_149]
  infer_instance

end

section

namespace R_169

open Polynomial

/-- An element of `ℚγ` only sees the constant term of what it multiplies. -/
theorem mul_eq_mul_κ_ε {a : R_169} (ha : a ∈ Ideal.span ({γ_R169} : Set R_169)) (s : R_169) :
    a * s = a * κ (ε s) := by
  obtain ⟨c, rfl⟩ := mem_span_γ.mp ha
  rw [mul_assoc, γ_mul, mul_assoc, γ_mul, ε_κ]

/-- The Armendariz condition when every coefficient of `f` lies in `ℚγ = ker F`. -/
theorem armendariz_of_map_eq_zero {f g : R_169[X]} (hfg : f * g = 0)
    (hf : ∀ i, f.coeff i ∈ Ideal.span ({γ_R169} : Set R_169)) (i j : ℕ) :
    f.coeff i * g.coeff j = 0 := by
  set G : ℚ[X] := g.map ε
  have hfG : f * G.map κ = 0 := by
    rw [← hfg]
    ext n
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.map_map, coeff_map, RingHom.comp_apply, ← mul_eq_mul_κ_ε (hf x.1)]
  by_cases hG : G = 0
  · have : ε (g.coeff j) = 0 := by
      rw [← coeff_map]; change G.coeff j = 0; rw [hG, coeff_zero]
    rw [mul_eq_mul_κ_ε (hf i), this, map_zero, mul_zero]
  · -- `G` has a unit leading coefficient, so `G.map κ` is a nonzerodivisor.
    set G' : ℚ[X] := G * C (G.leadingCoeff)⁻¹
    have hG' : G'.Monic := monic_mul_leadingCoeff_inv hG
    have hf0 : f = 0 := by
      refine (hG'.map κ).mul_left_eq_zero_iff.mp ?_
      rw [Polynomial.map_mul, ← mul_assoc, hfG, zero_mul]
    rw [hf0, coeff_zero, zero_mul]

end R_169

open Polynomial in
/-- **`RING_000169` is Armendariz** (`PROP_000155`).  If `f g = 0` in `R[t]`, then `F f · F g = 0`
in the domain `D[t]`, say `F f = 0`; then every coefficient of `f` lies in `ℚγ`, so
`f g = f · ε(g)` with `ε(g) ∈ ℚ[t]`.  Either `ε(g) = 0` (and then `aᵢ bⱼ = aᵢ ε(bⱼ) = 0`) or
`ε(g)` is a nonzerodivisor (unit leading coefficient), forcing `f = 0`. -/
@[dart_ring_property]
theorem P_155_R_169 : P_155 R_169 := by
  open R_169 in
  intro f g hfg i j
  have hmap : f.map F * g.map F = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  rcases mul_eq_zero.mp hmap with h | h
  · refine armendariz_of_map_eq_zero hfg (fun k => ?_) i j
    rw [← F_eq_zero_iff, ← coeff_map, h, coeff_zero]
  · rw [mul_comm]
    refine armendariz_of_map_eq_zero (by rw [mul_comm, hfg]) (fun k => ?_) j i
    rw [← F_eq_zero_iff, ← coeff_map, h, coeff_zero]

end

end DartLean
