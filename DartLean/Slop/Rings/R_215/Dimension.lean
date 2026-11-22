module

public import DartLean.Slop.Rings.R_214.Dimension
public import DartLean.Slop.Rings.R_215.Def
public import DartLean.Slop.Dimension.KrullDimFamilies
public import TauCeti.RingTheory.KrullDimension.Integral

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000215` has cardinality `max ℵ₀ #K`** (`DIM_000003`): `#R[t] = max #R ℵ₀` and
`#R_214 = max ℵ₀ #K` (`R_214_card_eq`). -/
@[dart_ring_fact]
theorem R_215_card_eq (prm : R_215.Param.{u}) : Cardinal.mk (R_215 prm) = max ℵ₀ (#prm.K) := by
  change #(Polynomial (R_214 prm)) = _
  rw [Polynomial.cardinalMk_eq_max, R_214_card_eq, max_comm, ← max_assoc, max_self]

namespace R_215

attribute [local instance] Polynomial.algebra

variable (prm : R_214.Param.{u})

/-- `dim A[t] ≤ 2` for `A = K[x₁] ⊆ R_214Base`, a quotient of `K[T]`. -/
theorem ringKrullDim_polynomial_A_le_two :
    ringKrullDim (Polynomial (R_214.A prm)) ≤ 2 := by
  set f : Polynomial prm.K →ₐ[prm.K] R_214Base prm := Polynomial.aeval (x_214 prm 1) with hfdef
  have hAeq : R_214.A prm = f.range := by
    rw [R_214.A]; exact Algebra.adjoin_singleton_eq_range_aeval prm.K (x_214 prm 1)
  have he : (R_214.A prm) ≃+* Polynomial prm.K ⧸ RingHom.ker f :=
    ((Subalgebra.equivOfEq (R_214.A prm) f.range hAeq).trans
      (Ideal.quotientKerEquivRange f).symm).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv ((Polynomial.mapEquiv he).trans
    (Ideal.polynomialQuotientEquivQuotientPolynomial _))]
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  norm_num

end R_215

attribute [local instance] Polynomial.algebra in
/-- **`ringKrullDim R_215 = 2`** (`DIM_000001`).  `≥ 2`: `dim R[t] ≥ dim R + 1` and
`dim R_214 = 1`.  `≤ 2`: `R_214[t]` is a localization of `R_0[t]` (`Polynomial.isLocalization`),
`R_0[t]` is integral over `A[t]` for the one-dimensional `A = K[x₁]` over which `R_0` is integral
(`R_214.isIntegral_A`), and `A[t]` is a quotient of `K[T][t]`, of dimension `2`.  (This is
not Seidenberg's general bound `dim R[t] ≤ 2 dim R + 1 = 3`, which would not suffice.) -/
@[dart_ring_fact]
theorem R_215_krullDim_eq (prm : R_215.Param.{u}) : ringClassicalKrullDim (R_215 prm) = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm ?_ ?_
  · have := Polynomial.isLocalization (m_214 prm).primeCompl (R_214 prm)
    refine (ringKrullDim_le_of_isLocalization ((m_214 prm).primeCompl.map Polynomial.C)
      (Polynomial (R_214 prm)) : ringKrullDim (Polynomial (R_214 prm)) ≤ _).trans ?_
    refine (TauCeti.ringKrullDim_le_of_isIntegral (R := Polynomial (R_214.A prm))).trans ?_
    exact R_215.ringKrullDim_polynomial_A_le_two prm
  · have h := ringKrullDim_succ_le_ringKrullDim_polynomial (R := R_214 prm)
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_214_krullDim_eq _))] at h
    exact (by norm_num : (2 : WithBot ℕ∞) = 1 + 1) ▸ h

/-- **`DIM_000005` for `RING_000215`: weak global dimension `∞`.**  `R_214`'s annihilator pair
`(x₂, x₁ − x₂)` stays an annihilator pair in `R_214[X]` (`R_214`). -/
@[dart_ring_fact]
theorem R_215_weakGlobalDim_eq (prm : R_215.Param.{u}) : weakGlobalDim (R_215 prm) = ⊤ :=
  R_214.weakGlobalDim_polynomial_eq_top (R_214.ann_a prm) (R_214.ann_b prm)
    (R_214.span_sup_ne_top prm)

/-- **`DIM_000004` for `RING_000215`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_215_globalDimension_eq (prm : R_215.Param.{u}) : globalDimension.{u} (R_215 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_215_weakGlobalDim_eq prm)

end DartLean
