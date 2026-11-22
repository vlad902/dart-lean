module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_132.P_115
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_132.P_174

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000132` has cardinality `max ℵ₀ #F`** (`DIM_000003`).  `R_132` is a localization of
`A = F[x,y,z]/(x² + y³ + z⁷)`, a quotient of `F[x,y,z]`, so `#R_132 ≤ max ℵ₀ #F`; conversely `F`
embeds, and `R_132` is infinite, being a domain whose element `z ≠ 0` lies in the maximal
ideal. -/
@[dart_ring_fact]
theorem R_132_card_eq (prm : R_132.Param.{u}) : Cardinal.mk (R_132 prm) = max ℵ₀ (#prm.F) := by
  have hz0 : algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (R_132.P114.zA prm) ≠ 0 := fun h =>
    R_132.P114.zA_ne_zero prm (IsLocalization.injective (Localization.AtPrime (m_132 prm))
      (Ideal.primeCompl_le_nonZeroDivisors (m_132 prm)) (by simpa using h))
  have hzu : ¬ IsUnit (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (R_132.P114.zA prm)) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (m_132 prm)) (m_132 prm)]
    exact fun h => h (Ideal.subset_span (by simp [R_132.P114.zA]))
  change #(Localization.AtPrime (m_132 prm)) = _
  have : Infinite (Localization.AtPrime (m_132 prm)) := CardFam.infinite_of_ne_zero_not_isUnit hz0 hzu
  refine CardFam.mk_eq_max_of_le ((algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm))).comp
    ((π_132 prm).comp MvPolynomial.C)) ?_
  refine (IsLocalization.cardinalMk_le (m_132 prm).primeCompl).trans ?_
  exact (mk_le_of_surjective (π_132_surjective prm)).trans CardFam.mk_mvPolynomial_le₀

namespace R_132

open MvPolynomial

variable (prm : R_132.Param.{u})

theorem two_eq_zero : (2 : Polynomial prm.F) = 0 := by
  have := CharP.cast_eq_zero (Polynomial prm.F) 2
  exact_mod_cast this

/-- The prime `P = ker (A → 𝔽[w], (x, y, z) ↦ (0, w⁷, w³))`. -/
noncomputable def P : Ideal (A_132 prm) := RingHom.ker (R_132.σA prm (DartLean.R_132.vY prm) (DartLean.R_132.vY_f prm))

instance P_isPrime : (P prm).IsPrime := RingHom.ker_isPrime _

theorem P_le_m : P prm ≤ m_132 prm := by
  intro a ha
  obtain ⟨g, rfl⟩ := π_132_surjective prm a
  rw [← ker_ε_132, RingHom.mem_ker, ε_132_π,
    ← R_132.eval_zero_σPoly prm (DartLean.R_132.vY prm) (DartLean.R_132.vY_zero prm)]
  change (R_132.σA prm (DartLean.R_132.vY prm) (DartLean.R_132.vY_f prm) (π_132 prm g)).eval 0 = 0
  rw [show R_132.σA prm (DartLean.R_132.vY prm) (DartLean.R_132.vY_f prm) (π_132 prm g) = 0 from ha, Polynomial.eval_zero]

theorem x_mem_P : π_132 prm (X 0) ∈ P prm := by
  change R_132.σPoly prm (DartLean.R_132.vY prm) (X 0) = 0
  simp [R_132.σPoly, DartLean.R_132.vY]

theorem x_ne_zero : π_132 prm (X 0) ≠ 0 := by
  intro h
  have : R_132.σA prm (DartLean.R_132.vX prm) (DartLean.R_132.vX_f prm) (π_132 prm (X 0)) = 0 := by rw [h, map_zero]
  change R_132.σPoly prm (DartLean.R_132.vX prm) (X 0) = 0 at this
  simp [R_132.σPoly, DartLean.R_132.vX] at this

theorem y_mem_m : π_132 prm (X 1) ∈ m_132 prm := Ideal.subset_span (by simp)

theorem y_notMem_P : π_132 prm (X 1) ∉ P prm := by
  intro h
  change R_132.σPoly prm (DartLean.R_132.vY prm) (X 1) = 0 at h
  simp [R_132.σPoly, DartLean.R_132.vY] at h

theorem disjoint_of_le {I : Ideal (A_132 prm)} (hI : I ≤ m_132 prm) :
    Disjoint ((m_132 prm).primeCompl : Set (A_132 prm)) I :=
  Set.disjoint_left.mpr fun _ hx hxI => hx (hI hxI)

/-- The prime of `R_132` lying over a prime `I ⊆ m` of `A`. -/
noncomputable def lift (I : Ideal (A_132 prm)) [I.IsPrime] (hI : I ≤ m_132 prm) :
    PrimeSpectrum (Localization.AtPrime (m_132 prm)) :=
  ⟨I.map (algebraMap _ _), IsLocalization.isPrime_of_isPrime_disjoint _ _ I inferInstance
    (disjoint_of_le prm hI)⟩

theorem lift_lt {I J : Ideal (A_132 prm)} [I.IsPrime] [J.IsPrime] (hI : I ≤ m_132 prm)
    (hJ : J ≤ m_132 prm) (h : I < J) : lift prm I hI < lift prm J hJ := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
  have e' : I.map (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)))
      = J.map (algebraMap _ _) := congrArg PrimeSpectrum.asIdeal e
  rw [← IsLocalization.under_map_of_isPrime_disjoint (m_132 prm).primeCompl
      (Localization.AtPrime (m_132 prm)) (inferInstance : I.IsPrime) (disjoint_of_le prm hI), e',
    IsLocalization.under_map_of_isPrime_disjoint (m_132 prm).primeCompl
      (Localization.AtPrime (m_132 prm)) (inferInstance : J.IsPrime) (disjoint_of_le prm hJ)]

end R_132

/-- **`ringKrullDim R_132 = 2`** (`DIM_000001`).  `≤ 2`: `R_132` localizes the hypersurface
`A = 𝔽[x,y,z]/(x² + y³ + z⁷)`, and `dim A + 1 ≤ dim 𝔽[x,y,z] = 3`
(`R_132.P115.ringKrullDim_le_two`).  `≥ 2`: the chain `0 ⊊ P ⊊ (x, y, z)` in `A`, where `P` is
the kernel of the curve point `(x, y, z) ↦ (0, w⁷, w³)` (on the surface in characteristic `2`);
`x ∈ P` is nonzero (the other curve point `(w⁷, 0, w²)` sends it to `w⁷`), and `y ∈ m ∖ P`. -/
@[dart_ring_fact]
theorem R_132_krullDim_eq (prm : R_132.Param.{u}) : ringClassicalKrullDim (R_132 prm) = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm (R_132.P115.ringKrullDim_le_two prm) ?_
  have h0 : (⊥ : Ideal (A_132 prm)) < R_132.P prm :=
    bot_lt_iff_ne_bot.mpr fun h => R_132.x_ne_zero prm (by
      simpa [h] using R_132.x_mem_P prm)
  have h1 : R_132.P prm < m_132 prm :=
    lt_of_le_of_ne (R_132.P_le_m prm) fun h =>
      R_132.y_notMem_P prm (h ▸ R_132.y_mem_m prm)
  let q : Fin 3 → PrimeSpectrum (Localization.AtPrime (m_132 prm)) :=
    ![R_132.lift prm ⊥ bot_le, R_132.lift prm (R_132.P prm) (R_132.P_le_m prm),
      R_132.lift prm (m_132 prm) le_rfl]
  have a01 := R_132.lift_lt prm bot_le (R_132.P_le_m prm) h0
  have a12 := R_132.lift_lt prm (R_132.P_le_m prm) le_rfl h1
  have hq : StrictMono q := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact a01
    · exact a12
  exact Order.le_krullDim_iff.mpr ⟨LTSeries.mk 2 q fun i j hij => hq hij, rfl⟩

end DartLean
