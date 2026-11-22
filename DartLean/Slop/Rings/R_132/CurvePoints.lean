module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import DartLean.Slop.Rings.R_132.Def
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # Curve points of `RING_000132` and a non-Henselian witness

A polynomial point `v = (a, b, c) ∈ 𝔽[w]³` of Samuel's surface `x² + y³ + z⁷ = 0` through the
origin (`a(0) = b(0) = c(0) = 0`) gives a ring map `R_132 → 𝔽(w)`: an element outside `(x, y, z)`
does not vanish at `w = 0`, so it maps to a unit (`R_132.curveHom`).  In characteristic `2`
both `(0, w⁷, w³)` and `(w⁷, 0, w²)` lie on the surface.

`T² + T + w⁷` has no root in `𝔽(w)` (`R_132.no_root`): a root is integral over the
integrally closed `𝔽[w]`, hence a polynomial `p`, and `p² + p = −w⁷` has even or zero degree. -/

namespace R_132

variable (prm : R_132.Param.{u})

/-- The fraction field `𝔽(w)`. -/
abbrev Kw := FractionRing (Polynomial prm.F)

/-- **`T² + T + w⁷` has no root in `𝔽(w)`.** -/
theorem no_root (τ : Kw prm) :
    τ ^ 2 + τ + algebraMap (Polynomial prm.F) (Kw prm) (Polynomial.X ^ 7) ≠ 0 := by
  intro h
  set q : Polynomial (Polynomial prm.F) :=
    Polynomial.X ^ 2 + (Polynomial.X + Polynomial.C (Polynomial.X ^ 7)) with hq
  have hmon : q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (show (1 : ℕ) < 2 by norm_num)
  have hint : IsIntegral (Polynomial prm.F) τ := by
    refine ⟨q, hmon, ?_⟩
    rw [hq]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [← add_assoc]
    exact h
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hp : p ^ 2 + p + Polynomial.X ^ 7 = 0 := by
    apply IsFractionRing.injective (Polynomial prm.F) (Kw prm)
    rw [map_add, map_add, map_pow, map_zero]
    exact h
  have hp' : p ^ 2 + p = -Polynomial.X ^ 7 := eq_neg_of_add_eq_zero_left hp
  have hdeg := congrArg Polynomial.natDegree hp'
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow] at hdeg
  by_cases h0 : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hdeg
    rw [← Polynomial.C_pow, ← Polynomial.C_add, Polynomial.natDegree_C] at hdeg
    omega
  · have hlt : p.natDegree < (p ^ 2).natDegree := by
      rw [Polynomial.natDegree_pow]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow] at hdeg
    omega

variable (v : Fin 3 → Polynomial prm.F) (hf : aeval v (f_132 prm) = 0)
  (hv : ∀ i, (v i).eval 0 = 0)

/-- The point on `𝔽[x, y, z]`. -/
noncomputable def σPoly : R_132Poly prm →+* Polynomial prm.F := (aeval v).toRingHom

include hf in
theorem span_le_ker : Ideal.span {f_132 prm} ≤ RingHom.ker (σPoly prm v) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hf

/-- The point on `A_132`. -/
noncomputable def σA : A_132 prm →+* Polynomial prm.F :=
  Ideal.Quotient.lift _ (σPoly prm v) fun _ ha => span_le_ker prm v hf ha

include hv in
theorem eval_zero_σPoly (g : R_132Poly prm) : (σPoly prm v g).eval 0 = eval 0 g := by
  have : (Polynomial.evalRingHom (0 : prm.F)).comp (σPoly prm v) = eval 0 :=
    MvPolynomial.ringHom_ext (fun c => by simp [σPoly]) (fun i => by simp [σPoly, hv i])
  exact RingHom.congr_fun this g

include hv in
theorem isUnit_σA (s : (m_132 prm).primeCompl) :
    IsUnit (algebraMap (Polynomial prm.F) (Kw prm) (σA prm v hf s)) := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  have h1 : σA prm v hf s = 0 := IsFractionRing.injective _ (Kw prm) (h0.trans (map_zero _).symm)
  obtain ⟨g, hg⟩ := π_132_surjective prm s
  have hs := s.property
  rw [← hg] at hs h1
  apply hs
  change _ ∈ m_132 prm
  rw [← ker_ε_132, RingHom.mem_ker, ε_132_π, ← eval_zero_σPoly prm v hv]
  change (σA prm v hf (π_132 prm g)).eval 0 = 0
  rw [h1, Polynomial.eval_zero]

/-- **The curve map `R_132 → 𝔽(w)`.** -/
noncomputable def curveHom : Localization.AtPrime (m_132 prm) →+* Kw prm :=
  IsLocalization.lift (M := (m_132 prm).primeCompl)
    (g := (algebraMap (Polynomial prm.F) (Kw prm)).comp (σA prm v hf)) (isUnit_σA prm v hf hv)

theorem curveHom_algebraMap_π (g : R_132Poly prm) :
    curveHom prm v hf hv (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (π_132 prm g))
      = algebraMap (Polynomial prm.F) (Kw prm) (aeval v g) :=
  IsLocalization.lift_eq _ _

/-- `x`, `y`, `z` in `R_132`. -/
noncomputable def var (i : Fin 3) : Localization.AtPrime (m_132 prm) :=
  algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (π_132 prm (X i))

theorem curveHom_var (i : Fin 3) :
    curveHom prm v hf hv (var prm i) = algebraMap (Polynomial prm.F) (Kw prm) (v i) := by
  rw [var, curveHom_algebraMap_π, aeval_X]

theorem var_mem_maximalIdeal (i : Fin 3) :
    var prm i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (m_132 prm)) := by
  refine (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (m_132 prm) _).mpr ?_
  rw [← ker_ε_132, RingHom.mem_ker, ε_132_π, eval_X]
  rfl

end R_132

end DartLean
