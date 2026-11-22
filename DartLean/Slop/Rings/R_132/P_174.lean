module

public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Rings.R_132.P_150

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000132` is not almost maximal (`PROP_000174`)

Take `I = (y) ≠ 0`.  If `R/I` were a maximal (linearly compact) ring, then, being Noetherian and
local, it would be Henselian (`henselianLocalRing_of_isLinearlyCompact`).  But `T² + T + x` has
the simple residual root `0` over `R/I`, and a root would map, under the curve map
`x ↦ w⁷, y ↦ 0, z ↦ w²` (which kills `I`), to a root of `T² + T + w⁷` in `𝔽(w)`
(`R_132.no_root`).  (DaRT's write-up uses `T² + T + z`.) -/

namespace R_132

variable (prm : R_132.Param.{u})

/-- The curve `(w⁷, 0, w²)`. -/
noncomputable def vX : Fin 3 → Polynomial prm.F := ![Polynomial.X ^ 7, 0, Polynomial.X ^ 2]

theorem vX_f : aeval (vX prm) (f_132 prm) = 0 := by
  have h2 : (2 : Polynomial prm.F) = 0 := R_132.P114.two_eq_zero_of_hom prm Polynomial.C
  simp only [f_132, vX, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show ((Polynomial.X : Polynomial prm.F) ^ 7) ^ 2 + 0 ^ 3 + (Polynomial.X ^ 2) ^ 7
      = 2 * Polynomial.X ^ 14 by ring, h2, zero_mul]

theorem vX_zero (i : Fin 3) : (vX prm i).eval 0 = 0 := by
  fin_cases i <;> simp [vX]

end R_132

open R_132 in
/-- **`RING_000132` is not almost maximal.** -/
@[dart_ring_property]
theorem not_P_174_R_132 (prm : R_132.Param.{u}) : ¬ P_174 (R_132 prm) := by
  rintro ⟨_, h⟩
  set R := Localization.AtPrime (m_132 prm)
  have h' : ∀ I : Ideal R, I ≠ ⊥ → P_171 (R ⧸ I) := h
  set y := var prm 1
  set I : Ideal R := Ideal.span {y}
  have hy0 : y ≠ 0 := by
    intro h0
    have := congrArg (curveHom prm (vY prm) (vY_f prm) (vY_zero prm)) h0
    rw [curveHom_var, map_zero] at this
    have h7 : (vY prm 1) = Polynomial.X ^ 7 := rfl
    rw [h7] at this
    exact pow_ne_zero 7 Polynomial.X_ne_zero
      (IsFractionRing.injective (Polynomial prm.F) (Kw prm) (this.trans (map_zero _).symm))
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hy0
  have hItop : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp (var_mem_maximalIdeal prm 1) hu
  obtain ⟨_, hlc⟩ := h' I hI
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hlc' : IsLinearlyCompact (R ⧸ I) (R ⧸ I) := hlc
  have hH := henselianLocalRing_of_isLinearlyCompact hlc'
  set x := var prm 0
  set f : Polynomial (R ⧸ I) :=
    Polynomial.X ^ 2 + (Polynomial.X + Polynomial.C (Ideal.Quotient.mk I x)) with hf
  have hmon : f.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (show (1 : ℕ) < 2 by norm_num)
  have h₁ : f.eval 0 ∈ IsLocalRing.maximalIdeal (R ⧸ I) := by
    have hx := var_mem_maximalIdeal prm 0
    have : Ideal.Quotient.mk I x ∈ IsLocalRing.maximalIdeal (R ⧸ I) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : (R ⧸ I)ˣ).val
      have h1 : Ideal.Quotient.mk I (x * v') = 1 := by
        rw [map_mul, hv', ← hv, Units.mul_inv]
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at h1
      have h2 := IsLocalRing.le_maximalIdeal hItop h1
      have h3 : x * v' ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ hx
      have h4 := Ideal.sub_mem _ h3 h2
      rw [sub_sub_cancel] at h4
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h4)
    simpa [hf] using this
  have h₂ : IsUnit (f.derivative.eval 0) := by
    simp [hf]
  obtain ⟨t, ht, -⟩ := hH.is_henselian f hmon 0 h₁ h₂
  obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
  have hroot : t' ^ 2 + t' + x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := ht.eq_zero
    simpa [hf, add_assoc] using this
  set φ := curveHom prm (vX prm) (vX_f prm) (vX_zero prm)
  have hφI : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, curveHom_var]
    simp [vX]
  have h0 := RingHom.mem_ker.mp (hφI hroot)
  rw [map_add, map_add, map_pow, curveHom_var] at h0
  exact no_root prm _ h0

end DartLean
