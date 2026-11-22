module

public import DartLean.Slop.Excellence.EssentiallyFiniteTypeJ0
public import DartLean.Slop.Rings.R_127.P_129
public import DartLean.Slop.Rings.R_127.P_120
public import DartLean.Slop.Dimension.RingKrullDimAux

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is J-2 (`PROP_000134`)

Stacks 07PC (`isJ2_of_forall_hasFiniteJ0Models`): every `R ⧸ 𝔭` has finite J-0 models.

* `x ∉ 𝔭`: `R[1/x]` is essentially of finite type over `k` — every `z_{i+1}` lies in
  `k[x^{±1}, y, z]` (`R_127.N.exists_xA_pow_mul_eq_evalA`), so every `s ∈ S` satisfies
  `s · xᵐ·(unit) ∈ k[x, y, z]`, and `R = S ⊕ SW` (`EssFTAway` with `G = {x, y, z, W}`); this
  passes to `R ⧸ 𝔭`, and `EssFTJ0.hasFiniteJ0Models_of_essFTAway` applies.
* `x ∈ 𝔭`: `dim R ≤ dim S = 2` (`R` is finite over the regular local ring `S` of dimension `2`),
  so `dim R ⧸ 𝔭 ≤ dim R ⧸ xR ≤ 1`; the local ring `R ⧸ 𝔭` has finite spectrum
  (`finite_primeSpectrum_of_krullDimLE_one`), hence finite J-0 models.

The characteristic plays no role. -/

namespace R_127.P134

open Polynomial R_127.N EssFTJ0

variable (prm : R_127.Param.{u})

/-- `S → R`. -/
noncomputable def ι : S_127 prm →+* R_127 prm := (Ideal.Quotient.mk (Ideal.span {f_127 prm})).comp C

/-- `R` as a `k`-algebra. -/
@[instance_reducible]
noncomputable def algK : Algebra (R_127k prm) (R_127 prm) := ((ι prm).comp (kS prm)).toAlgebra

/-- `R` as an `S`-algebra (`AdjoinRoot`). -/
@[instance_reducible]
noncomputable def algS : Algebra (S_127 prm) (R_127 prm) :=
  inferInstanceAs (Algebra _ (AdjoinRoot (f_127 prm)))

/-- `W ∈ R`. -/
noncomputable def WR : R_127 prm := Ideal.Quotient.mk (Ideal.span {f_127 prm}) X

/-- The generators `x, y, z, W`. -/
noncomputable def G : Set (R_127 prm) := {ι prm (xS prm), ι prm (yS prm), ι prm (zS_127 prm), WR prm}

theorem mem_adjoin_evalXYZ (φ : Polynomial (Polynomial (Polynomial (R_127k prm)))) :
    let := algK prm
    ι prm (evalXYZ prm φ) ∈ Algebra.adjoin (R_127k prm) (G prm) := by
  let := algK prm
  set Ad := Algebra.adjoin (R_127k prm) (G prm)
  let g' : Polynomial (Polynomial (Polynomial (R_127k prm))) →+* Ad :=
    eval₂RingHom (eval₂RingHom (eval₂RingHom (algebraMap (R_127k prm) Ad)
      ⟨ι prm (xS prm), Algebra.subset_adjoin (by simp [G])⟩)
      ⟨ι prm (yS prm), Algebra.subset_adjoin (by simp [G])⟩)
      ⟨ι prm (zS_127 prm), Algebra.subset_adjoin (by simp [G])⟩
  have h : (ι prm).comp (evalXYZ prm) = (Ad.val : Ad →+* R_127 prm).comp g' := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [g', evalXYZ]
          rfl
        · simp [g', evalXYZ, xS]
      · simp [g', evalXYZ, yS]
    · simp [g', evalXYZ]
  have := congrArg (fun f => f φ) h
  simp only [RingHom.comp_apply] at this
  rw [this]
  exact (g' φ).property

/-- Every `s ∈ S` has `s·u = c` with `c, u ∈ k[x, y, z]` and `u = xᵐ·(unit)`. -/
theorem exists_S (s : S_127 prm) :
    let := algK prm
    ∃ c ∈ Algebra.adjoin (R_127k prm) (G prm), ∃ u ∈ Algebra.adjoin (R_127k prm) (G prm),
      ∃ m : ℕ, ∃ v : R_127 prm, IsUnit v ∧ u = ι prm (xS prm) ^ m * v ∧ ι prm s * u = c := by
  let := algK prm
  obtain ⟨⟨t, mm⟩, rfl⟩ := IsLocalization.mk'_surjective (I_127 prm).primeCompl s
  obtain ⟨a, φ, hφ⟩ := exists_xA_pow_mul_eq_evalA prm t.val t.property
  obtain ⟨b, ψ, hψ⟩ := exists_xA_pow_mul_eq_evalA prm (mm : R_127T prm).val (mm : R_127T prm).property
  have hS : ∀ (n : ℕ) (t' : R_127T prm) (χ : Polynomial (Polynomial (Polynomial (R_127k prm)))),
      R_127.Core.xA (R_127k prm) ^ n * t'.val = evalA prm χ →
      xS prm ^ n * algebraMap (R_127T prm) (S_127 prm) t' = evalXYZ prm χ := by
    intro n t' χ h
    apply toA_injective prm
    rw [map_mul, map_pow, toA_xS, toA_algebraMap, ← RingHom.comp_apply, toA_comp_evalXYZ]
    exact h
  have hφS := hS a t φ hφ
  have hψS := hS b mm ψ hψ
  have hx : ι prm (xS prm) ∈ Algebra.adjoin (R_127k prm) (G prm) :=
    Algebra.subset_adjoin (by simp [G])
  refine ⟨ι prm (xS prm) ^ b * ι prm (evalXYZ prm φ),
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx _) (mem_adjoin_evalXYZ prm φ),
    ι prm (evalXYZ prm ψ) * ι prm (xS prm) ^ a,
    Subalgebra.mul_mem _ (mem_adjoin_evalXYZ prm ψ) (Subalgebra.pow_mem _ hx _),
    a + b, ι prm (algebraMap (R_127T prm) (S_127 prm) mm),
    (IsLocalization.map_units (S_127 prm) mm).map (ι prm), ?_, ?_⟩
  · rw [← hψS, map_mul, map_pow]; ring
  · have hspec := IsLocalization.mk'_spec (S_127 prm) t mm
    rw [← hψS, ← hφS]
    simp only [map_mul, map_pow]
    rw [← hspec, map_mul]
    ring

/-- **`R[1/x]` is essentially of finite type over `k`.** -/
theorem essFTAway : letI := algK prm; EssFTAway (R_127k prm) (G prm) (ι prm (xS prm)) := by
  let := algK prm
  refine ⟨((((Set.finite_singleton _).insert _).insert _).insert _), fun r => ?_⟩
  obtain ⟨a, b, rfl⟩ := R_127.P120.exists_normal_form prm r
  obtain ⟨ca, hca, ua, hua, ma, va, hva, rfl, ha⟩ := exists_S prm a
  obtain ⟨cb, hcb, ub, hub, mb, vb, hvb, rfl, hb⟩ := exists_S prm b
  have hW : WR prm ∈ Algebra.adjoin (R_127k prm) (G prm) := Algebra.subset_adjoin (by simp [G])
  refine ⟨ca * (ι prm (xS prm) ^ mb * vb) * WR prm + cb * (ι prm (xS prm) ^ ma * va),
    Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hca hub) hW)
      (Subalgebra.mul_mem _ hcb hua),
    (ι prm (xS prm) ^ ma * va) * (ι prm (xS prm) ^ mb * vb), Subalgebra.mul_mem _ hua hub,
    ma + mb, va * vb, hva.mul hvb, by ring, ?_⟩
  have e : R_127.P120.mkR prm (C a * X + C b) = ι prm a * WR prm + ι prm b := by
    simp [R_127.P120.mkR, ι, WR]
  rw [e, ← ha, ← hb]
  ring

theorem xR_ne_zero : ι prm (xS prm) ≠ 0 := by
  intro h0
  have := congrArg (R_127.toAR prm) h0
  rw [map_zero] at this
  exact R_127.Core.xA_ne_zero ((R_127.toAR_xR prm).symm.trans this)

/-- `dim R ≤ 2`. -/
theorem ringKrullDim_le_two : ringKrullDim (R_127 prm) ≤ 2 := by
  let := algS prm
  have : Module.Finite (S_127 prm) (R_127 prm) :=
    (R_127.Core.quad_monic (zS_127 prm)).finite_adjoinRoot
  have : Algebra.IsIntegral (S_127 prm) (R_127 prm) := inferInstance
  refine (TauCeti.ringKrullDim_le_of_isIntegral (R := S_127 prm) (S := R_127 prm)).trans ?_
  rw [← (isRegularLocalRing_iff (S_127 prm)).mp (R_127.isRegularLocalRing_S prm)]
  exact_mod_cast R_127.spanFinrank_le prm

end R_127.P134

open R_127.P134 in
/-- **`RING_000127` is J-2** (`PROP_000134`), for every member (any characteristic). -/
@[dart_ring_property]
theorem P_134_R_127 (prm : R_127.Param.{u}) : P_134 (R_127 prm) := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  have : IsNoetherianRing (R_127 prm) := P_64_left_R_127 prm
  obtain ⟨hdom, -⟩ := R_127.isDomain_isIntegrallyClosed prm
  let := algK prm
  refine isJ2_of_forall_hasFiniteJ0Models fun p hp => ?_
  by_cases hx : ι prm (R_127.N.xS prm) ∈ p
  · have hxnzd : ι prm (R_127.N.xS prm) ∈ nonZeroDivisors (R_127 prm) :=
      mem_nonZeroDivisors_of_ne_zero (xR_ne_zero prm)
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxnzd
    have h2 : ringKrullDim (R_127 prm ⧸ Ideal.span {ι prm (R_127.N.xS prm)}) ≤ 1 :=
      DartLean.le_one_of_add_one_le_two (h1.trans (ringKrullDim_le_two prm))
    have h3 : ringKrullDim (R_127 prm ⧸ p) ≤ 1 :=
      (ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem p).mpr hx))
        (Ideal.Quotient.factor_surjective _)).trans h2
    have : Ring.KrullDimLE 1 (R_127 prm ⧸ p) := Ring.krullDimLE_iff.mpr (by exact_mod_cast h3)
    have : Nontrivial (R_127 prm ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    have : IsLocalRing (R_127 prm ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : Finite (PrimeSpectrum (R_127 prm ⧸ p)) :=
      finite_primeSpectrum_of_krullDimLE_one _
        ((Set.finite_singleton (IsLocalRing.maximalIdeal (R_127 prm ⧸ p))).subset
          fun I hI => IsLocalRing.eq_maximalIdeal hI)
    exact hasFiniteJ0Models_of_finite_primeSpectrum _
  · refine EssFTJ0.hasFiniteJ0Models_of_essFTAway (R_127k prm) (R_127 prm ⧸ p) _ _ ?_
      ((essFTAway prm).map (Ideal.Quotient.mkₐ (R_127k prm) p)
        (Ideal.Quotient.mkₐ_surjective (R_127k prm) p))
    rw [Ideal.Quotient.mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hx

end DartLean
