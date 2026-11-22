module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.Rings.R_127.Properties
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is a local complete intersection (`PROP_000129`)

Nagata computes the completion `k[[x,y,W]]/(W² − z)`; we avoid completions altogether
(the recipe of `R_64/P_129.lean`):

* `S` is a regular local ring of dimension `2`: `𝔪_S = (x, y)` (`R_127.N.maximalIdeal_eq_span`)
  and `0 ⊊ xS ⊊ 𝔪_S` is a chain of primes (`xS` is prime, `y ∉ xS`);
* `B = S[W]_𝔭` with `𝔭` the preimage of `𝔪_R` is regular local
  (`Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal`, since
  `𝔭 ∩ S = 𝔪_S`);
* `R = S[W]/(W² − z)` is local, so it is its own localization at `𝔪_R`, i.e.
  `R ≅ B/(W² − z)B`, and `[W² − z]` is a regular sequence in the domain `B`.

`quotient_isCompleteIntersectionLocalRing_iff` concludes. -/

namespace R_127

open Polynomial IsLocalRing RingTheory.Sequence R_127.N

variable (prm : R_127.Param.{u})

instance : IsNoetherianRing (S_127 prm) := isNoetherianRing_S prm

instance isPrime_span_xS : (Ideal.span {xS prm}).IsPrime :=
  (Ideal.span_singleton_prime (xS_ne_zero prm)).mpr (xS_prime prm)

theorem span_xS_lt : Ideal.span {xS prm} < maximalIdeal (S_127 prm) := by
  refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (xS_mem_maximalIdeal prm))
    fun h => ?_
  have hy : yS prm ∈ Ideal.span {xS prm} := h ▸ yS_mem_maximalIdeal prm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
  exact R_127.not_xA_dvd_yA prm ⟨toA prm c, by rw [← toA_yS, hc, map_mul, toA_xS]⟩

theorem two_le_ringKrullDim : (2 : WithBot ℕ∞) ≤ ringKrullDim (S_127 prm) := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h := Ideal.height_add_one_le_of_lt_of_isPrime (span_xS_lt prm)
  have h1 := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (xS_ne_zero prm))
  have h2 : (2 : ℕ∞) ≤ (maximalIdeal (S_127 prm)).height :=
    le_trans (by simpa [one_add_one_eq_two] using add_le_add_left h1 1) h
  exact (WithBot.coe_le_coe.mpr h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)

theorem spanFinrank_le : (maximalIdeal (S_127 prm)).spanFinrank ≤ 2 := by
  rw [maximalIdeal_eq_span]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  simp

/-- **`S` is a regular local ring** (of dimension `2`). -/
instance isRegularLocalRing_S : IsRegularLocalRing (S_127 prm) :=
  .of_spanFinrank_maximalIdeal_le _
    (le_trans (by exact_mod_cast spanFinrank_le prm) (two_le_ringKrullDim prm))

/-- `Q = S[W]/(W² − z)`, a copy of `R_127` with its quotient structure visible. -/
abbrev Q : Type u := Polynomial (S_127 prm) ⧸ Ideal.span {f_127 prm}

instance : IsLocalRing (Q prm) := R_127_isLocalRing prm

theorem comap_maximalIdeal :
    ((maximalIdeal (Q prm)).comap (Ideal.Quotient.mk (Ideal.span {f_127 prm}))).comap
      (C : S_127 prm →+* Polynomial (S_127 prm)) = maximalIdeal (S_127 prm) := by
  ext s
  simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h := R_127.Core.isUnit_iff_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm) (a := 0) (b := s)
  simp only [map_zero, zero_mul, zero_add] at h
  exact not_congr h

/-- The prime of `S[W]` under `𝔪_R`. -/
noncomputable def p : Ideal (Polynomial (S_127 prm)) :=
  (maximalIdeal (Q prm)).comap (Ideal.Quotient.mk (Ideal.span {f_127 prm}))

instance p_isPrime : (p prm).IsPrime := Ideal.comap_isPrime _ _

/-- `B = S[W]_𝔭`. -/
abbrev B : Type u := Localization.AtPrime (p prm)

/-- Pinned `CommRing B` (see `R_64/P_129.lean`). -/
noncomputable instance instCommRingB : CommRing (B prm) :=
  inferInstanceAs (CommRing (Localization (p prm).primeCompl))

instance B_isRegularLocalRing : IsRegularLocalRing (B prm) :=
  Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal (S_127 prm) (p prm)
    (comap_maximalIdeal prm)

/-- `W² − z ∈ B`. -/
noncomputable def g : B prm := algebraMap (Polynomial (S_127 prm)) (B prm) (f_127 prm)

theorem J_eq : (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm))
    = Ideal.span {g prm} := by
  rw [Ideal.map_span]
  simp [g]

/-- `B ⧸ (W² − z)B ≅ R`. -/
noncomputable def quotEquiv :
    (B prm ⧸ (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm)))
      ≃+* Q prm := by
  have hsub : Algebra.algebraMapSubmonoid (Q prm) (p prm).primeCompl
      = (maximalIdeal (Q prm)).primeCompl := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa [Ideal.primeCompl, p] using hr
    · intro hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r, by simpa [Ideal.primeCompl, p] using hx, rfl⟩
  have hloc : IsLocalization (maximalIdeal (Q prm)).primeCompl
      (B prm ⧸ (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm))) := by
    rw [← hsub]; infer_instance
  have e1 := IsLocalization.algEquiv (maximalIdeal (Q prm)).primeCompl
    (Localization.AtPrime (maximalIdeal (Q prm)))
    (B prm ⧸ (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm)))
  have e2 : Q prm ≃+* Localization.AtPrime (maximalIdeal (Q prm)) :=
    (IsLocalization.atUnits (Q prm) (maximalIdeal (Q prm)).primeCompl
      (fun x hx ↦ notMem_maximalIdeal.mp hx)).toRingEquiv
  exact (e2.trans e1.toRingEquiv).symm

theorem J_ne_top :
    (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm)) ≠ ⊤ := by
  have : Nontrivial
      (B prm ⧸ (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm))) :=
    (quotEquiv prm).nontrivial
  exact Submodule.Quotient.nontrivial_iff.mp this

theorem g_ne_zero : g prm ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (Polynomial (S_127 prm)) (B prm)) :=
    IsLocalization.injective (B prm) (p prm).primeCompl_le_nonZeroDivisors
  refine (R_127.Core.quad_monic (zS_127 prm)).ne_zero (hinj ?_)
  rw [map_zero]
  exact h

theorem isRegular_g : IsRegular (B prm) [g prm] := by
  refine ⟨IsWeaklyRegular.cons ?_ (IsWeaklyRegular.nil _ _), ?_⟩
  · exact fun a b hab => mul_left_cancel₀ (g_ne_zero prm) hab
  · intro h
    refine J_ne_top prm ?_
    rw [J_eq]
    rw [Ideal.ofList_singleton] at h
    have h2 : (Ideal.span {g prm} • ⊤ : Ideal (B prm)) = Ideal.span {g prm} := by
      ext x; simp
    rw [h2] at h
    exact h.symm

theorem isCompleteIntersectionLocalRing_quot :
    IsCompleteIntersectionLocalRing
      (B prm ⧸ (Ideal.span {f_127 prm}).map (algebraMap (Polynomial (S_127 prm)) (B prm))) :=
  (quotient_isCompleteIntersectionLocalRing_iff (B prm) _ (J_ne_top prm)).mpr
    ⟨[g prm], by rw [J_eq, Ideal.ofList_singleton], isRegular_g prm⟩

end R_127

/-- **`RING_000127` is a local complete intersection** (`PROP_000129`): a regular local ring
`S[W]_𝔭` modulo the single nonzero element `W² − z` (Nagata, *Local Rings*, App. Ex. 7). -/
@[dart_ring_property]
theorem P_129_R_127 (prm : R_127.Param.{u}) : P_129 (R_127 prm) := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  have := R_127.isCompleteIntersectionLocalRing_quot prm
  have : IsNoetherianRing (R_127.Q prm) :=
    isNoetherianRing_of_ringEquiv _ (R_127.quotEquiv prm)
  have : IsCompleteIntersectionLocalRing (R_127.Q prm) :=
    isCompleteIntersectionLocalRing_of_ringEquiv (R_127.quotEquiv prm)
  exact this
end DartLean
