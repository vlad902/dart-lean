module

public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import MathlibPRs.PR29703.RingTheory.RegularLocalRing.Syzygy

@[expose] public section

/-! # Infinite weak global dimension through a map with a small kernel

Let `F : R → D` be a ring hom of commutative rings into a domain, and `s ∈ R` an element with

* `s · ker F = 0`, and
* every `p ∈ D` has `F(s)ᵏ p ∈ F(R)` for some `k`.

Then for every submonoid `T ⊆ D⁰` containing `F s`, the localization `D_T` is also the localization
of `R` at `F⁻¹(T)` (`isLocalization_comap`): `R[s⁻¹] = D[F(s)⁻¹]`.  Since weak global dimension
does not grow under localization, `R` inherits every lower bound of the localizations `D_T`
(`weakGlobalDim_eq_top_of_kernel`).  For `D` a polynomial ring in infinitely many variables over a
domain, each `D_T` can be chosen to be `K[x₁, …, xₙ]` with `F s` among the inverted elements
(`exists_localization_mvPolynomial_fin`), so `w.gl.dim R = ∞`.

This is how Kerr's ring `R_169` (`F : R_169 → ℚ[u, xᵢ, yᵢ]` with kernel `ℚγ`, `xᵢ γ = 0`) gets
infinite weak global dimension.
-/

universe u

open CategoryTheory

namespace DartLean

namespace R_169

variable {R D : Type u} [CommRing R] [CommRing D]

/-- `D_T` is the localization of `R` at `F⁻¹(T)` when `s · ker F = 0`, `F(s) ∈ T` and `F(s)`
clears all denominators of `D` over `F(R)`. -/
theorem isLocalization_comap (F : R →+* D) (s : R) (h1 : ∀ r, F r = 0 → s * r = 0)
    (h2 : ∀ p : D, ∃ (k : ℕ) (r : R), F s ^ k * p = F r)
    (T : Submonoid D) (hT : T ≤ nonZeroDivisors D) (hs : F s ∈ T)
    (B : Type u) [CommRing B] [Algebra D B] [IsLocalization T B] :
    letI : Algebra R B := ((algebraMap D B).comp F).toAlgebra
    IsLocalization (T.comap F) B := by
  let _ : Algebra R B := ((algebraMap D B).comp F).toAlgebra
  have hmap : ∀ x : R, algebraMap R B x = algebraMap D B (F x) := fun _ => rfl
  rw [isLocalization_iff]
  refine ⟨fun m => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · rw [hmap]; exact IsLocalization.map_units B (⟨F m, m.property⟩ : T)
  · obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.surj T z
    obtain ⟨k, r1, hr1⟩ := h2 p
    obtain ⟨l, r2, hr2⟩ := h2 t
    have hmem : r2 * s ^ k ∈ T.comap F := by
      change F (r2 * s ^ k) ∈ T
      rw [map_mul, ← hr2, map_pow]
      exact T.mul_mem (T.mul_mem (T.pow_mem hs l) t.property) (T.pow_mem hs k)
    refine ⟨⟨r1 * s ^ l, ⟨r2 * s ^ k, hmem⟩⟩, ?_⟩
    change z * algebraMap R B (r2 * s ^ k) = algebraMap R B (r1 * s ^ l)
    have e1 : F (r2 * s ^ k) = F s ^ l * t * F s ^ k := by rw [map_mul, ← hr2, map_pow]
    have e2 : F (r1 * s ^ l) = F s ^ k * p * F s ^ l := by rw [map_mul, ← hr1, map_pow]
    rw [hmap, hmap, e1, e2]
    simp only [map_mul, map_pow]
    have hpt' : z * algebraMap D B t = algebraMap D B p := hpt
    calc z * (algebraMap D B (F s) ^ l * algebraMap D B t * algebraMap D B (F s) ^ k)
        = (z * algebraMap D B t) * (algebraMap D B (F s) ^ k * algebraMap D B (F s) ^ l) := by
          ring
      _ = _ := by rw [hpt']; ring
  · rw [hmap, hmap, IsLocalization.eq_iff_exists T] at h
    obtain ⟨c, hc⟩ := h
    have hxy : F x = F y := (mul_cancel_left_mem_nonZeroDivisors (hT c.property)).mp hc
    refine ⟨⟨s, hs⟩, ?_⟩
    have := h1 (x - y) (by rw [map_sub, hxy, sub_self])
    rw [mul_sub, sub_eq_zero] at this
    exact this

/-- **Lower bounds on weak global dimension through `F`.**  If, for every `n`, some localization
`D_T` with `F s ∈ T ⊆ D⁰` is a polynomial ring in `n` variables over a field, then
`w.gl.dim R = ∞`. -/
theorem weakGlobalDim_eq_top_of_kernel [IsDomain D] (F : R →+* D) (s : R)
    (h1 : ∀ r, F r = 0 → s * r = 0) (h2 : ∀ p : D, ∃ (k : ℕ) (r : R), F s ^ k * p = F r)
    (hT : ∀ n : ℕ, ∃ T : Submonoid D, T ≤ nonZeroDivisors D ∧ F s ∈ T ∧
      ∃ (K : Type u) (_ : Field K), Nonempty (Localization T ≃+* MvPolynomial (Fin n) K)) :
    weakGlobalDim R = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  obtain ⟨T, hTle, hsT, K, _, ⟨φ⟩⟩ := hT (m + 1)
  let _ : Algebra R (Localization T) := ((algebraMap D (Localization T)).comp F).toAlgebra
  have hloc : IsLocalization (T.comap F) (Localization T) :=
    isLocalization_comap F s h1 h2 T hTle hsT (Localization T)
  let ψ : Localization (T.comap F) ≃+* MvPolynomial (Fin (m + 1)) K :=
    (IsLocalization.algEquiv (T.comap F) (Localization (T.comap F))
      (Localization T)).toRingEquiv.trans φ
  have hwl : weakGlobalDim (Localization (T.comap F)) ≤ m :=
    weakGlobalDim_localization_le (T.comap F) hm
  have : IsNoetherianRing (Localization (T.comap F)) := isNoetherianRing_of_ringEquiv _ ψ.symm
  rw [← globalDimension_eq_weakGlobalDim, globalDimension_eq_of_ringEquiv ψ,
    Hilberts_Syzygy.{u, u} K] at hwl
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hwl
  norm_cast at hwl
  omega

/-- **Polynomial localizations avoiding a variable.**  If `σ ≃ Fin n ⊕ τ` sends `v` to the
`τ`-side, then `D₀[σ]` has a localization `K[x₁, …, xₙ]` (invert the nonzero polynomials in the
`τ`-variables) in which `X v` is among the inverted elements. -/
theorem exists_localization_mvPolynomial_fin {σ τ : Type u} (D₀ : Type u) [CommRing D₀]
    [IsDomain D₀] (n : ℕ) (e : σ ≃ Fin n ⊕ τ) (v : σ) (t : τ) (hv : e v = Sum.inr t) :
    ∃ T : Submonoid (MvPolynomial σ D₀), T ≤ nonZeroDivisors (MvPolynomial σ D₀) ∧
      MvPolynomial.X v ∈ T ∧ ∃ (K : Type u) (_ : Field K),
        Nonempty (Localization T ≃+* MvPolynomial (Fin n) K) := by
  classical
  let A := MvPolynomial τ D₀
  let K := FractionRing A
  let eq : MvPolynomial σ D₀ ≃+* MvPolynomial (Fin n) A :=
    ((MvPolynomial.renameEquiv D₀ e).trans (MvPolynomial.sumAlgEquiv D₀ (Fin n) τ)).toRingEquiv
  let M : Submonoid (MvPolynomial (Fin n) A) := (nonZeroDivisors A).map MvPolynomial.C
  let _ : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) K) :=
    MvPolynomial.algebraMvPolynomial
  have hloc : IsLocalization M (MvPolynomial (Fin n) K) := MvPolynomial.isLocalization _ _
  let _ : Algebra (MvPolynomial σ D₀) (MvPolynomial (Fin n) K) :=
    ((algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) K)).comp
      eq.symm.symm.toRingHom).toAlgebra
  have h2 : IsLocalization (M.map eq.symm) (MvPolynomial (Fin n) K) :=
    IsLocalization.isLocalization_of_base_ringEquiv M (MvPolynomial (Fin n) K) eq.symm
  have hXv : eq (MvPolynomial.X v) = MvPolynomial.C (MvPolynomial.X t) := by
    simp [eq, hv]
  refine ⟨M.map eq.symm, ?_, ?_, K, inferInstance,
    ⟨(IsLocalization.algEquiv (M.map eq.symm) (Localization (M.map eq.symm))
      (MvPolynomial (Fin n) K)).toRingEquiv⟩⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    have : (MvPolynomial.C a : MvPolynomial (Fin n) A) = 0 := by
      simpa using congrArg eq h0
    exact nonZeroDivisors.ne_zero ha (MvPolynomial.C_eq_zero.mp this)
  · refine ⟨MvPolynomial.C (MvPolynomial.X t), ⟨MvPolynomial.X t,
      mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero t), rfl⟩, ?_⟩
    rw [← hXv, RingEquiv.symm_apply_apply]

end R_169

end DartLean
