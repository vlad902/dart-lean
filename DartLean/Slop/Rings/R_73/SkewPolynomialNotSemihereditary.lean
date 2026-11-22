module

public import DartLean.Slop.OreExtension.SkewPolynomialRightCoherent
public import DartLean.RingProperties.P_71.Def

@[expose] public section

/-! # `R[Y; α]` is not left semihereditary when `α(c)` is a non-unit

Let `R` be a commutative domain, `α` any endomorphism, `0 ≠ c ∈ R` with `α(c)` not a unit.  Then
the left ideal `I = B Y + B c` of `B = R[Y; α]` is finitely generated but not projective
(`not_P_71_left_of_not_isUnit_phi`).

The presentation `B² → I`, `(f, h) ↦ fY + hc`, has kernel `B·k` with `k = (α(c), -Y)`: if
`fY + hc = 0` then `h₀c = 0`, so `h₀ = 0` and `h = h'Y`; then `fY = -h'Yc = -h'α(c)Y`, and
cancelling `Y` gives `f = -h'α(c)`.  If `I` were projective the presentation would split, giving a
retraction `ρ` of `B²` onto `B·k`; writing `ρ(eᵢ) = tᵢk`, `ρ(k) = k` reads
`(α(c)t₀ - Yt₁)k = k`, so `α(c)t₀ - Yt₁ = 1` (cancel `Y` in the second component), and the
constant term gives `α(c)·(t₀)₀ = 1`: `α(c)` is a unit.

This is the projective-dimension-two computation (PD2) for Bergman's ring
`RING_000073` (`c = Φ₁`), reduced to the splitting of one short exact sequence. -/

namespace DartLean

namespace R_73

open _root_.SkewPolynomial SkewRightCoherent

variable {R : Type*} [CommRing R] [MulSemiringAction (Multiplicative ℕ) R]

theorem X_mul_C (c : R) :
    (X : SkewPolynomial R) * C c = C ((φ : R →+* R) c) * X := by
  rw [← monomial_one_one_eq_X, monomial_mul_C, C_mul_monomial]
  simp

theorem coeff_X_mul_zero (t : SkewPolynomial R) : coeff ((X : SkewPolynomial R) * t) 0 = 0 := by
  rw [← monomial_one_one_eq_X, DartLean.SkewPolynomial.coeff_monomial_mul, ite_eq_right (by omega)]

/-- `(f, h) ↦ fY + hc`. -/
noncomputable def presMap (c : R) :
    (Fin 2 → SkewPolynomial R) →ₗ[SkewPolynomial R] SkewPolynomial R where
  toFun v := v 0 * X + v 1 * C c
  map_add' v w := by simp only [Pi.add_apply, add_mul]; abel
  map_smul' t v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

theorem presMap_apply (c : R) (v : Fin 2 → SkewPolynomial R) :
    presMap c v = v 0 * X + v 1 * C c := rfl

/-- The kernel generator `k = (α(c), -Y)`. -/
noncomputable def kerGen (c : R) : Fin 2 → SkewPolynomial R := ![C ((φ : R →+* R) c), -X]

theorem presMap_kerGen (c : R) : presMap c (kerGen c) = 0 := by
  simp [presMap_apply, kerGen, X_mul_C]

/-- The kernel of the presentation is `B·k`. -/
theorem exists_eq_smul_kerGen [IsDomain R] {c : R} (hc : c ≠ 0) {v : Fin 2 → SkewPolynomial R}
    (hv : presMap c v = 0) : ∃ t : SkewPolynomial R, v = t • kerGen c := by
  rw [presMap_apply] at hv
  have h0 : coeff (v 1) 0 = 0 := by
    have := congrArg (fun p => coeff p 0) hv
    simp only [coeff_add, DartLean.SkewPolynomial.coeff_mul_X_zero, DartLean.SkewPolynomial.coeff_mul_C,
      Function.iterate_zero_apply, zero_add, coeff_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hc
  set h' := shiftDown (v 1) with hh'
  have hv1 : v 1 = h' * X := (shiftDown_mul_X h0).symm
  have hv0 : v 0 = -(h' * C ((φ : R →+* R) c)) := by
    rw [hv1, mul_assoc, X_mul_C, ← mul_assoc, ← add_mul] at hv
    exact eq_neg_of_add_eq_zero_left (eq_zero_of_mul_X_eq_zero hv)
  refine ⟨-h', funext fun i => ?_⟩
  fin_cases i
  · simp [kerGen, hv0]
  · simp [kerGen, hv1]

/-- **`R[Y; α]` is not left semihereditary** when some nonzero `c` has `α(c)` a non-unit: the
finitely generated left ideal `BY + Bc` is not projective. -/
theorem not_P_71_left_of_not_isUnit_phi [IsDomain R] {c : R} (hc : c ≠ 0) (hnu : ¬ IsUnit ((φ : R →+* R) c)) :
    ¬ P_71.left (SkewPolynomial R) := by
  classical
  intro hP
  set B := SkewPolynomial R
  set I : Ideal B := Ideal.span {X, C c} with hI
  have hfg : I.FG := ⟨{X, C c}, by rw [hI]; simp⟩
  have hproj := hP I hfg
  have hmem : ∀ v : Fin 2 → B, presMap c v ∈ I := fun v =>
    Ideal.mem_span_pair.mpr ⟨v 0, v 1, rfl⟩
  set π : (Fin 2 → B) →ₗ[B] I := (presMap c).codRestrict I hmem with hπ
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
    exact ⟨![a, b], Subtype.ext (by rw [hπ, LinearMap.codRestrict_apply, presMap_apply]; simpa using hab)⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  set r : (Fin 2 → B) →ₗ[B] (Fin 2 → B) := LinearMap.id - s ∘ₗ π with hr
  have hrker : ∀ v, presMap c (r v) = 0 := by
    intro v
    have h1 : π (s (π v)) = π v := LinearMap.congr_fun hs (π v)
    have h2 : presMap c (s (π v)) = presMap c v := congrArg Subtype.val h1
    simp [hr, map_sub, h2]
  have hrk : r (kerGen c) = kerGen c := by
    have : π (kerGen c) = 0 := Subtype.ext (presMap_kerGen c)
    simp [hr, this]
  obtain ⟨t₀, ht₀⟩ := exists_eq_smul_kerGen hc (hrker (Pi.single 0 1))
  obtain ⟨t₁, ht₁⟩ := exists_eq_smul_kerGen hc (hrker (Pi.single 1 1))
  have hk : kerGen c = C ((φ : R →+* R) c) • (Pi.single 0 1 : Fin 2 → B)
      + (-X : B) • (Pi.single 1 1 : Fin 2 → B) := by
    funext i; fin_cases i <;> simp [kerGen]
  set u : B := C ((φ : R →+* R) c) * t₀ + (-X) * t₁ with hu
  have hku : kerGen c = u • kerGen c := by
    conv_lhs => rw [← hrk, hk]
    rw [map_add, map_smul, map_smul, ht₀, ht₁, smul_smul, smul_smul, ← add_smul]
  have hu1 : u = 1 := by
    have h1 := congrFun hku 1
    have h1' : (-X : B) = u * -X := by simpa [kerGen] using h1
    have h2 : (u - 1) * X = 0 := by
      have h3 : u * X = X := neg_inj.mp ((mul_neg u (X : B)).symm.trans h1'.symm)
      rw [sub_mul, one_mul, h3, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mul_X_eq_zero h2)
  have hcoeff : coeff u 0 = 1 := by rw [hu1]; exact coeff_one_zero
  rw [hu, coeff_add, DartLean.SkewPolynomial.coeff_C_mul, neg_mul, coeff_neg, coeff_X_mul_zero,
    neg_zero, add_zero] at hcoeff
  exact hnu (isUnit_iff_exists_inv.mpr ⟨_, hcoeff⟩)

end R_73

end DartLean
