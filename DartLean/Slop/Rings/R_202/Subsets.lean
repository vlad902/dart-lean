module

public import DartLean.Slop.Rings.R_202.Dimension
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Funext
public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.SocleReduced
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_202_zeroDivisors_eq : zeroDivisors R_202 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_202_nilpotents_eq : nilpotents R_202 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_202_idempotents_eq : idempotents R_202 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

/-- The Jacobson radical of the sphere ring is zero: it is a Jacobson ring (a finitely generated
`ℝ`-algebra) and a domain. -/
@[dart_ring_fact]
theorem R_202_jacobson_eq : Ring.jacobson R_202 = ⊥ := by
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out' _ Ideal.isRadical_bot

/-- Both singular ideals of the sphere ring are zero: it is reduced. -/
@[dart_ring_fact]
theorem R_202_singularIdeal_eq : singularIdeal R_202 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- The socle of the sphere ring is zero: a domain which is not a field has no minimal ideals. -/
@[dart_ring_fact]
theorem R_202_socle_eq : Ring.socle R_202 = ⊥ :=
  socle_eq_bot_of_isReduced
    (fun e he ↦ by simpa using (Set.ext_iff.mp R_202_idempotents_eq e).mp he)
    R_202_not_isField

namespace R_202

/-! ### Units of the sphere ring

In `S = ℝ[y, z][θ]/(θ² + f)`, `f = y² + z² − 1`, every element is `a + bθ`, and the conjugation
`θ ↦ −θ` gives the norm `(a + bθ)(a − bθ) = a² + b² f ∈ ℝ[y, z]`.  A unit has a unit norm, i.e. a
nonzero constant.  Restricting to a line `t ↦ t·p` through the origin with `b(p) ≠ 0`,
`a² + b²(ρt² − 1)` (`ρ = |p|² > 0`) has a positive coefficient in degree
`max(2 deg a, 2 deg b + 2) ≥ 2`, so it is not constant unless `b = 0`; then `a² ∈ ℝˣ` forces
`a ∈ ℝˣ`. -/

abbrev A2 := MvPolynomial (Fin 2) ℝ

local notation "S2" => AdjoinRoot g_202

theorem root_sq : AdjoinRoot.root g_202 ^ 2 = -AdjoinRoot.of g_202 f_91 := by
  have h := AdjoinRoot.eval₂_root g_202
  rw [g_202, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact eq_neg_of_add_eq_zero_left h

theorem exists_rep (u : S2) : ∃ a b : A2, u = AdjoinRoot.of g_202 a +
    AdjoinRoot.of g_202 b * AdjoinRoot.root g_202 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
  have hq : (p %ₘ g_202).degree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt p g_202_monic (fun h => by
      have := g_202_natDegree; rw [h, Polynomial.natDegree_one] at this; omega)
    rw [g_202_natDegree] at this
    exact Polynomial.degree_le_of_natDegree_le (n := 1) (by omega)
  refine ⟨(p %ₘ g_202).coeff 0, (p %ₘ g_202).coeff 1, ?_⟩
  have h1 : AdjoinRoot.mk g_202 p = AdjoinRoot.mk g_202 (p %ₘ g_202) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div p g_202]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [h1, Polynomial.eq_X_add_C_of_degree_le_one hq]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp
  ring

/-- The conjugation `θ ↦ −θ`. -/
noncomputable def conj : S2 →+* S2 :=
  AdjoinRoot.lift (AdjoinRoot.of g_202) (-AdjoinRoot.root g_202) (by
    have h := AdjoinRoot.eval₂_root g_202
    rw [g_202, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h ⊢
    rw [neg_sq]; exact h)

theorem conj_of (a : A2) : conj (AdjoinRoot.of g_202 a) = AdjoinRoot.of g_202 a :=
  AdjoinRoot.lift_of _

theorem conj_root : conj (AdjoinRoot.root g_202) = -AdjoinRoot.root g_202 :=
  AdjoinRoot.lift_root _

theorem mul_conj (a b : A2) :
    (AdjoinRoot.of g_202 a + AdjoinRoot.of g_202 b * AdjoinRoot.root g_202) *
      conj (AdjoinRoot.of g_202 a + AdjoinRoot.of g_202 b * AdjoinRoot.root g_202) =
      AdjoinRoot.of g_202 (a ^ 2 + b ^ 2 * f_91) := by
  rw [map_add, map_mul, conj_of, conj_of, conj_root, map_add, map_mul, map_pow, map_pow]
  linear_combination (-(AdjoinRoot.of g_202 b) ^ 2) * root_sq

theorem of_injective : Function.Injective (AdjoinRoot.of g_202) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by
    rw [Polynomial.degree_eq_natDegree g_202_monic.ne_zero, g_202_natDegree]; decide)

theorem isUnit_norm {a b : A2}
    (hu : IsUnit (AdjoinRoot.of g_202 a + AdjoinRoot.of g_202 b * AdjoinRoot.root g_202)) :
    IsUnit (a ^ 2 + b ^ 2 * f_91) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨c, d, rfl⟩ := exists_rep v
  have hc : conj (AdjoinRoot.of g_202 a + AdjoinRoot.of g_202 b * AdjoinRoot.root g_202) *
      conj (AdjoinRoot.of g_202 c + AdjoinRoot.of g_202 d * AdjoinRoot.root g_202) = 1 := by
    rw [← map_mul, hv, map_one]
  have h1 : AdjoinRoot.of g_202 ((a ^ 2 + b ^ 2 * f_91) * (c ^ 2 + d ^ 2 * f_91)) =
      AdjoinRoot.of g_202 1 := by
    rw [map_mul, ← mul_conj, ← mul_conj, map_one]
    linear_combination
      (conj (AdjoinRoot.of g_202 a + AdjoinRoot.of g_202 b * AdjoinRoot.root g_202) *
        conj (AdjoinRoot.of g_202 c + AdjoinRoot.of g_202 d * AdjoinRoot.root g_202)) * hv + hc
  exact IsUnit.of_mul_eq_one _ (of_injective h1)

/-- Restriction to the line `t ↦ t·p`. -/
noncomputable def line (p : Fin 2 → ℝ) : A2 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i => Polynomial.C (p i) * Polynomial.X

theorem eval_one_line (p : Fin 2 → ℝ) (q : A2) :
    (line p q).eval 1 = MvPolynomial.eval p q := by
  have : (Polynomial.aeval (1 : ℝ)).comp (line p) = MvPolynomial.aeval p := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [line]
  have h := congrArg (fun φ : A2 →ₐ[ℝ] ℝ => φ q) this
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem line_f_91 (p : Fin 2 → ℝ) :
    line p f_91 = Polynomial.C (p 0 ^ 2 + p 1 ^ 2) * Polynomial.X ^ 2 - 1 := by
  simp [line, f_91]
  ring

/-- The key one-variable fact. -/
theorem not_isUnit_sq_add (A B : Polynomial ℝ) (hB : B ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsUnit (A ^ 2 + B ^ 2 * (Polynomial.C ρ * Polynomial.X ^ 2 - 1)) := by
  intro hu
  set L : Polynomial ℝ := Polynomial.C ρ * Polynomial.X ^ 2 - 1
  have hLdeg : L.natDegree = 2 := by
    simp only [L]
    compute_degree!
    exact hρ.ne'
  have hLc : L.leadingCoeff = ρ := by
    rw [Polynomial.leadingCoeff, hLdeg]; simp [L, Polynomial.coeff_one]
  have hL0 : L ≠ 0 := fun h => by rw [h] at hLdeg; simp at hLdeg
  set Q := B ^ 2 * L
  have hQdeg : Q.natDegree = 2 * B.natDegree + 2 := by
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hB) hL0, Polynomial.natDegree_pow, hLdeg]
  have hQc : Q.leadingCoeff = B.leadingCoeff ^ 2 * ρ := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hLc]
  have hBc : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  obtain ⟨D, hD⟩ : ∃ D, D = max (A ^ 2).natDegree Q.natDegree := ⟨_, rfl⟩
  have hAD : (A ^ 2).natDegree ≤ D := hD ▸ le_max_left _ _
  have hQD : Q.natDegree ≤ D := hD ▸ le_max_right _ _
  have hA2 : 0 ≤ (A ^ 2).coeff D := by
    rcases eq_or_lt_of_le hAD with h | h
    · rw [← h, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]; positivity
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
  have hpos : 0 < (A ^ 2).coeff D + Q.coeff D := by
    rcases eq_or_lt_of_le hQD with h | h
    · have : 0 < Q.coeff D := by
        rw [← h, Polynomial.coeff_natDegree, hQc]; positivity
      linarith
    · have hD' : D = (A ^ 2).natDegree := by
        rcases le_total (A ^ 2).natDegree Q.natDegree with h' | h'
        · rw [hD, max_eq_right h'] at h; exact absurd h (lt_irrefl _)
        · rw [hD, max_eq_left h']
      have hA0 : A ≠ 0 := by
        rintro rfl
        rw [hD'] at h
        simp at h
      have : 0 < (A ^ 2).coeff D := by
        rw [hD', Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
        have := Polynomial.leadingCoeff_ne_zero.mpr hA0
        positivity
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
      linarith
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hD2 : 2 ≤ D := le_trans (by omega) hQD
  have : (A ^ 2 + Q).coeff D = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg0]; omega)
  rw [Polynomial.coeff_add] at this
  linarith

/-- A unit `a + bθ` has `b = 0`. -/
theorem eq_zero_of_isUnit_norm {a b : A2} (h : IsUnit (a ^ 2 + b ^ 2 * f_91)) : b = 0 := by
  by_contra hb
  have hprod : b * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ≠ 0 := by
    refine mul_ne_zero hb fun h0 => ?_
    have := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at this
  obtain ⟨p, hp⟩ : ∃ p : Fin 2 → ℝ,
      MvPolynomial.eval p (b * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (MvPolynomial.funext fun x => by simpa using hall x)
  rw [map_mul, mul_ne_zero_iff] at hp
  have hρ : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    have : MvPolynomial.eval p (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ≠ 0 := hp.2
    simp only [map_add, map_pow, MvPolynomial.eval_X] at this
    rcases (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))).lt_or_eq with h | h
    · exact h
    · exact absurd h.symm this
  have hB : line p b ≠ 0 := fun h0 => hp.1 (by rw [← eval_one_line, h0, Polynomial.eval_zero])
  have hu := h.map (line p)
  rw [map_add, map_mul, map_pow, map_pow, line_f_91] at hu
  exact not_isUnit_sq_add _ _ hB hρ hu

theorem isUnit_iff (u : S2) :
    IsUnit u ↔ ∃ r : ℝ, r ≠ 0 ∧ u = AdjoinRoot.of g_202 (MvPolynomial.C r) := by
  constructor
  · intro hu
    obtain ⟨a, b, rfl⟩ := exists_rep u
    have hn := isUnit_norm hu
    have hb := eq_zero_of_isUnit_norm hn
    subst hb
    have ha : IsUnit a := by
      have : IsUnit (a ^ 2) := by simpa using hn
      exact isUnit_pow_iff (by norm_num) |>.mp this
    obtain ⟨r, hr, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp ha
    exact ⟨r, hr.ne_zero, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ((isUnit_iff_ne_zero.mpr hr).map MvPolynomial.C).map _

end R_202

/-- **Units** of the real sphere ring `ℝ[x, y, z]/(x² + y² + z² − 1)`: the nonzero real
constants. -/
theorem R_202_mem_units_iff (u : R_202) :
    u ∈ units R_202 ↔ ∃ r : ℝ, r ≠ 0 ∧ u = π_202 (C r) := by
  have he : ∀ r : ℝ, R_202EquivAdjoinRoot (π_202 (C r)) =
      AdjoinRoot.of g_202 (MvPolynomial.C r) := fun r => by
    rw [R_202EquivAdjoinRoot, π_202]
    erw [Ideal.quotientEquiv_mk]
    simp [AdjoinRoot.of, AdjoinRoot.mk, MvPolynomial.finSuccEquiv_apply]
    rfl
  change IsUnit u ↔ _
  rw [← MulEquiv.isUnit_map R_202EquivAdjoinRoot.toMulEquiv]
  change IsUnit (R_202EquivAdjoinRoot u) ↔ _
  rw [R_202.isUnit_iff]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [← he]
  exact R_202EquivAdjoinRoot.injective.eq_iff

/-- `units R_202` as a set (`R_202_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_202_units_eq :
    (units R_202 : Set R_202) = {u : R_202 | ∃ r : ℝ, r ≠ 0 ∧ u = π_202 (C r)} :=
  Set.ext fun y => R_202_mem_units_iff (u := y)

end DartLean
