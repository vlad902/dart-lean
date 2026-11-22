module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.Rings.R_103.PrimeQuotients
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_103.Localizations
public import DartLean.Slop.Rings.R_103.Units
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.Rings.R_103.P_38
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Regular.DomainNotField

@[expose] public section

/-! # `R_103`: ring-property facts

Proofs of `P_m` facts about `R_103` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℚ[M]` is commutative because `M` is a commutative monoid. -/
@[dart_ring_property]
theorem P_1_R_103 : P_1 R_103 := by
  dsimp [P_1, R_103]
  exact ⟨⟨mul_comm⟩⟩

end

section

/-- DART records `PROP_000008` ("domain") as **false** for `RING_000103` — that is the whole point
of Hochster's example ("connected, **nondomain**, locally-domain"). The semigroup `L` is not
cancellative, and `([b] − [1])·[a] = 0` for `a = (0,1)`, `b = (1,1)`; see `R_103_not_isDomain`. -/
@[dart_ring_property]
theorem not_P_8_R_103 : ¬ P_8 R_103 := R_103_not_isDomain

end

section

/-- Every localization of `RING_000103` (Hochster's ring) at a prime is left Rickart
(`PROP_000072`): it is a domain (`R_103.isDomain_localization`), and domains are Rickart
(`T_462`). -/
theorem P_72_left_localization_R_103 (P : Ideal R_103) [P.IsPrime] :
    P_72.left (Localization.AtPrime P) := by
  have : IsDomain (Localization.AtPrime P) := R_103.isDomain_localization P
  exact (T_462.mpr (by dsimp [P_8]; exact this)).1

/-- `RING_000103` is not left Rickart (`PROP_000072`): it is connected (`P_38_R_103`), and a
connected Rickart ring is a domain (`T_462`), but `R_103` is not a domain (`not_P_8_R_103`). -/
@[dart_ring_property]
theorem not_P_72_left_R_103 : ¬ P_72.left R_103 := fun h =>
  not_P_8_R_103 (T_462.mp ⟨h, fun e he => P_38_R_103 e he (fun x => mul_comm e x)⟩)

end

section

/-- Every localization of `RING_000103` (Hochster's ring) at a prime is left semihereditary
(`PROP_000071`): it is a valuation domain (`R_103.ideal_total_localization`), hence Bézout,
and a Rickart Bézout ring is semihereditary (`T_591`). -/
theorem P_71_left_localization_R_103 (P : Ideal R_103) [P.IsPrime] :
    P_71.left (Localization.AtPrime P) := by
  have : IsDomain (Localization.AtPrime P) := R_103.isDomain_localization P
  have : ValuationRing (Localization.AtPrime P) :=
    (ValuationRing.iff_ideal_total).mpr ⟨fun I J => R_103.ideal_total_localization P I J⟩
  exact T_591 ⟨P_72_left_localization_R_103 P, (inferInstance : IsBezout _)⟩

/-- `RING_000103` is not left semihereditary (`PROP_000071`): semihereditary implies Rickart
(`T_59`), and `R_103` is not Rickart (`not_P_72_left_R_103`). -/
@[dart_ring_property]
theorem not_P_71_left_R_103 : ¬ P_71.left R_103 := fun h => not_P_72_left_R_103 (T_59 h)

end

section

open Polynomial

/-! ### `RING_000103` is not co-Hopfian (`PROP_000083`)

DART records `PROP_000083` as **false on the left** for Hochster's ring, with the witness
*"`a = 1 + (0,1)` is regular, but not in the set of units (`ℚ`)"*.  `not_P_83_of_regular_nonunit`
(`DartLean/Slop/Regular/DomainNotField.lean`) reduces the cell to exactly those two facts, and both are
read off the level maps `Ψ_w : ℚ[M] →ₐ[ℚ] ℚ[X]` built for `P_10`
(`DartLean/Slop/Rings/R_103/P_10.lean`):

* `Ψ_w a = 1 + wt_w (0,1)`, which is `2` for `w < 0`, `1 + X` for `w = 0` and `1` for `w > 0` —
  never `0`.  Since `ℚ[X]` is a domain, `y a = 0` forces `Ψ_w y = 0` for **every** `w`, and
  `R_103.Reduced.exists_Psi_ne_zero` then gives `y = 0`.  So `a` is regular.
* `Ψ_0 a = 1 + X` is not a unit of `ℚ[X]` (its `natDegree` is `1`), so `a` is not a unit.

Note this proves DART's "units = `ℚ`" claim only in the one instance needed; the general statement
is `R_103_units_eq`, which this file does **not** depend on. -/

namespace R_103

open R_103.Reduced

/-- DART's witness `a = 1 + (0,1)`. -/
noncomputable def aElt : MonoidAlgebra ℚ M_103 :=
  1 + MonoidAlgebra.single (a_103 : M_103) 1

theorem Psi_aElt (w : ℚ) : Psi w aElt = 1 + wt w a_103 := by
  rw [aElt, map_add, map_one, Psi, MonoidAlgebra.lift_single, Phi_coe, one_smul]

/-- `Ψ_0 a = 1 + X`. -/
theorem Psi_zero_aElt : Psi 0 aElt = 1 + X := by
  rw [Psi_aElt, wt_eq (p := a_103) (w := 0) rfl]
  norm_num [a_103]

theorem Psi_aElt_ne_zero (w : ℚ) : Psi w aElt ≠ 0 := by
  rcases lt_trichotomy (0 : ℚ) w with h | h | h
  · -- `a_103.val = 0 < w`, so the `(0,1)` term dies and `Ψ_w a = 1`
    rw [Psi_aElt, wt_lt (p := a_103) (show a_103.val < w by simpa [a_103] using h)]
    simp
  · rw [show w = 0 from h.symm, Psi_zero_aElt]
    intro hc
    have := congrArg (fun p : ℚ[X] => p.coeff 1) hc
    simp [Polynomial.coeff_one] at this
  · -- `w < 0 = a_103.val`, so the `(0,1)` term contributes `1` and `Ψ_w a = 2`
    rw [Psi_aElt, wt_gt (p := a_103) (show w < a_103.val by simpa [a_103] using h)]
    intro hc
    have := congrArg (fun p : ℚ[X] => p.coeff 0) hc
    norm_num at this

/-- `a` is left regular. -/
theorem aElt_regular (y : MonoidAlgebra ℚ M_103) (hy : y * aElt = 0) : y = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := exists_Psi_ne_zero hne
  refine hw ?_
  have h0 : Psi w y * Psi w aElt = 0 := by rw [← map_mul, hy, map_zero]
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd h (Psi_aElt_ne_zero w)

/-- `a` is not a unit: `Ψ_0 a = 1 + X` has `natDegree = 1`. -/
theorem aElt_not_isUnit : ¬ IsUnit aElt := by
  intro hu
  have h : IsUnit (Psi 0 aElt) := hu.map (Psi 0)
  rw [Psi_zero_aElt] at h
  have hdeg : (1 + X : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [add_comm, show (X + 1 : ℚ[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C] at hdeg
  exact one_ne_zero hdeg

end R_103

/-- **`PROP_000083` ("co-Hopfian") fails for `RING_000103`.** -/
@[dart_ring_property]
theorem not_P_83_left_R_103 : ¬ P_83.left R_103 := by
  unfold R_103
  exact not_P_83_of_regular_nonunit R_103.aElt_regular R_103.aElt_not_isUnit

end

section

/-- **`RING_000103` is a Jacobson ring** (`PROP_000125`): every prime quotient `R ⧸ 𝔭` is a
quotient of the Jacobson ring `ℚ[X]` (`R_103.exists_surjective_polynomial`), so
`isJacobsonRing_of_forall_isPrime_exists_quotient` applies with `I = 𝔭`. -/
@[dart_ring_property]
theorem P_125_R_103 : P_125 R_103 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change IsJacobsonRing (MonoidAlgebra ℚ M_103)
  refine isJacobsonRing_of_forall_isPrime_exists_quotient fun P hP => ?_
  obtain ⟨f, hf⟩ := R_103.exists_surjective_polynomial P
  exact ⟨P, le_rfl, isJacobsonRing_of_surjective ⟨f, hf⟩⟩

end

section

/-- `ℚ[X]` is universally Japanese: a G-ring which is J-2 (finite type over a field). -/
theorem P_139_polynomial_rat : P_139 (Polynomial ℚ) :=
  ⟨⟨⟨mul_comm⟩⟩, universallyJapanese_of_isGrothendieckRing_of_isJ2
    (isGrothendieckRing_of_finiteType_field (K := ℚ) (Polynomial ℚ) inferInstance)
    (isJ2_of_finiteType_field (K := ℚ) (Polynomial ℚ) inferInstance)⟩

/-- **`RING_000103` is universally Japanese** (`PROP_000139`): every prime quotient `R ⧸ 𝔭` is a
quotient of the universally Japanese ring `ℚ[X]` (`R_103.exists_surjective_polynomial`), so
`P_139_of_forall_isPrime_exists_quotient` applies with `I = 𝔭`. -/
@[dart_ring_property]
theorem P_139_R_103 : P_139 R_103 := by
  change P_139 (MonoidAlgebra ℚ M_103)
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ?_
  obtain ⟨f, hf⟩ := R_103.exists_surjective_polynomial P
  exact ⟨P, le_rfl, P_139_of_surjective f hf P_139_polynomial_rat⟩

end

section

/-- **`RING_000103` is J-1** (`PROP_000141`): every localization at a prime is `ℚ` or a
localization of `ℚ[X]`, hence regular (`R_103.isRegularLocalRing_localization`), so the regular
locus is all of `Spec R`, which is open. -/
@[dart_ring_property]
theorem P_141_R_103 : P_141 R_103 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change IsOpen (regularLocus (MonoidAlgebra ℚ M_103))
  exact ExcellenceRulesBasic.isOpen_regularLocus_of_forall _ fun p _ =>
    R_103.isRegularLocalRing_localization p

end

section

open Polynomial

/-! ### `RING_000103` is not a UGP ring (`PROP_000157`)

With `Tₓ = [(x, 1)]` (`R_103.t`) one has `Tₓ T_y = Tₓ` for `x < y`.  Put
`a = T₁ + T₃ − 1` and `b = T₁ + 2(T₃ − 1)`.  Then `a(2 − T₂) = b` and `b(1 + T₂)/2 = a`, so
`Ra = Rb`.  The units of `ℚ[M]` are the nonzero scalars (`R_103.eq_single_one_of_isUnit`);
if `a = c b`, the level map `Ψ₁` (then evaluation at `1`) gives `1 = c`, while `Ψ₃` (then
evaluation at `0`) gives `−1 = −2c`. -/

namespace R_103

open R_103.Reduced R_103

theorem t_mul_t_of_lt {x y : ℚ} (h : x < y) : t x * t y = t x :=
  t_mul_E_of_lt (l := ⟨y, 1⟩) h

theorem Psi_t (w x : ℚ) : Psi w (t x) = wt w ⟨x, 1⟩ := Psi_E w _

/-- `a = T₁ + T₃ − 1`. -/
noncomputable def a : MonoidAlgebra ℚ M_103 := t 1 + t 3 - 1

/-- `b = T₁ + 2(T₃ − 1)`. -/
noncomputable def b : MonoidAlgebra ℚ M_103 := t 1 + 2 * (t 3 - 1)

theorem a_mul : a * (2 - t 2) = b := by
  have h12 := t_mul_t_of_lt (show (1 : ℚ) < 2 by norm_num)
  have h23 := t_mul_t_of_lt (show (2 : ℚ) < 3 by norm_num)
  unfold a b
  linear_combination (-1 : MonoidAlgebra ℚ M_103) * h12 + (-1 : MonoidAlgebra ℚ M_103) * h23

theorem b_mul : b * ((1 + t 2) * algebraMap ℚ _ (1 / 2)) = a := by
  have h12 := t_mul_t_of_lt (show (1 : ℚ) < 2 by norm_num)
  have h23 := t_mul_t_of_lt (show (2 : ℚ) < 3 by norm_num)
  have h2 : (2 : MonoidAlgebra ℚ M_103) * algebraMap ℚ _ (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (MonoidAlgebra ℚ M_103)) 2, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
  unfold a b
  linear_combination (t 1 + t 3 - 1 : MonoidAlgebra ℚ M_103) * h2 +
    (algebraMap ℚ (MonoidAlgebra ℚ M_103) (1 / 2)) * h12 +
    (2 * algebraMap ℚ (MonoidAlgebra ℚ M_103) (1 / 2)) * h23

theorem not_left : ¬ P_157.left (MonoidAlgebra ℚ M_103) := by
  intro h
  obtain ⟨u, hu, hab⟩ := h a b (by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * ((1 + t 2) * algebraMap ℚ _ (1 / 2)), by rw [← b_mul]; ring⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * (2 - t 2), by rw [← a_mul]; ring⟩)
  obtain ⟨c, -, rfl⟩ := R_103.eq_single_one_of_isUnit hu
  have hc : MonoidAlgebra.single (1 : M_103) c = algebraMap ℚ (MonoidAlgebra ℚ M_103) c := rfl
  rw [hc] at hab
  have h1 := congrArg (fun f => (Psi 1 f).eval 1) hab
  have h3 := congrArg (fun f => (Psi 3 f).eval 0) hab
  simp only [a, b, map_add, map_sub, map_mul, map_one, map_ofNat, AlgHom.commutes, Psi_t,
    Polynomial.algebraMap_eq] at h1 h3
  rw [wt_eq (show (⟨1, 1⟩ : L_103).val = 1 from rfl),
    wt_gt (show (1 : ℚ) < (⟨3, 1⟩ : L_103).val by norm_num)] at h1
  rw [wt_lt (show (⟨1, 1⟩ : L_103).val < 3 by norm_num),
    wt_eq (show (⟨3, 1⟩ : L_103).val = 3 from rfl)] at h3
  simp at h1 h3
  linarith

end R_103

/-- **`RING_000103` is not a right UGP ring** (`PROP_000157`); commutative, so this is the left
statement `R_103.not_left`. -/
@[dart_ring_property]
theorem not_P_157_right_R_103 : ¬ P_157.right R_103 := fun h =>
  R_103.not_left ((RingProperty.left_iff_right_of_isMulCommutative
    (P := P_157) (R := R_103) ⟨⟨mul_comm⟩⟩).mpr h)

end

end DartLean
