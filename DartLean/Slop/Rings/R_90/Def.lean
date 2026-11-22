module

public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv
public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import DartLean.Slop.Dimension.RingKrullDimAux
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import DartLean.Attributes
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

/-! # DART `RING_000090`: `ℚ[x, y]/(x², xy)`

Every element is `p(y) + c·x` with `x` killing both `x` and `y`; concretely, `R_90` is the
trivial extension of `ℚ[y]` by the one-dimensional module `ℚ` on which `y` acts as `0`. Two ring
homs out of `R_90` carry all the information used below:

* `toPoly_90 : R_90 → ℚ[y]`, setting `x := 0`. Its kernel is `ℚ·x`, and every element of the
  kernel squares to zero (`mul_self_eq_zero_of_toPoly_eq_zero`).
* `toDual_90 : R_90 → ℚ[ε]`, `x ↦ ε`, `y ↦ 0`, which certifies `x ≠ 0`.
-/

/-- The defining ideal `(x², xy) ⊆ ℚ[x, y]`. -/
noncomputable def I_90 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}

theorem I_90_le_ker_eval : I_90 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
  rw [I_90, Ideal.span_le]
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker]

theorem I_90_ne_top : I_90 ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ I_90 := h ▸ Submodule.mem_top
  have := I_90_le_ker_eval h1
  simp [RingHom.mem_ker] at this

/-- DART `RING_000090`, the ring `ℚ[x, y]/(x², xy)`. -/
@[implicit_reducible]
noncomputable def R_90 := MvPolynomial (Fin 2) ℚ ⧸ I_90

noncomputable instance : CommRing R_90 := by unfold R_90; infer_instance

instance : Nontrivial R_90 := by
  unfold R_90
  exact Ideal.Quotient.nontrivial_iff.mpr I_90_ne_top

/-- The residue map `ℚ[x, y] → R_90`. -/
noncomputable def π_90 : MvPolynomial (Fin 2) ℚ →+* R_90 := Ideal.Quotient.mk I_90

theorem π_90_surjective : Function.Surjective π_90 := Ideal.Quotient.mk_surjective

theorem π_90_eq_zero_iff {f : MvPolynomial (Fin 2) ℚ} : π_90 f = 0 ↔ f ∈ I_90 :=
  Ideal.Quotient.eq_zero_iff_mem

/-! ### Setting `x := 0`: the retraction onto `ℚ[y]` -/

theorem I_90_le_ker_evalXZero : I_90 ≤ RingHom.ker (evalXZero ℚ) := by
  rw [I_90, Ideal.span_le]
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker]

/-- `R_90 → ℚ[y]`, `x ↦ 0`, `y ↦ y`. -/
noncomputable def toPoly_90 : R_90 →+* Polynomial ℚ :=
  Ideal.Quotient.lift I_90 (evalXZero ℚ) fun _ ha ↦ I_90_le_ker_evalXZero ha

@[simp]
theorem toPoly_90_π (f : MvPolynomial (Fin 2) ℚ) : toPoly_90 (π_90 f) = evalXZero ℚ f := rfl

theorem toPoly_90_surjective : Function.Surjective toPoly_90 := by
  intro p
  refine ⟨π_90 ((mvPolyFinTwoEquiv ℚ).symm (Polynomial.C p)), ?_⟩
  rw [toPoly_90_π]
  change Polynomial.eval 0
    (mvPolyFinTwoEquiv ℚ ((mvPolyFinTwoEquiv ℚ).symm (Polynomial.C p))) = p
  rw [RingEquiv.apply_symm_apply, Polynomial.eval_C]

/-- The kernel of `toPoly_90` is a square-zero ideal: it is `ℚ·x`, and `x² = 0`. -/
theorem mul_self_eq_zero_of_toPoly_eq_zero {a : R_90} (h : toPoly_90 a = 0) : a * a = 0 := by
  obtain ⟨f, rfl⟩ := π_90_surjective a
  rw [toPoly_90_π] at h
  obtain ⟨g, rfl⟩ := X_zero_dvd_of_evalXZero_eq_zero h
  rw [← map_mul, π_90_eq_zero_iff]
  have hmem : X 0 * g * (X 0 * g) = (g * g) * X 0 ^ 2 := by ring
  rw [hmem, I_90]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-! ### `x ≠ 0`: the dual-number quotient

`ℚ[x, y] → ℚ ⋉ ℚ`, `x ↦ ε`, `y ↦ 0`, kills `x²` and `xy` and sends `x` to `ε ≠ 0`. -/

/-- The dual numbers `ℚ[ε] = ℚ ⋉ ℚ`. -/
abbrev D_90 := TrivSqZeroExt ℚ ℚ

noncomputable def aevalD_90 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] D_90 :=
  MvPolynomial.aeval ![TrivSqZeroExt.inr 1, 0]

theorem I_90_le_ker_aevalD : I_90 ≤ RingHom.ker aevalD_90.toRingHom := by
  rw [I_90, Ideal.span_le]
  rintro f (rfl | rfl) <;>
    simp [RingHom.mem_ker, aevalD_90, pow_two, TrivSqZeroExt.inr_mul_inr]

/-- `R_90 → ℚ[ε]`. -/
noncomputable def toDual_90 : R_90 →+* D_90 :=
  Ideal.Quotient.lift I_90 aevalD_90.toRingHom fun _ ha ↦ I_90_le_ker_aevalD ha

/-- The class of `x` in `R_90`. -/
noncomputable def x_90 : R_90 := π_90 (X 0)

theorem toDual_90_x : toDual_90 x_90 = TrivSqZeroExt.inr 1 := by
  change aevalD_90 (X 0) = _
  simp [aevalD_90]

theorem x_90_ne_zero : x_90 ≠ 0 := by
  intro h
  have h1 := congrArg toDual_90 h
  rw [toDual_90_x, map_zero] at h1
  have h2 : (TrivSqZeroExt.inr 1 : D_90).snd = (0 : D_90).snd := congrArg Prod.snd h1
  simp at h2

theorem x_90_sq : x_90 * x_90 = 0 := by
  rw [x_90, ← map_mul, π_90_eq_zero_iff, I_90]
  exact Ideal.subset_span (by simp [pow_two])

/-! ### Subsets and basic structure -/

/-- `R_90` is not reduced: the class of `x` is a nonzero square-zero element. -/
theorem R_90_not_isReduced : ¬ IsReduced R_90 := by
  intro h
  exact x_90_ne_zero (h.eq_zero x_90 ⟨2, by rw [pow_two, x_90_sq]⟩)

/-! ### Noetherian and countable -/

instance : IsNoetherianRing R_90 := by
  unfold R_90
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin 2) ℚ) _
    (Ideal.Quotient.mk I_90) Ideal.Quotient.mk_surjective

theorem countable_mvPolynomial_fin_two_rat : Countable (MvPolynomial (Fin 2) ℚ) := by
  have e : MvPolynomial (Fin 2) ℚ ≃ ((Fin 2 →₀ ℕ) →₀ ℚ) := AddMonoidAlgebra.coeffEquiv
  exact Countable.of_equiv _ e.symm

theorem R_90_countable : Countable R_90 := by
  have : Countable (MvPolynomial (Fin 2) ℚ) := countable_mvPolynomial_fin_two_rat
  exact Function.Surjective.countable π_90_surjective

/-! ### Krull dimension `1`

`(x², xy)` and `(x)` have the same radical, so they cut out the same closed subset of
`Spec ℚ[x, y]`; hence `dim R_90 = dim ℚ[x, y]/(x) ≤ 2 − 1 = 1`. The reverse bound comes from
the surjection `R_90 ↠ ℚ[y]`. -/

theorem ringKrullDim_mvPolynomial_fin_two_rat :
    ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- `(x)` is a principal ideal cutting out the same closed set as `(x², xy)`. -/
noncomputable def J_90 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0}

theorem I_90_le_J_90 : I_90 ≤ J_90 := by
  rw [I_90, Ideal.span_le]
  rintro f (rfl | rfl)
  · exact Ideal.mem_span_singleton.mpr ⟨X 0, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨X 1, by ring⟩

theorem X_zero_mem_radical_I_90 : X 0 ∈ I_90.radical := by
  refine ⟨2, ?_⟩
  rw [I_90]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem radical_I_90 : I_90.radical = J_90.radical := by
  refine le_antisymm (Ideal.radical_mono I_90_le_J_90) ?_
  have hJ : J_90 ≤ I_90.radical := by
    rw [J_90, Ideal.span_le, Set.singleton_subset_iff]
    exact X_zero_mem_radical_I_90
  calc J_90.radical ≤ I_90.radical.radical := Ideal.radical_mono hJ
    _ = I_90.radical := Ideal.radical_idem I_90

theorem R_90_ringKrullDim_le_one : ringKrullDim R_90 ≤ 1 := by
  have hzl : ringKrullDim R_90 = ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ J_90) := by
    unfold R_90
    rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical,
      radical_I_90, PrimeSpectrum.zeroLocus_radical]
  rw [hzl]
  refine le_one_of_add_one_le_two ?_
  have hnzd : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (MvPolynomial (Fin 2) ℚ)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  rw [ringKrullDim_mvPolynomial_fin_two_rat] at h
  rw [J_90]
  exact h

/-! ### The socle of `R_90` is `ℚ·x`

DART records both socles of `RING_000090` as `(x)`. Concretely `(x) = ℚ·x` is one-dimensional
over `ℚ`, hence a minimal ideal, and it is the *only* one: multiplication by `y` on any minimal
ideal is either zero — which forces the ideal into `ker toPoly_90 = (x)` — or onto, which is
impossible in the domain `ℚ[y]`. -/

/-- Evaluation at the origin, descended to `R_90`. -/
noncomputable def ev0_90 : R_90 →+* ℚ :=
  Ideal.Quotient.lift I_90 (MvPolynomial.eval (0 : Fin 2 → ℚ)) fun _ ha ↦ I_90_le_ker_eval ha

@[simp]
theorem ev0_90_π (f : MvPolynomial (Fin 2) ℚ) : ev0_90 (π_90 f) = MvPolynomial.eval 0 f := rfl

/-- Multiplying by `x` kills everything but the constant term. -/
theorem mul_X_zero_mem_I_90 {g : MvPolynomial (Fin 2) ℚ}
    (hg : g ∈ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ))) :
    g * X 0 ∈ I_90 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      fin_cases i
      · exact Ideal.subset_span (by simp [pow_two])
      · refine Ideal.subset_span ?_
        simp only [Fin.mk_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        ring
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Ideal.mul_mem_left _ _ ha

/-- Every multiple of `x` is a rational multiple of `x`: `r·x = r(0,0)·x`. -/
theorem mul_x_90 (r : R_90) : r * x_90 = π_90 (C (ev0_90 r)) * x_90 := by
  obtain ⟨f, rfl⟩ := π_90_surjective r
  rw [x_90, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, π_90_eq_zero_iff]
  have hrw : f * X 0 - C (MvPolynomial.eval 0 f) * X 0
      = (f - C (MvPolynomial.eval 0 f)) * X 0 := by ring
  rw [ev0_90_π, hrw]
  exact mul_X_zero_mem_I_90 (sub_C_eval_zero_mem_span_X f)

theorem toDual_90_C (c : ℚ) : toDual_90 (π_90 (C c)) = TrivSqZeroExt.inl c := by
  change aevalD_90 (C c) = _
  simp [aevalD_90, TrivSqZeroExt.algebraMap_eq_inl]

theorem C_mul_x_90_eq_zero_iff {c : ℚ} : π_90 (C c) * x_90 = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h1 := congrArg toDual_90 h
    rw [map_mul, toDual_90_C, toDual_90_x, map_zero] at h1
    have h2 : (TrivSqZeroExt.inl c * TrivSqZeroExt.inr 1 : D_90).snd = (0 : D_90).snd :=
      congrArg Prod.snd h1
    rw [TrivSqZeroExt.inl_mul_inr] at h2
    simpa using h2
  · rintro rfl
    simp

/-! #### `ker toPoly_90 = (x)` -/

theorem span_x_90_le_ker_toPoly : Ideal.span {x_90} ≤ RingHom.ker toPoly_90 := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change toPoly_90 x_90 = 0
  rw [x_90, toPoly_90_π]
  simp

theorem ker_toPoly_90_eq : RingHom.ker toPoly_90 = Ideal.span {x_90} := by
  refine le_antisymm (fun a ha ↦ ?_) span_x_90_le_ker_toPoly
  obtain ⟨f, rfl⟩ := π_90_surjective a
  rw [RingHom.mem_ker, toPoly_90_π] at ha
  obtain ⟨g, rfl⟩ := X_zero_dvd_of_evalXZero_eq_zero ha
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-! #### `(x)` is a minimal ideal -/

theorem span_x_90_ne_bot : Ideal.span {x_90} ≠ ⊥ := by
  intro h
  exact x_90_ne_zero (by simpa [h] using Ideal.mem_span_singleton_self x_90)

theorem isAtom_span_x_90 : IsAtom (Ideal.span {x_90}) := by
  refine ⟨span_x_90_ne_bot, fun J hJ ↦ ?_⟩
  by_contra hJ0
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ J, j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hJ0 (le_bot_iff.mp fun j hjJ ↦ ?_)
    rw [Submodule.mem_bot]
    exact hcon j hjJ
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hJ.le hj)
  rw [mul_x_90] at hr
  have hc : ev0_90 r ≠ 0 := by
    intro h0
    apply hj0
    rw [← hr, h0]
    exact C_mul_x_90_eq_zero_iff.mpr rfl
  have hx : x_90 ∈ J := by
    have hmul : π_90 (C (ev0_90 r)⁻¹) * j = x_90 := by
      rw [← hr, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc]
      simp
    exact hmul ▸ Ideal.mul_mem_left _ _ hj
  exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)) hJ.not_ge

/-! #### `(x)` is the only minimal ideal -/

theorem y_90_toPoly : toPoly_90 (π_90 (X 1)) = Polynomial.X := by
  rw [toPoly_90_π]
  simp

theorem isAtom_le_span_x_90 {p : Ideal R_90} (hp : IsAtom p) : p ≤ Ideal.span {x_90} := by
  rw [← ker_toPoly_90_eq]
  intro t ht
  rw [RingHom.mem_ker]
  by_cases ht0 : t = 0
  · rw [ht0, map_zero]
  have hspant : Ideal.span {t} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  have hspan : Ideal.span {t} = p := by
    rcases hp.le_iff.mp hspant with h | h
    · exfalso
      apply ht0
      have hmem : t ∈ (⊥ : Ideal R_90) := h ▸ Ideal.mem_span_singleton_self t
      simpa using hmem
    · exact h
  set y : R_90 := π_90 (X 1) with hy
  have hle : Ideal.span {y * t} ≤ p := by
    rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t)
  rcases hp.le_iff.mp hle with hbot | htop
  · have hyt : y * t = 0 := by
      have hmem : y * t ∈ (⊥ : Ideal R_90) := hbot ▸ Ideal.mem_span_singleton_self (y * t)
      simpa using hmem
    have h1 : Polynomial.X * toPoly_90 t = 0 := by
      rw [hy] at hyt
      rw [← y_90_toPoly, ← map_mul, hyt, map_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h Polynomial.X_ne_zero
    · exact h
  · have htmem : t ∈ Ideal.span {y * t} := by rw [htop]; exact ht
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp htmem
    by_contra hne
    have h1 : toPoly_90 r * Polynomial.X * toPoly_90 t = toPoly_90 t := by
      have h2 := congrArg toPoly_90 hr
      rw [map_mul, map_mul, hy, y_90_toPoly, ← mul_assoc] at h2
      exact h2
    have h2 : toPoly_90 r * Polynomial.X = 1 :=
      mul_right_cancel₀ hne (by rw [h1, one_mul])
    have h3 : IsUnit (Polynomial.X : Polynomial ℚ) :=
      isUnit_of_mul_isUnit_right (by rw [h2]; exact isUnit_one)
    rw [Polynomial.isUnit_iff_degree_eq_zero] at h3
    simp at h3

attribute [dart_ring] R_90

end DartLean
