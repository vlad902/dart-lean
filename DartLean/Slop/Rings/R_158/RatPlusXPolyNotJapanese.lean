module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

/-! # A countable `ℚ`-algebra domain that is not N-2 (not Japanese)

Let `B = ℚ[s]` and `A = ℚ + X·B[X] ⊆ B[X]` (polynomials in `X` over `ℚ[s]` whose constant term
lies in `ℚ`).  This is the `D + M` construction with `D = ℚ ⊊ B`, and the argument of
`R_36` (`ℤ + xℚ[x]`, `DartLean/Slop/Rings/R_36/P_138.lean`) goes through verbatim with
`ℤ ⊆ ℚ` replaced by `ℚ ⊆ ℚ[s]`:

* embed `A ↪ B[t]` by `X ↦ t²` (`σ`); `L = Frac B[t]` is generated over `Frac A` by `t`
  (`t² = X ∈ A`, and `b = (b X)/X`), so `[L : Frac A] ≤ 2`;
* the integral closure `C` of `A` in `L` lies in `B[t]` (`B[t]` is a UFD, hence integrally closed);
* for `r ∈ A`, `p ∈ B[t]`, the `t`-coefficient of `σ(r) p` is `r(0) · p₁` with `r(0) ∈ ℚ`; so if
  `C` were finite over `A`, the `t`-coefficients of elements of `C` would lie in a finitely
  generated `ℚ`-subspace of `B`;
* but `b t ∈ C` for every `b ∈ B` (`(bt)² = b²X ∈ A`), and `B = ℚ[s]` is not finite over `ℚ`.

`A` is countable (`countable_A`), so it is a quotient of any ring mapping onto every countable
`ℚ`-algebra (used for `RING_000158`). -/

noncomputable section

namespace DartLean
namespace R_158

open Polynomial

/-- `B = ℚ[s]`. -/
abbrev B : Type := Polynomial ℚ

/-- `A = ℚ + X·B[X]`: polynomials over `ℚ[s]` with constant term in `ℚ`. -/
def A : Subring B[X] where
  carrier := {p | ∃ q : ℚ, p.coeff 0 = C q}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m * n, by rw [mul_coeff_zero, hm, hn, C_mul]⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [coeff_add, hm, hn, C_add]⟩
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨-m, by rw [coeff_neg, hm, C_neg]⟩

instance : IsDomain A := by unfold A; infer_instance

/-- The rational constants inside `A`. -/
def ratHom : ℚ →+* A :=
  (algebraMap ℚ B[X]).codRestrict A fun q => ⟨q, by simp [Polynomial.algebraMap_apply]⟩

instance : Algebra ℚ A := ratHom.toAlgebra

theorem mem_A {p : B[X]} : p ∈ A ↔ ∃ q : ℚ, p.coeff 0 = C q := Iff.rfl

theorem C_mul_X_mem_A (b : B) : Polynomial.C b * X ∈ A := ⟨0, by simp⟩

/-- `A` is countable. -/
theorem countable_B : Countable B :=
  Countable.of_equiv _ ((Equiv.refl _).trans
    (AddMonoidAlgebra.coeffEquiv (R := ℚ) (M := ℕ))).symm

theorem countable_A : Countable A := by
  have : Countable B := countable_B
  have : Countable B[X] :=
    Countable.of_equiv _ ((Equiv.refl _).trans
      (AddMonoidAlgebra.coeffEquiv (R := B) (M := ℕ))).symm
  infer_instance

/-- The embedding `A → B[t]`, `X ↦ t²`. -/
def σ : A →+* B[X] := (expand B 2 : B[X] →ₐ[B] B[X]).toRingHom.comp A.subtype

theorem σ_apply (r : A) : σ r = expand B 2 (r : B[X]) := rfl

theorem σ_injective : Function.Injective σ :=
  (expand_injective two_pos).comp Subtype.val_injective

/-- The field `L = Frac B[t]`. -/
def L : Type := FractionRing B[X]

instance : Field L := inferInstanceAs (Field (FractionRing B[X]))
instance : Algebra B[X] L := inferInstanceAs (Algebra B[X] (FractionRing B[X]))
instance : IsFractionRing B[X] L := inferInstanceAs (IsFractionRing B[X] (FractionRing B[X]))

instance instAlgebraA : Algebra A L := ((algebraMap B[X] L).comp σ).toAlgebra

theorem algebraMap_A (r : A) : algebraMap A L r = algebraMap B[X] L (σ r) := rfl

instance : FaithfulSMul A L :=
  (faithfulSMul_iff_algebraMap_injective A L).mpr
    ((IsFractionRing.injective B[X] L).comp σ_injective)

instance : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L

instance : IsScalarTower A (FractionRing A) L := FractionRing.isScalarTower_liftAlgebra A L

/-- The generator `t` of `L`. -/
def t : L := algebraMap B[X] L X

theorem t_ne_zero : t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective B[X] L)).mpr X_ne_zero

/-- `X ∈ A`. -/
def xA : A := ⟨X, ⟨0, by simp⟩⟩

theorem t_sq : t ^ 2 = algebraMap A L xA := by
  rw [algebraMap_A, σ_apply, t, ← map_pow]
  simp [xA]

theorem algebraMap_C_mul_t_sq (b : B) :
    algebraMap B[X] L (C b) * t ^ 2 = algebraMap A L ⟨C b * X, C_mul_X_mem_A b⟩ := by
  rw [algebraMap_A, σ_apply, t, ← map_pow, ← map_mul]
  simp

theorem isIntegral_t : IsIntegral (FractionRing A) t := by
  refine IsIntegral.of_pow two_pos ?_
  rw [t_sq, IsScalarTower.algebraMap_apply A (FractionRing A) L]
  exact isIntegral_algebraMap

theorem algebraMap_mem_adjoin (p : B[X]) :
    algebraMap B[X] L p ∈ IntermediateField.adjoin (FractionRing A) {t} := by
  set F := IntermediateField.adjoin (FractionRing A) {t}
  have hR : ∀ r : A, algebraMap A L r ∈ F := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) L]
    exact IntermediateField.algebraMap_mem _ _
  have ht : t ∈ F := IntermediateField.subset_adjoin _ _ rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n b =>
    have hC : algebraMap B[X] L (C b) ∈ F := by
      have h := algebraMap_C_mul_t_sq b
      rw [← eq_div_iff (pow_ne_zero 2 t_ne_zero)] at h
      rw [h]
      exact div_mem (hR _) (pow_mem ht 2)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact mul_mem hC (pow_mem ht n)

theorem adjoin_t_eq_top : IntermediateField.adjoin (FractionRing A) {t} = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B[X]) z
  exact div_mem (algebraMap_mem_adjoin a) (algebraMap_mem_adjoin b)

instance : Module.Finite (FractionRing A) L := by
  have h := IntermediateField.adjoin.finiteDimensional isIntegral_t
  rw [adjoin_t_eq_top] at h
  exact Module.Finite.equiv
    (IntermediateField.topEquiv (F := FractionRing A) (E := L)).toLinearEquiv

/-- Elements of `L` integral over `A` lie in `B[t]`. -/
theorem exists_of_isIntegral {z : L} (hz : IsIntegral A z) :
    ∃ p : B[X], algebraMap B[X] L p = z := by
  have h : IsIntegral B[X] z := by
    simpa using IsIntegral.map_of_comp_eq σ (RingHom.id L) (by rfl) hz
  exact IsIntegrallyClosed.isIntegral_iff.mp h

/-- The `t`-coefficient of `σ(r) · p` is `r(0) · p₁`. -/
theorem coeff_one_expand_mul (r p : B[X]) :
    (expand B 2 r * p).coeff 1 = r.coeff 0 * p.coeff 1 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [coeff_expand]

theorem not_module_finite_rat_B : ¬ Module.Finite ℚ B := fun _ =>
  (Polynomial.transcendental_X ℚ)
    ((Algebra.IsIntegral.of_finite ℚ B).isIntegral (X : B)).isAlgebraic

/-- **The integral closure of `A = ℚ + X·ℚ[s][X]` in `L` is not a finite `A`-module.** -/
theorem not_finite_integralClosure : ¬ Module.Finite A (integralClosure A L) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hinj := IsFractionRing.injective B[X] L
  choose P hP using fun g : integralClosure A L ↦ exists_of_isIntegral g.property
  have hPeq : ∀ (g : integralClosure A L) (p : B[X]),
      algebraMap B[X] L p = (g : L) → P g = p := fun g p hp ↦ hinj (by rw [hP, hp])
  let D : Submodule ℚ B := Submodule.span ℚ ((fun g ↦ (P g).coeff 1) '' (s : Set _))
  let N : Submodule A (integralClosure A L) :=
    { carrier := {z | (P z).coeff 1 ∈ D}
      zero_mem' := by
        change (P 0).coeff 1 ∈ D
        rw [hPeq 0 0 (by simp)]
        simp
      add_mem' := by
        intro z w hz hw
        change (P (z + w)).coeff 1 ∈ D
        rw [hPeq (z + w) (P z + P w) (by simp [hP])]
        rw [coeff_add]
        exact add_mem hz hw
      smul_mem' := by
        intro r z hz
        change (P (r • z)).coeff 1 ∈ D
        rw [hPeq (r • z) (σ r * P z)
          (by rw [map_mul, hP, ← algebraMap_A]; rfl)]
        rw [σ_apply, coeff_one_expand_mul]
        obtain ⟨m, hm⟩ := r.property
        rw [hm, C_mul']
        exact Submodule.smul_mem _ m hz }
  have hsN : (s : Set _) ⊆ N := fun g hg ↦
    show (P g).coeff 1 ∈ D from Submodule.subset_span ⟨g, hg, rfl⟩
  have htop : (⊤ : Submodule A (integralClosure A L)) ≤ N := by
    rw [← hs]; exact Submodule.span_le.mpr hsN
  have hD : D = ⊤ := by
    refine eq_top_iff.mpr fun b _ ↦ ?_
    have hint : IsIntegral A (algebraMap B[X] L (C b * X)) := by
      refine IsIntegral.of_pow two_pos ?_
      have : algebraMap B[X] L (C b * X) ^ 2 =
          algebraMap A L (⟨C (b ^ 2) * X, C_mul_X_mem_A _⟩ : A) := by
        rw [algebraMap_A, σ_apply, ← map_pow]
        congr 1
        simp [mul_pow, C_pow]
      rw [this]
      exact isIntegral_algebraMap
    let z : integralClosure A L := ⟨_, hint⟩
    have hz : z ∈ N := htop Submodule.mem_top
    have : (P z).coeff 1 ∈ D := hz
    rwa [hPeq z (C b * X) rfl, coeff_C_mul_X] at this
  refine not_module_finite_rat_B ⟨⟨s.image fun g ↦ (P g).coeff 1, ?_⟩⟩
  rw [Finset.coe_image]
  exact hD

/-- **`A = ℚ + X·ℚ[s][X]` is not Japanese.** -/
theorem not_isJapanese_A : ¬ P138.IsJapanese A := fun h =>
  not_finite_integralClosure (h L inferInstance)

end R_158
end DartLean
