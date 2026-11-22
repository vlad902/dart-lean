module

public import DartLean.Slop.NCAdicCompletion.Engines
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Power series as an `I`-adic completion, over a noncommutative ring

For any ring `S`, `X` is central in `S[X]`, so `(X) = S[X] X` is a two-sided proper ideal with
`(X)ⁿ = S[X] Xⁿ = {f | coeff f i = 0 for i < n}`, and
`NCAdicCompletion (X) S[X] ≃+* S⟦X⟧` (`powerSeriesEquiv`): `F ↦ (trunc n F mod Xⁿ)ₙ`.

Consequences for `MP_13`:
* `not_MP_13_of_polynomial_powerSeries`: a nontrivial `S` with `P S[X]` and `¬ P S⟦X⟧`
  refutes `MP_13 P`;
* `MP_14_of_MP_12_of_MP_13`: `MP_12 P ∧ MP_13 P → MP_14 P`, i.e. any `¬ MP_14` refutation of a
  property with `MP_12` refutes `MP_13`.
-/

@[expose] public section

universe u

open Polynomial

namespace NCAdicCompletion

namespace PowerSeries

variable {S : Type u} [Ring S]

/-- The ideal `(X) = S[X] X` of `S[X]`. -/
noncomputable abbrev idealX (S : Type u) [Ring S] : Ideal S[X] := Ideal.span {X}

instance : (idealX S).IsTwoSided := by
  refine ⟨fun {a} b ha ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  exact Ideal.mem_span_singleton'.mpr ⟨c * b, by rw [mul_assoc, mul_assoc, X_mul]⟩

theorem mem_span_X_pow_iff {n : ℕ} {f : S[X]} :
    f ∈ Ideal.span {(X : S[X]) ^ n} ↔ ∀ i < n, f.coeff i = 0 := by
  rw [← X_pow_dvd_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, X_pow_mul.symm⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, X_pow_mul.symm⟩

theorem idealX_pow (n : ℕ) : idealX S ^ n = Ideal.span {(X : S[X]) ^ n} := by
  induction n with
  | zero => rw [Submodule.pow_zero, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one]
  | succ n ih =>
    rw [Submodule.pow_succ, ih]
    refine le_antisymm (Submodule.mul_le.mpr fun a ha b hb ↦ ?_) ?_
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine Ideal.mem_span_singleton'.mpr ⟨c * d, ?_⟩
      calc c * d * X ^ (n + 1) = c * (d * X ^ n) * X := by rw [pow_succ]; simp only [mul_assoc]
        _ = c * (X ^ n * d) * X := by rw [X_pow_mul]
        _ = c * X ^ n * (d * X) := by simp only [mul_assoc]
    · rw [Ideal.span_le, Set.singleton_subset_iff, pow_succ]
      exact Submodule.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_span_singleton_self _)

theorem mem_level_iff {n : ℕ} {f : S[X]} :
    f ∈ (idealX S ^ n • ⊤ : Ideal S[X]) ↔ ∀ i < n, f.coeff i = 0 := by
  rw [smul_top_eq_pow, idealX_pow, mem_span_X_pow_iff]

theorem mk_eq_mk_iff {n : ℕ} {f g : S[X]} :
    Ideal.Quotient.mk (idealX S ^ n • ⊤ : Ideal S[X]) f =
      Ideal.Quotient.mk (idealX S ^ n • ⊤ : Ideal S[X]) g ↔ ∀ i < n, f.coeff i = g.coeff i := by
  rw [Ideal.Quotient.eq, mem_level_iff]
  simp only [coeff_sub, sub_eq_zero]

/-- The level-`n` image of a power series: its truncation mod `Xⁿ`. -/
noncomputable def toLevel (n : ℕ) (F : PowerSeries S) : S[X] ⧸ (idealX S ^ n • ⊤ : Ideal S[X]) :=
  Ideal.Quotient.mk _ (PowerSeries.trunc n F)

theorem coeff_trunc_of_lt {n i : ℕ} (h : i < n) (F : PowerSeries S) :
    (PowerSeries.trunc n F).coeff i = PowerSeries.coeff i F := by
  simp [PowerSeries.coeff_trunc, h]

/-- The map `S⟦X⟧ → NCAdicCompletion (X) S[X]`. -/
noncomputable def toCompletion : PowerSeries S →+* NCAdicCompletion (idealX S) S[X] where
  toFun F := ⟨fun n ↦ toLevel n F, fun {m n} hmn ↦ by
    change transitionMap _ _ hmn (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
    rw [transitionMap_ideal_mk]
    refine mk_eq_mk_iff.mpr fun i hi ↦ ?_
    rw [coeff_trunc_of_lt (hi.trans_le hmn), coeff_trunc_of_lt hi]⟩
  map_one' := ext fun n ↦ by
    change toLevel n 1 = Ideal.Quotient.mk _ 1
    refine mk_eq_mk_iff.mpr fun i hi ↦ ?_
    rw [coeff_trunc_of_lt hi, PowerSeries.coeff_one, Polynomial.coeff_one, eq_comm]
  map_mul' F G := ext fun n ↦ by
    change toLevel n (F * G) = toLevel n F * toLevel n G
    rw [toLevel, toLevel, toLevel, ← map_mul]
    refine mk_eq_mk_iff.mpr fun i hi ↦ ?_
    rw [coeff_trunc_of_lt hi, PowerSeries.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h := Finset.mem_antidiagonal.mp hp
    rw [coeff_trunc_of_lt (by omega), coeff_trunc_of_lt (by omega)]
  map_zero' := ext fun n ↦ by
    change toLevel n 0 = 0
    rw [toLevel, map_zero, map_zero]
  map_add' F G := ext fun n ↦ by
    change toLevel n (F + G) = toLevel n F + toLevel n G
    rw [toLevel, toLevel, toLevel, map_add, map_add]

theorem toCompletion_val (F : PowerSeries S) (n : ℕ) :
    (toCompletion F).val n = Ideal.Quotient.mk _ (PowerSeries.trunc n F) :=
  rfl

theorem toCompletion_injective : Function.Injective (toCompletion (S := S)) := by
  refine (injective_iff_map_eq_zero _).mpr fun F hF ↦ PowerSeries.ext fun i ↦ ?_
  have h : (toCompletion F).val (i + 1) = Ideal.Quotient.mk _ 0 := by rw [hF]; rfl
  rw [toCompletion_val, mk_eq_mk_iff] at h
  simpa [coeff_trunc_of_lt (Nat.lt_succ_self i)] using h i (Nat.lt_succ_self i)

theorem toCompletion_surjective : Function.Surjective (toCompletion (S := S)) := by
  intro x
  choose p hp using fun n ↦ Ideal.Quotient.mk_surjective (x.val n)
  refine ⟨PowerSeries.mk fun i ↦ (p (i + 1)).coeff i, ext fun n ↦ ?_⟩
  rw [toCompletion_val, ← hp n, mk_eq_mk_iff]
  intro i hi
  rw [coeff_trunc_of_lt hi, PowerSeries.coeff_mk]
  have hc := x.property (show i + 1 ≤ n by omega)
  rw [← hp n, ← hp (i + 1)] at hc
  exact ((mk_eq_mk_iff.mp hc) i (Nat.lt_succ_self i)).symm

/-- **`S⟦X⟧` is the `(X)`-adic completion of `S[X]`**, for any (noncommutative) ring `S`. -/
noncomputable def powerSeriesEquiv : NCAdicCompletion (idealX S) S[X] ≃+* PowerSeries S :=
  (RingEquiv.ofBijective toCompletion ⟨toCompletion_injective, toCompletion_surjective⟩).symm

theorem idealX_ne_top [Nontrivial S] : idealX S ≠ ⊤ := by
  intro h
  have h1 : (1 : S[X]) ∈ idealX S := by rw [h]; exact Submodule.mem_top
  rw [idealX, ← pow_one (X : S[X])] at h1
  have := mem_span_X_pow_iff.mp h1 0 one_pos
  simp at this

end PowerSeries

end NCAdicCompletion

namespace DartLean

open NCAdicCompletion.PowerSeries

/-- **Power-series refutation engine for `MP_13`.** If `P` holds for `S[X]` but not for `S⟦X⟧`,
then `P` is not preserved by `I`-adic completion (`S⟦X⟧ = S[X]^_(X)`). -/
theorem not_MP_13_of_polynomial_powerSeries {P : RingProperty} {S : Type u} [Ring S]
    [Nontrivial S] (h1 : P.left S[X]) (h2 : ¬ P.left (PowerSeries S)) : ¬ MP_13.{u} P :=
  fun h ↦ h2 (P.well_defined powerSeriesEquiv (h (idealX S) idealX_ne_top h1))

/-- `MP_12 ∧ MP_13 → MP_14`: `S⟦X⟧` is the `(X)`-adic completion of `S[X]`. -/
theorem MP_14_of_MP_12_of_MP_13 {P : RingProperty} (h12 : MP_12.{u} P) (h13 : MP_13.{u} P) :
    MP_14.{u} P := by
  intro S _ hS
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · have : Subsingleton (PowerSeries S) := inferInstanceAs (Subsingleton (MvPowerSeries Unit S))
    refine P.well_defined (RingEquiv.ofBijective (PowerSeries.C (R := S))
      ⟨fun a b _ ↦ Subsingleton.elim a b, fun F ↦ ⟨0, Subsingleton.elim _ _⟩⟩) hS
  · exact P.well_defined powerSeriesEquiv (h13 (idealX S) idealX_ne_top (h12 hS))

/-- Contrapositive of `MP_14_of_MP_12_of_MP_13`. -/
theorem not_MP_13_of_MP_12_of_not_MP_14 {P : RingProperty} (h12 : MP_12.{u} P)
    (h14 : ¬ MP_14.{u} P) : ¬ MP_13.{u} P :=
  fun h13 ↦ h14 (MP_14_of_MP_12_of_MP_13 h12 h13)

end DartLean
