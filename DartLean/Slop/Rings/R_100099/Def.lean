module

public import DartLean.Slop.Rings.R_100099.ColexHahnValuationRing
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

/-!
# `V⟦X⟧` is not N-1 for the rank-`ω` valuation domain `V`

This file formalizes the counterexample refuting `MP_14` for `P_137` (Nagata's N-1): the valuation
domain `V = R_100099.V` of `DartLean/Slop/Rings/R_100099/ColexHahnValuationRing.lean` is integrally closed (hence
trivially N-1), but the integral closure of `R_100099 = V⟦X⟧` in its fraction field
is **not** a finite module.

## The escaping elements

For each `m`, put `bₘ := t^{εₘ}` and `dₘ := t^{ε_{m+1}}`.  In `Frac(V)⟦X⟧` the binomial series

  `wₘ := bₘ·√(1 + X/bₘ²) = Σₖ (1/2 choose k)·bₘ^{1-2k}·Xᵏ`

satisfies `wₘ² = bₘ² + X`.  Its `dₘ`-multiple

  `w̃ₘ := dₘ·wₘ = Σₖ (1/2 choose k)·t^{ε_{m+1} + (1-2k)εₘ}·Xᵏ`

has **all** coefficients in `V`, because `ε_{m+1} + k·εₘ > 0` for every `k : ℤ` in the
colexicographic order (`R_100099.eps_succ_add_zsmul_pos`).  So `w̃ₘ` is an honest element of
`R_100099 = V⟦X⟧` and

  `w̃ₘ² = C(dₘ²)·(C(bₘ²) + X)`      (`R_100099.wt_sq`)

which is Chu–Vandermonde `Σ_{i+j=n} (1/2 choose i)(1/2 choose j) = (1 choose n)`
(`Ring.add_choose_eq`) written out coefficientwise.  Consequently
`wₘ := w̃ₘ / C(dₘ) ∈ Frac A` is a square root of `C(bₘ²) + X`, hence integral over `R_100099`.

## The refutation

If the integral closure `T` were a finite `A`-module, a common denominator `c ≠ 0` would satisfy
`c·wₘ ∈ R_100099` for every `m`, i.e. `c·w̃ₘ = C(dₘ)·a` in `R_100099`.  Taking `j₀ := ord c` and
`g := v(c_{j₀})`, the `X^{j₀+1}`-coefficient of that equation reads

  `c_{j₀}·(1/2)t^{ε_{m+1}-εₘ} + c_{j₀+1}·t^{ε_{m+1}+εₘ} = a_{j₀+1}·t^{ε_{m+1}}`

whose left-hand summands have values `g + ε_{m+1} - εₘ` and `≥ ε_{m+1} + εₘ`.  Choosing `m` past
every index of `supp g` makes `g - εₘ < 0`, so the first has value `< ε_{m+1}` while everything
else has value `> ε_{m+1}` — contradiction.

## Main results

* `R_100099.wt_sq` — the Chu–Vandermonde square identity.
* `R_100099.exists_common_denominator` — a f.g. `A`-subalgebra of `Frac A` has a common
  denominator (generic, reusable).
* `R_100099.not_module_finite_integralClosure` — the integral closure of `V⟦X⟧` in its
  fraction field is not a finite module.
* `R_100099.not_isIntegrallyClosed` — a fortiori, `V⟦X⟧` is not integrally closed.
-/

noncomputable section

namespace DartLean
namespace R_100099

open R_100099 PowerSeries

universe u

/-! ## A generic common-denominator lemma -/

/-- If an `A`-subalgebra `T` of a fraction field `L` of the domain `A` is a **finite** `A`-module,
then a single nonzero `c : A` clears the denominators of all of `T` at once (the *conductor*
`(A : T)` is nonzero).  This is the only consequence of `Module.Finite` used by the refutation. -/
theorem exists_common_denominator {A : Type*} [CommRing A] [IsDomain A] (L : Type*) [Field L]
    [Algebra A L] [IsFractionRing A L] (T : Subalgebra A L) [Module.Finite A T] :
    ∃ c : A, c ≠ 0 ∧ ∀ x ∈ T, ∃ a : A, algebraMap A L c * x = algebraMap A L a := by
  classical
  obtain ⟨s, hs⟩ := (Module.finite_def (R := A) (M := T)).mp inferInstance
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples (M := nonZeroDivisors A) (S := L) s (fun x => (x : L))
  refine ⟨(b : A), nonZeroDivisors.coe_ne_zero b, ?_⟩
  have key : ∀ y ∈ Submodule.span A (s : Set T),
      ∃ a : A, algebraMap A L (b : A) * ((y : T) : L) = algebraMap A L a := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨a, ha⟩ := hb z hz
        exact ⟨a, by rw [ha, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
        obtain ⟨a₁, h₁⟩ := hp
        obtain ⟨a₂, h₂⟩ := hq
        refine ⟨a₁ + a₂, ?_⟩
        have : ((p + q : T) : L) = (p : L) + (q : L) := rfl
        rw [this, mul_add, h₁, h₂, map_add]
    | smul r p _ hp =>
        obtain ⟨a, h⟩ := hp
        refine ⟨r * a, ?_⟩
        have : ((r • p : T) : L) = algebraMap A L r * (p : L) := by
          rw [Algebra.smul_def]; rfl
        rw [this, ← mul_assoc, mul_comm (algebraMap A L (b : A)), mul_assoc, h, ← map_mul]
  intro x hx
  exact key ⟨x, hx⟩ (hs ▸ Submodule.mem_top)

/-! ## The escaping power series `w̃ₘ` -/

/-- The binomial coefficients `(1/2 choose n)`. -/
def gam (n : ℕ) : ℚ := Ring.choose (1 / 2 : ℚ) n

@[simp] theorem gam_zero : gam 0 = 1 := Ring.choose_zero_right _

@[simp] theorem gam_one : gam 1 = 1 / 2 := Ring.choose_one_right _

/-- The value `ε_{m+1} + (1 - 2n)·εₘ` of the `n`-th coefficient of `w̃ₘ`. -/
def wexp (m n : ℕ) : Γ := eps (m + 1) + (1 - 2 * (n : ℤ)) • eps m

theorem wexp_pos (m n : ℕ) : 0 < wexp m n := eps_succ_add_zsmul_pos m _

/-- The `n`-th coefficient of `w̃ₘ`, as an element of `V`. -/
def wc (m n : ℕ) : V.{u} := ⟨T (wexp m n) (gam n), T_mem_V (wexp_pos m n).le _⟩

@[simp] theorem coe_wc (m n : ℕ) : ((wc.{u} m n : V.{u}) : K.{u}) = T (wexp m n) (gam n) := rfl

/-- `w̃ₘ = dₘ·wₘ ∈ V⟦X⟧`, the `dₘ`-multiple of the binomial series `bₘ·√(1 + X/bₘ²)`. -/
def wt (m : ℕ) : PowerSeries V.{u} := PowerSeries.mk (wc m)

@[simp] theorem coeff_wt (m n : ℕ) : PowerSeries.coeff n (wt.{u} m) = wc m n :=
  PowerSeries.coeff_mk _ _

/-- `dₘ = t^{ε_{m+1}}`. -/
def dd (m : ℕ) : V.{u} := ⟨T (eps (m + 1)) 1, T_mem_V (eps_pos _).le _⟩

/-- `bₘ = t^{εₘ}`. -/
def bb (m : ℕ) : V.{u} := ⟨T (eps m) 1, T_mem_V (eps_pos _).le _⟩

@[simp] theorem coe_dd (m : ℕ) : ((dd.{u} m : V.{u}) : K.{u}) = T (eps (m + 1)) 1 := rfl
@[simp] theorem coe_bb (m : ℕ) : ((bb.{u} m : V.{u}) : K.{u}) = T (eps m) 1 := rfl

theorem dd_ne_zero (m : ℕ) : dd.{u} m ≠ 0 := by
  intro h
  exact T_ne_zero (eps (m + 1)) one_ne_zero (congrArg (Subtype.val) h)

/-- The exponent occurring in the `n`-th coefficient of `w̃ₘ²`. -/
def sexp (m n : ℕ) : Γ := (2 : ℤ) • eps (m + 1) + (2 - 2 * (n : ℤ)) • eps m

/-- **Chu–Vandermonde, coefficientwise.**  The `n`-th coefficient of `w̃ₘ²` is
`(1 choose n)·t^{2ε_{m+1} + (2-2n)εₘ}`. -/
theorem coeff_wt_sq (m n : ℕ) :
    ((PowerSeries.coeff n (wt.{u} m * wt m) : V.{u}) : K.{u})
      = T (sexp m n) (Ring.choose (1 : ℚ) n) := by
  rw [PowerSeries.coeff_mul]
  simp only [coeff_wt]
  push_cast
  rw [Finset.sum_congr rfl (g := fun p => T.{u} (sexp m n) (gam p.1 * gam p.2))
    (fun p hp => ?_), T_sum]
  · congr 1
    rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, Ring.add_choose_eq n (Commute.all _ _)]
    rfl
  · rw [coe_wc, coe_wc, T_mul_T]
    congr 1
    have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hpn]
    simp only [wexp, sexp]
    rw [show ((2 : ℤ) - 2 * ((p.1 + p.2 : ℕ) : ℤ)) = (1 - 2 * (p.1 : ℤ)) + (1 - 2 * (p.2 : ℤ)) by
        push_cast; ring,
      add_smul, show ((2 : ℤ) • eps (m + 1)) = eps (m + 1) + eps (m + 1) by rw [two_smul]]
    abel

/-- **The square identity.**  `w̃ₘ² = C(dₘ²)·(C(bₘ²) + X)` — the equation that makes
`wₘ = w̃ₘ/C(dₘ)` a square root of `bₘ² + X`, hence integral over `V⟦X⟧`. -/
theorem wt_sq (m : ℕ) :
    wt.{u} m * wt m = PowerSeries.C (dd.{u} m ^ 2) * (PowerSeries.C (bb.{u} m ^ 2) + X) := by
  refine PowerSeries.ext fun n => Subtype.ext ?_
  rw [coeff_wt_sq]
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  push_cast
  rcases n with _ | _ | n
  · -- `n = 0`
    simp only [sexp]
    norm_num
    rw [pow_two, pow_two, T_one_mul_T_one, T_one_mul_T_one, T_one_mul_T_one]
    congr 1
    abel
  · -- `n = 1`
    simp only [sexp]
    norm_num
    rw [pow_two, T_one_mul_T_one]
    congr 1
    abel
  · -- `n ≥ 2`
    have h1 : Ring.choose (1 : ℚ) (n + 2) = 0 := by
      rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, Ring.choose_natCast]
      simp [Nat.choose_eq_zero_of_lt]
    rw [h1, T_zero]
    norm_num

end R_100099

/-- **R_100099**: the power series ring `V⟦X⟧` over the rank-`ω` valuation domain `V`. -/
abbrev R_100099.{u} : Type u := PowerSeries R_100099.V.{u}

namespace R_100099

open PowerSeries

universe u

/-! ## The refutation -/

section Refute

/-- `L = Frac(V⟦X⟧)`. -/
abbrev L : Type u := FractionRing R_100099.{u}

theorem C_dd_mem (m : ℕ) :
    (PowerSeries.C (dd.{u} m) : R_100099.{u}) ∈ nonZeroDivisors R_100099.{u} := by
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h
  exact dd_ne_zero m (by simpa using congrArg (PowerSeries.coeff 0) h)

/-- `wₘ = w̃ₘ / C(dₘ) ∈ Frac(V⟦X⟧)`. -/
def w (m : ℕ) : L.{u} :=
  IsLocalization.mk' L.{u} (wt.{u} m) ⟨PowerSeries.C (dd.{u} m), C_dd_mem m⟩

theorem w_spec (m : ℕ) :
    w.{u} m * algebraMap R_100099.{u} L.{u} (PowerSeries.C (dd.{u} m)) =
      algebraMap R_100099.{u} L.{u} (wt.{u} m) :=
  IsLocalization.mk'_spec _ _ _

/-- `wₘ² = bₘ² + X` in `Frac(V⟦X⟧)`. -/
theorem w_sq (m : ℕ) :
    w.{u} m ^ 2 = algebraMap R_100099.{u} L.{u} (PowerSeries.C (bb.{u} m ^ 2) + X) := by
  have hne : algebraMap R_100099.{u} L.{u} (PowerSeries.C (dd.{u} m)) ≠ 0 := by
    simp only [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R_100099.{u} L.{u})]
    exact nonZeroDivisors.coe_ne_zero ⟨_, C_dd_mem.{u} m⟩
  have key : w.{u} m ^ 2 * algebraMap R_100099.{u} L.{u} (PowerSeries.C (dd.{u} m)) ^ 2
      = algebraMap R_100099.{u} L.{u} (PowerSeries.C (bb.{u} m ^ 2) + X) *
        algebraMap R_100099.{u} L.{u} (PowerSeries.C (dd.{u} m)) ^ 2 := by
    rw [← mul_pow, w_spec, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    rw [pow_two (wt.{u} m), wt_sq]
    simp only [map_pow]
    ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hne) key

theorem w_isIntegral (m : ℕ) : IsIntegral R_100099.{u} (w.{u} m) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (PowerSeries.C (bb.{u} m ^ 2) + X), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
  · simp [w_sq m]

/-- The `X^{j+1}`-coefficient of `c·w̃ₘ`, expanded: only the two top terms survive. -/
theorem coeff_succ_mul_wt {c : R_100099.{u}} {j : ℕ} (hlt : ∀ i < j, PowerSeries.coeff i c = 0)
    (m : ℕ) :
    PowerSeries.coeff (j + 1) (c * wt.{u} m)
      = PowerSeries.coeff j c * wc.{u} m 1 + PowerSeries.coeff (j + 1) c * wc.{u} m 0 := by
  classical
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [hlt i (Finset.mem_range.mp hi), zero_mul])]
  simp

/-- Finiteness of the integral closure would give a **single** `c ≠ 0` clearing the denominator of
every `wₘ` at once; in `V⟦X⟧` this reads `c·w̃ₘ = C(dₘ)·a`. -/
theorem exists_denominator_eq
    (hfin : Module.Finite R_100099.{u} (integralClosure R_100099.{u} L.{u})) :
    ∃ c : R_100099.{u}, c ≠ 0 ∧
      ∀ m : ℕ, ∃ a : R_100099.{u}, c * wt.{u} m = PowerSeries.C (dd.{u} m) * a := by
  obtain ⟨c, hc, hall⟩ := exists_common_denominator L.{u} (integralClosure R_100099.{u} L.{u})
  refine ⟨c, hc, fun m => ?_⟩
  obtain ⟨a, ha⟩ := hall (w.{u} m) (w_isIntegral m)
  refine ⟨a, IsFractionRing.injective R_100099.{u} L.{u} ?_⟩
  rw [map_mul, map_mul, ← w_spec m, ← mul_assoc, ha]
  exact mul_comm _ _

/-- **The refutation.**  The integral closure of `R_100099 = V⟦X⟧` in its
fraction field is not a finite module: no single `c` can clear the denominators of the whole
family `wₘ`. -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite R_100099.{u} (integralClosure R_100099.{u} L.{u}) := by
  classical
  intro hfin
  obtain ⟨c, hc, hall⟩ := exists_denominator_eq.{u} hfin
  -- the order `j` of `c`
  have hex : ∃ n, PowerSeries.coeff n c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (PowerSeries.ext hcon)
  have hj : PowerSeries.coeff (Nat.find hex) c ≠ 0 := Nat.find_spec hex
  have hjlt : ∀ i < Nat.find hex, PowerSeries.coeff i c = 0 :=
    fun i hi => not_not.mp (Nat.find_min hex hi)
  set j := Nat.find hex with hjdef
  -- the value `g` of the leading coefficient of `c`
  set P : K.{u} := ((PowerSeries.coeff j c : V.{u}) : K.{u}) with hPdef
  have hP : P ≠ 0 := fun h => hj (Subtype.ext h)
  have hvP : v.{u} P = (P.order : WithTop Γ) := HahnSeries.addVal_apply_of_ne hP
  -- choose `m` past the whole support of `g`
  obtain ⟨m, hm⟩ := exists_gt_support P.order
  obtain ⟨a, ha⟩ := hall m
  -- the `X^{j+1}` coefficient of `c·w̃ₘ = C(dₘ)·a`
  have hcoeff := congrArg (PowerSeries.coeff (j + 1)) ha
  rw [coeff_succ_mul_wt hjlt m, PowerSeries.coeff_C_mul] at hcoeff
  -- push into `K`
  set Q : K.{u} := ((PowerSeries.coeff (j + 1) c : V.{u}) : K.{u}) with hQdef
  set R : K.{u} := ((PowerSeries.coeff (j + 1) a : V.{u}) : K.{u}) with hRdef
  have hK : P * T (wexp m 1) (gam 1) + Q * T (wexp m 0) (gam 0) = T (eps (m + 1)) 1 * R := by
    have := congrArg (fun x : V.{u} => (x : K.{u})) hcoeff
    push_cast at this
    simpa [hPdef, hQdef, hRdef] using this
  -- valuation of the first summand: `g + ε_{m+1} - εₘ`, which is `< ε_{m+1}`
  have hv1 : v.{u} (P * T (wexp m 1) (gam 1)) = ((P.order + wexp m 1 : Γ) : WithTop Γ) := by
    rw [AddValuation.map_mul, hvP, v_T _ (by norm_num : gam 1 ≠ 0), ← WithTop.coe_add]
  have hlt1 : (P.order + wexp m 1 : Γ) < eps (m + 1) := by
    have : P.order + wexp m 1 = (P.order - eps m) + eps (m + 1) := by
      simp only [wexp]
      rw [show ((1 : ℤ) - 2 * ((1 : ℕ) : ℤ)) = -1 by norm_num, neg_one_zsmul]
      abel
    rw [this]
    simpa using add_lt_add_right hm (eps (m + 1))
  -- valuation of the second summand and of the right-hand side: both `≥ ε_{m+1}`
  have hv2 : ((eps (m + 1) : Γ) : WithTop Γ) ≤ v.{u} (Q * T (wexp m 0) (gam 0)) := by
    rw [AddValuation.map_mul, v_T _ (by norm_num : gam 0 ≠ 0)]
    have hQv : (0 : WithTop Γ) ≤ v.{u} Q := (PowerSeries.coeff (j + 1) c : V.{u}).property
    have hle : ((eps (m + 1) : Γ) : WithTop Γ) ≤ ((wexp m 0 : Γ) : WithTop Γ) := by
      rw [WithTop.coe_le_coe]
      simp only [wexp]
      rw [show ((1 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = 1 by norm_num, one_zsmul]
      simpa using (eps_pos m).le
    calc ((eps (m + 1) : Γ) : WithTop Γ) ≤ ((wexp m 0 : Γ) : WithTop Γ) := hle
      _ = 0 + ((wexp m 0 : Γ) : WithTop Γ) := (zero_add _).symm
      _ ≤ v.{u} Q + ((wexp m 0 : Γ) : WithTop Γ) := by gcongr
  have hv3 : ((eps (m + 1) : Γ) : WithTop Γ) ≤ v.{u} (T (eps (m + 1)) 1 * R) := by
    rw [AddValuation.map_mul, v_T _ (one_ne_zero)]
    have hRv : (0 : WithTop Γ) ≤ v.{u} R := (PowerSeries.coeff (j + 1) a : V.{u}).property
    calc ((eps (m + 1) : Γ) : WithTop Γ) = ((eps (m + 1) : Γ) : WithTop Γ) + 0 := (add_zero _).symm
      _ ≤ ((eps (m + 1) : Γ) : WithTop Γ) + v.{u} R := by gcongr
  -- but the first summand is the difference of two things of value `≥ ε_{m+1}`
  have hsub : P * T (wexp m 1) (gam 1)
      = T (eps (m + 1)) 1 * R - Q * T (wexp m 0) (gam 0) := eq_sub_of_add_eq hK
  have hbig : ((eps (m + 1) : Γ) : WithTop Γ) ≤ v.{u} (P * T (wexp m 1) (gam 1)) := by
    rw [hsub]
    exact le_trans (le_min hv3 hv2) (AddValuation.map_sub _ _ _)
  rw [hv1] at hbig
  exact absurd (WithTop.coe_le_coe.mp hbig) (not_le.mpr hlt1)

/-- **Corollary (Ohm 0.1, explicitly).**  `V⟦X⟧` is not even integrally closed: `wₘ` is integral
over it and not in it.  (Formally: an integrally closed domain has integral closure `⊥`, which is
a finite module.) -/
theorem not_isIntegrallyClosed : ¬ IsIntegrallyClosed R_100099.{u} := by
  intro h
  refine not_module_finite_integralClosure.{u} ?_
  rw [IsIntegrallyClosed.integralClosure_eq_bot R_100099.{u} L.{u}]
  exact Module.Finite.equiv
    (Algebra.botEquivOfInjective (IsFractionRing.injective R_100099.{u} L.{u})).symm.toLinearEquiv

end Refute

end R_100099
end DartLean
