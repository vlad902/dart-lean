module

public import DartLean.Slop.Rings.R_144.Localization
public import DartLean.Slop.Rings.R_145.Def
public import DartLean.Slop.Valuation.Torch

@[expose] public section

/-!
# `F144` as the fraction field of `R_144`, and the identification `Q145 ≃ F144`

`R_145 = TrivSqZeroExt R_144 Mod145` with `Mod145 = Q145 ⧸ Sloc145`, where `Q145` is the
*abstract* fraction field `FractionRing R_144` and `Sloc145` is `(R_144)_{M144}` realized inside
it.  All of the order calculus of `Rings/R_144/Localization.lean` lives in the *concrete* Hahn
field `F144 = ℂ((x^ℚ))`, so this file builds the bridge

* `L145 : Q145 →+* F144` — the unique extension of `incl144` (injective, and in fact bijective);
* `mem_Sloc145_iff : q ∈ Sloc145 ↔ L145 q ∈ D144₁`;
* `equivF145 : Q145 ≃+* F144`.

The technical heart is the **approximation lemma** `exists_approx`: `R_144` is dense in
`D144₁ = (R_144)_{M144}` for the `v₁`-adic topology.  Concretely, `(1-x)⁻¹ = ∑ xᵏ` is
approximated to order `N` by the polynomial `∑_{k<N} xᵏ ∈ R_144`, because
`(∑_{k<N} xᵏ)·(1-x) = 1 - x^N`.  This is the only input needed to see that `Q145 ⧸ Sloc145` is a
*uniserial* `R_144`-module (`Rings/R_145/Mod.lean`).
-/

noncomputable section

namespace DartLean

variable {prm : R_145.Param}

open HahnSeries

/-! ## `L145 : Q145 →+* F144` -/

theorem incl144_isUnit_of_mem_nonZeroDivisors (y : nonZeroDivisors (R_144 prm)) :
    IsUnit (incl144 prm (y : R_144 prm)) :=
  isUnit_iff_ne_zero.mpr (incl144_ne_zero (nonZeroDivisors.coe_ne_zero y))

/-- The canonical extension of `incl144 : R_144 →+* F144` to the fraction field. -/
def L145 (prm : R_144.Param) : Q145 prm →+* F144 :=
  IsLocalization.lift (M := nonZeroDivisors (R_144 prm)) incl144_isUnit_of_mem_nonZeroDivisors

@[simp] theorem L145_algebraMap (a : R_144 prm) : L145 prm (algebraMap (R_144 prm) (Q145 prm) a) =
    incl144 prm a :=
  IsLocalization.lift_eq _ a

theorem L145_injective : Function.Injective (L145 prm) := (L145 prm).injective

/-! ## Valuation bookkeeping -/

theorem v144_incl_nonneg (a : R_144 prm) : (0 : WithTop ℚ) ≤ v144 (incl144 prm a) :=
  v144_nonneg_of_mem a

theorem v144_incl_eq_zero_of_notMem_M144 {s : R_144 prm} (hs : s ∉ M144 prm) :
    v144 (incl144 prm s) = 0 := by
  rw [mem_M144] at hs
  exact le_antisymm (not_lt.mp hs) (v144_incl_nonneg s)

theorem v144_incl_y : v144 (incl144 prm (y_R144 prm)) = 0 :=
  v144_incl_eq_zero_of_notMem_M144 y_R144_notMem_M144

theorem v144_incl_y_pow (n : ℕ) : v144 (incl144 prm (y_R144 prm ^ n)) = 0 := by
  rw [map_pow, AddValuation.map_pow, v144_incl_y, nsmul_zero]

theorem v144_incl_x_pow (N : ℕ) : v144 (incl144 prm (x_R144 prm ^ N)) = ((N : ℚ) : WithTop ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [pow_succ, map_mul, AddValuation.map_mul, ih, incl144_x_R144, v144_x144]
      push_cast
      rfl

theorem v144_inv_eq_zero {f : F144} (hf : f ≠ 0) (h : v144 f = 0) : v144 f⁻¹ = 0 := by
  have h1 : v144 f + v144 f⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hf, AddValuation.map_one]
  rw [h, zero_add] at h1
  exact h1

/-! ## The approximation lemma -/

/-- Every element of `D₁` becomes an element of `R_144` after multiplication by a power of
`y = 1 - x` (which is a unit at `M144`).  This is the `y`-explicit form of
`exists_mul_mem_R_144_of_mem_D144₁`. -/
theorem exists_pow_y_mul_mem {c : F144} (hc : c ∈ D144₁) :
    ∃ (n : ℕ) (b : R_144 prm), c * incl144 prm (y_R144 prm ^ n) = incl144 prm b := by
  rcases eq_or_ne c 0 with rfl | hz
  · exact ⟨0, 0, by simp⟩
  have hford : 0 ≤ c.order := (mem_D144₁_iff_order hz).mp hc
  have hsf : (phi144 prm).symm c ≠ 0 := by simpa using hz
  obtain ⟨n, hn⟩ := exists_nat_ge (-((phi144 prm).symm c).order)
  set s : R_144 prm := y_R144 prm ^ n with hs
  have hsne : s ≠ 0 := pow_ne_zero n y_R144_ne_zero
  have hord1s : ord1 s = 0 := by rw [hs, ord1_pow y_R144_ne_zero, ord1_y_R144, mul_zero]
  have hord2s : ord2 s = n := by rw [hs, ord2_pow y_R144_ne_zero, ord2_y_R144, mul_one]
  have hprod : c * incl144 prm s ≠ 0 := mul_ne_zero hz (incl144_ne_zero hsne)
  have h1 : 0 ≤ (c * incl144 prm s).order := by
    rw [HahnSeries.order_mul hz (incl144_ne_zero hsne)]
    have hz0 : (incl144 prm s).order = 0 := hord1s
    rw [hz0, add_zero]
    exact hford
  have h2 : 0 ≤ ((phi144 prm).symm (c * incl144 prm s)).order := by
    rw [map_mul, HahnSeries.order_mul hsf (symm_incl144_ne_zero hsne)]
    have hz0 : ((phi144 prm).symm (incl144 prm s)).order = (n : ℚ) := hord2s
    rw [hz0]
    linarith
  exact ⟨n, ⟨c * incl144 prm s, mem_R_144_of_order hprod h1 h2⟩, rfl⟩

theorem y_eq_one_sub_x : y_R144 prm = 1 - x_R144 prm := by
  have := x_add_y_R144 (prm := prm)
  linear_combination this

/-- **`R_144` is `v₁`-adically dense in `D₁`.**  Writing `c = b·(1-x)⁻ⁿ` with `b ∈ R_144`
(`exists_pow_y_mul_mem`), the truncation `t = ∑_{k<N} xᵏ ∈ R_144` of the geometric series
satisfies `t·(1-x) = 1 - x^N`, so `a = b·tⁿ ∈ R_144` differs from `c` by something of
`v₁`-valuation at least `N`. -/
theorem exists_approx {c : F144} (hc : c ∈ D144₁) (γ : ℚ) :
    ∃ a : R_144 prm, ((γ : ℚ) : WithTop ℚ) ≤ v144 (incl144 prm a - c) := by
  obtain ⟨n, b, hb⟩ := exists_pow_y_mul_mem hc
  obtain ⟨N, hN⟩ := exists_nat_ge γ
  set t : R_144 prm := ∑ k ∈ Finset.range N, x_R144 prm ^ k with ht
  have hty : t * y_R144 prm = 1 - x_R144 prm ^ N := by
    have h := geom_sum_mul (x_R144 prm) N
    rw [y_eq_one_sub_x, ht]
    linear_combination -h
  set w : R_144 prm := (1 - x_R144 prm ^ N) ^ n - 1 with hw
  have hdvd : x_R144 prm ^ N ∣ w := by
    have h : ((1 : R_144 prm) - x_R144 prm ^ N) - 1 ∣ (1 - x_R144 prm ^ N) ^ n - 1 ^ n :=
      sub_dvd_pow_sub_pow _ _ n
    rw [one_pow] at h
    have hsimp : ((1 : R_144 prm) - x_R144 prm ^ N) - 1 = -(x_R144 prm ^ N) := by ring
    rw [hsimp, neg_dvd] at h
    exact h
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨b * t ^ n, ?_⟩
  -- The key identity, after clearing the `(1-x)ⁿ` denominator.
  have hkey : (incl144 prm (b * t ^ n) - c) * incl144 prm (y_R144 prm ^ n) = incl144 prm (b * w) :=
      by
    have h1 : incl144 prm (b * t ^ n) * incl144 prm (y_R144 prm ^ n)
        = incl144 prm (b * (1 - x_R144 prm ^ N) ^ n) := by
      rw [← map_mul]
      congr 1
      rw [← hty]
      ring
    rw [sub_mul, h1, hb, hw]
    rw [← map_sub]
    congr 1
    ring
  have hyv : v144 (incl144 prm (y_R144 prm ^ n)) = 0 := v144_incl_y_pow n
  have hmul : v144 (incl144 prm (b * t ^ n) - c) + v144 (incl144 prm (y_R144 prm ^ n))
      = v144 (incl144 prm (b * w)) := by
    rw [← AddValuation.map_mul, hkey]
  rw [hyv, add_zero] at hmul
  rw [hmul]
  have hbw : v144 (incl144 prm (b * w)) = v144 (incl144 prm b) + v144 (incl144 prm w) := by
    rw [map_mul, AddValuation.map_mul]
  have hwv : ((N : ℚ) : WithTop ℚ) ≤ v144 (incl144 prm w) := by
    rw [hu, map_mul, AddValuation.map_mul, v144_incl_x_pow]
    exact le_add_of_nonneg_right (v144_incl_nonneg u)
  calc ((γ : ℚ) : WithTop ℚ) ≤ ((N : ℚ) : WithTop ℚ) := by exact_mod_cast hN
    _ ≤ v144 (incl144 prm b) + v144 (incl144 prm w) := by
        simpa using add_le_add (v144_incl_nonneg b) hwv
    _ = v144 (incl144 prm (b * w)) := hbw.symm

/-! ## `Sloc145` corresponds to `D144₁` -/

theorem mem_Sloc145_iff (q : Q145 prm) : q ∈ Sloc145 prm ↔ L145 prm q ∈ D144₁ := by
  constructor
  · intro hq
    obtain ⟨a, s, hs, rfl⟩ := mem_Sloc145.mp hq
    have hs0 : s ≠ 0 := ne_zero_of_notMem_M144 hs
    have hincls : incl144 prm s ≠ 0 := incl144_ne_zero hs0
    rw [map_mul, map_inv₀, L145_algebraMap, L145_algebraMap, mem_D144₁, AddValuation.map_mul,
      v144_inv_eq_zero hincls (v144_incl_eq_zero_of_notMem_M144 hs), add_zero]
    exact v144_incl_nonneg a
  · intro h
    obtain ⟨n, b, hb⟩ := exists_pow_y_mul_mem h
    have hyn : y_R144 prm ^ n ∈ (M144 prm).primeCompl := Submonoid.pow_mem _ y_R144_notMem_M144 n
    have hyn0 : (y_R144 prm : R_144 prm) ^ n ≠ 0 := pow_ne_zero n y_R144_ne_zero
    have hmap0 : algebraMap (R_144 prm) (Q145 prm) (y_R144 prm ^ n) ≠ 0 := by
      intro hcon
      exact hyn0 (IsFractionRing.injective (R_144 prm) (Q145 prm) (by simpa using hcon))
    have heq : q * algebraMap (R_144 prm) (Q145 prm) (y_R144 prm ^ n) = algebraMap (R_144 prm)
        (Q145 prm) b := by
      apply L145_injective
      rw [map_mul, L145_algebraMap, L145_algebraMap]
      exact hb
    refine mem_Sloc145.mpr ⟨b, y_R144 prm ^ n, hyn, ?_⟩
    field_simp
    exact heq

/-! ## `L145` is bijective: `F144 = Frac(R_144)` -/

theorem L145_surjective : Function.Surjective (L145 prm) := by
  intro g
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, map_zero _⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-g.order)
  obtain ⟨m, hm⟩ := exists_nat_ge (-((phi144 prm).symm g).order)
  set s : R_144 prm := x_R144 prm ^ n * y_R144 prm ^ m with hs
  have hxn : (x_R144 prm : R_144 prm) ^ n ≠ 0 := pow_ne_zero n x_R144_ne_zero
  have hym : (y_R144 prm : R_144 prm) ^ m ≠ 0 := pow_ne_zero m y_R144_ne_zero
  have hsne : s ≠ 0 := mul_ne_zero hxn hym
  have hord1s : ord1 s = (n : ℚ) := by
    rw [hs, ord1_mul hxn hym, ord1_pow x_R144_ne_zero, ord1_pow y_R144_ne_zero,
      ord1_x_R144, ord1_y_R144]
    ring
  have hord2s : ord2 s = (m : ℚ) := by
    rw [hs, ord2_mul hxn hym, ord2_pow x_R144_ne_zero, ord2_pow y_R144_ne_zero,
      ord2_x_R144, ord2_y_R144]
    ring
  have hsf : (phi144 prm).symm g ≠ 0 := by simpa using hg
  have hprod : g * incl144 prm s ≠ 0 := mul_ne_zero hg (incl144_ne_zero hsne)
  have h1 : 0 ≤ (g * incl144 prm s).order := by
    rw [HahnSeries.order_mul hg (incl144_ne_zero hsne)]
    have hz0 : (incl144 prm s).order = (n : ℚ) := hord1s
    rw [hz0]
    linarith
  have h2 : 0 ≤ ((phi144 prm).symm (g * incl144 prm s)).order := by
    rw [map_mul, HahnSeries.order_mul hsf (symm_incl144_ne_zero hsne)]
    have hz0 : ((phi144 prm).symm (incl144 prm s)).order = (m : ℚ) := hord2s
    rw [hz0]
    linarith
  have hmap0 : algebraMap (R_144 prm) (Q145 prm) s ≠ 0 := by
    intro hcon
    exact hsne (IsFractionRing.injective (R_144 prm) (Q145 prm) (by simpa using hcon))
  refine ⟨algebraMap (R_144 prm) (Q145 prm) ⟨g * incl144 prm s, mem_R_144_of_order hprod h1 h2⟩ *
    (algebraMap (R_144 prm) (Q145 prm) s)⁻¹, ?_⟩
  rw [map_mul, map_inv₀, L145_algebraMap, L145_algebraMap]
  have : incl144 prm (⟨g * incl144 prm s, mem_R_144_of_order hprod h1 h2⟩ : R_144 prm) = g *
      incl144 prm s := rfl
  rw [this]
  field_simp
  exact div_self (incl144_ne_zero hsne)

theorem L145_bijective : Function.Bijective (L145 prm) := ⟨L145_injective, L145_surjective⟩

/-- **`Q145 ≅ F144`**: the abstract fraction field of `R_144` is the Hahn field. -/
def equivF145 (prm : R_144.Param) : Q145 prm ≃+* F144 := RingEquiv.ofBijective (L145 prm)
    L145_bijective

@[simp] theorem equivF145_apply (q : Q145 prm) : equivF145 prm q = L145 prm q := rfl

end DartLean
