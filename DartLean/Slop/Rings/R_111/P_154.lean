module

public import DartLean.Slop.Rings.R_111.Def
public import DartLean.Slop.Idealization.TrivialExtensionOverInt
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

namespace DartLean

open SkewPowerSeries

/-! # `RING_000111` is a **uniserial domain on the left** (`PROP_000154`)

DaRT records `has_on_left = true` (cited to `CITE_000297` = Tuganbaev, *Semidistributive Modules
and Rings*, Example 9.10, p. 213) and `has_on_right = false`; the right-hand cell is `derived`
(Logic 414), so only the left one is proved here.

## The argument

`R = R_111 prm` is `A[[x; φ]]` with DaRT's rule `x·a = φ(a)·x` and coefficients written on the
left, i.e. the **opposite** of `S = R_111Op prm = SkewPowerSeries A φ`; so the left ideals of `R`
are the right ideals of `S`, and it suffices to compare the principal right ideals `aS`, `bS`
(`submodule_le_total_of_cyclic_comparable`).

Two features of `A = F[y]_{(y)}` and `φ` do all the work.

* **`A` is a valuation domain** (`R_111.dvd_total`): `A` is DaRT's ring of fractions
  `f/(1 + y g)`, i.e. `F[y]` localized at the polynomials with constant term `1`; every nonzero
  element is `(unit)·yⁿ` (`R_111.exists_unit_mul_y_pow`), because a nonzero polynomial is
  `yⁿ · g` with `g(0) ≠ 0`, and such a `g` is `g(0) · (1 + y h)` — a unit times a denominator.
* **every nonzero value of `φ` is a unit** (`R_111.isUnit_phi`): `φ` extends `α : F → F` by
  `φ(y) = t₀ ∈ F`, so `φ(A) ⊆ F`, and a nonzero constant is invertible in `A`.

Now divide `a` by `b` in `S`, with `b` of order `m`.  The `N`-th coefficient of the quotient is
obtained by dividing by `φ^N(b_m)`, so only the step `N = 0` is a real constraint — the rest
divide by units (`SkewPowerSeries.exists_mul_eq_right_of_dvd`).  Hence `a ∈ bS` as soon as
`ord a ≥ ord b` and `b_m ∣ a_m`, and the valuation property of `A` supplies exactly that in the
tie `ord a = ord b`.  Principal right ideals of `S` are therefore classified by the pair
`(ord f, v(f_ord))` ordered lexicographically: a chain. -/

namespace R_111

open R_111

variable (prm : R_111.Param.{u})

/-! ### `A` is a valuation domain -/

/-- `y ∈ A`. -/
noncomputable def yA : Aalg prm := algebraMap (Polynomial (F prm)) (Aalg prm) Polynomial.X

theorem isUnit_algebraMap_C {c : F prm} (hc : c ≠ 0) :
    IsUnit (algebraMap (Polynomial (F prm)) (Aalg prm) (Polynomial.C c)) := by
  refine IsUnit.of_mul_eq_one (algebraMap _ _ (Polynomial.C c⁻¹)) ?_
  rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, map_one]

theorem isUnit_algebraMap_of_mem_den {s : Polynomial (F prm)} (hs : s ∈ den prm) :
    IsUnit (algebraMap (Polynomial (F prm)) (Aalg prm) s) :=
  IsLocalization.map_units (Aalg prm) ⟨s, hs⟩

/-- A polynomial with nonzero constant term becomes a **unit** of `A`: it is `g(0)·(1 + y h)`. -/
theorem isUnit_algebraMap_of_coeff_zero_ne_zero {g : Polynomial (F prm)} (hg : g.coeff 0 ≠ 0) :
    IsUnit (algebraMap (Polynomial (F prm)) (Aalg prm) g) := by
  set c : F prm := g.coeff 0 with hc
  set h : Polynomial (F prm) := Polynomial.C c⁻¹ * g with hh
  have hh0 : h.coeff 0 = 1 := by
    rw [hh, Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ hg]
  have hden : h ∈ den prm := by
    obtain ⟨k, hk⟩ : Polynomial.X ∣ (h - 1) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hh0, AddMonoidAlgebra.coeff_one_zero, sub_self]
    exact ⟨k, by rw [← hk]; ring⟩
  have hgh : g = Polynomial.C c * h := by
    rw [hh, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hg, Polynomial.C_1, one_mul]
  rw [hgh, map_mul]
  exact (isUnit_algebraMap_C prm hg).mul (isUnit_algebraMap_of_mem_den prm hden)

/-- Every nonzero polynomial is, in `A`, a **unit times a power of `y`**. -/
theorem exists_unit_mul_y_pow_of_polynomial {f : Polynomial (F prm)} (hf : f ≠ 0) :
    ∃ (n : ℕ) (u : Aalg prm), IsUnit u ∧
      algebraMap (Polynomial (F prm)) (Aalg prm) f = u * yA prm ^ n := by
  classical
  set n : ℕ := f.rootMultiplicity 0 with hn
  obtain ⟨g, hg⟩ : (Polynomial.X : Polynomial (F prm)) ^ n ∣ f := by
    have h := Polynomial.pow_rootMultiplicity_dvd f 0
    rwa [Polynomial.C_0, sub_zero] at h
  have hg0 : g.coeff 0 ≠ 0 := by
    have h := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero (p := f) 0 hf
    have hgeq : f /ₘ (Polynomial.X - Polynomial.C 0) ^ n = g := by
      rw [Polynomial.C_0, sub_zero, hg]
      exact Polynomial.mul_divByMonic_cancel_left g (Polynomial.monic_X_pow n)
    rw [hgeq] at h
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨n, algebraMap _ _ g, isUnit_algebraMap_of_coeff_zero_ne_zero prm hg0, ?_⟩
  rw [hg, map_mul, map_pow, yA, mul_comm]

/-- Every nonzero element of `A` is a **unit times a power of `y`**. -/
theorem exists_unit_mul_y_pow {a : Aalg prm} (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : Aalg prm), IsUnit u ∧ a = u * yA prm ^ n := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (den prm) a
  have hf : f ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  obtain ⟨n, u, hu, hfeq⟩ := exists_unit_mul_y_pow_of_polynomial prm hf
  obtain ⟨w, hw⟩ := (isUnit_algebraMap_of_mem_den prm s.property).exists_right_inv
  refine ⟨n, u * w, hu.mul (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hw)), ?_⟩
  have hspec : IsLocalization.mk' (Aalg prm) f s
      * algebraMap (Polynomial (F prm)) (Aalg prm) (s : Polynomial (F prm))
      = algebraMap _ _ f := IsLocalization.mk'_spec _ _ _
  calc IsLocalization.mk' (Aalg prm) f s
      = IsLocalization.mk' (Aalg prm) f s
        * (algebraMap (Polynomial (F prm)) (Aalg prm) (s : Polynomial (F prm)) * w) := by
          rw [hw, mul_one]
    _ = (u * yA prm ^ n) * w := by rw [← mul_assoc, hspec, hfeq]
    _ = u * w * yA prm ^ n := by ring

/-- **`A` is a valuation domain**: divisibility is total. -/
theorem dvd_total (a b : Aalg prm) : a ∣ b ∨ b ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inr (dvd_zero b)
  rcases eq_or_ne b 0 with rfl | hb
  · exact Or.inl (dvd_zero a)
  obtain ⟨n, u, hu, hau⟩ := exists_unit_mul_y_pow prm ha
  obtain ⟨m, v, hv, hbv⟩ := exists_unit_mul_y_pow prm hb
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  obtain ⟨v', hv'⟩ := hv.exists_right_inv
  rcases le_total n m with hnm | hmn
  · refine Or.inl ⟨v * yA prm ^ (m - n) * u', ?_⟩
    have hsplit : yA prm ^ m = yA prm ^ (m - n) * yA prm ^ n := by
      rw [← pow_add]
      congr 1
      omega
    calc b = v * (yA prm ^ (m - n) * yA prm ^ n) := by rw [hbv, hsplit]
      _ = (v * yA prm ^ (m - n) * u') * (u * yA prm ^ n) := by
          rw [show (v * yA prm ^ (m - n) * u') * (u * yA prm ^ n)
            = v * yA prm ^ (m - n) * (u' * u) * yA prm ^ n by ring, mul_comm u' u, hu', mul_one]
          ring
      _ = (v * yA prm ^ (m - n) * u') * a := by rw [hau]
      _ = a * (v * yA prm ^ (m - n) * u') := by ring
  · refine Or.inr ⟨u * yA prm ^ (n - m) * v', ?_⟩
    have hsplit : yA prm ^ n = yA prm ^ (n - m) * yA prm ^ m := by
      rw [← pow_add]
      congr 1
      omega
    calc a = u * (yA prm ^ (n - m) * yA prm ^ m) := by rw [hau, hsplit]
      _ = (u * yA prm ^ (n - m) * v') * (v * yA prm ^ m) := by
          rw [show (u * yA prm ^ (n - m) * v') * (v * yA prm ^ m)
            = u * yA prm ^ (n - m) * (v' * v) * yA prm ^ m by ring, mul_comm v' v, hv', mul_one]
          ring
      _ = (u * yA prm ^ (n - m) * v') * b := by rw [hbv]
      _ = b * (u * yA prm ^ (n - m) * v') := by ring

/-! ### Every nonzero value of `φ` is a unit -/

/-- `φ(A) ⊆ F`: the image of `φ` consists of **constants**, since `φ` extends `α : F → F` and
sends `y` to `t₀ ∈ F`. -/
theorem exists_phi_eq_Cmap (a : Aalg prm) :
    ∃ c : F prm, ((φ prm a : Aalg prm) : RatFunc (F prm)) = Cmap prm c := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (den prm) a
  refine ⟨ψ prm f * (ψ prm (s : Polynomial (F prm)))⁻¹, ?_⟩
  rw [φ_val, φ₀_mk', map_mul, map_inv₀]

/-- **Every nonzero value of `φ` is a unit of `A`.** -/
theorem isUnit_phi {a : Aalg prm} (ha : a ≠ 0) : IsUnit (φ prm a) := by
  obtain ⟨c, hc⟩ := exists_phi_eq_Cmap prm a
  have hφa : φ prm a ≠ 0 := fun h => ha (φ_injective prm (by rw [h, map_zero]))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hφa (Subtype.ext (by rw [hc, map_zero]; rfl))
  refine IsUnit.of_mul_eq_one ⟨Cmap prm c⁻¹, Cmap_mem_Aalg prm c⁻¹⟩ (Subtype.ext ?_)
  change ((φ prm a : Aalg prm) : RatFunc (F prm)) * Cmap prm c⁻¹ = 1
  rw [hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]

/-! ### Right division in `S = SkewPowerSeries A φ` -/

theorem iterate_phi_ne_zero {a : Aalg prm} (ha : a ≠ 0) (N : ℕ) :
    (⇑(φ prm))^[N] a ≠ 0 := by
  induction N with
  | zero => simpa using ha
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (φ_injective prm (by rw [h, map_zero]))

/-- **Right division in `S`**: if `b` has order `m` and `b_m` divides `a_m`, then `a ∈ b·S`. -/
theorem exists_mul_right {a b : R_111Op prm} {m : ℕ} (hbm : b.coeff m ≠ 0)
    (hblt : ∀ q < m, b.coeff q = 0) (halt : ∀ q < m, a.coeff q = 0)
    (hdvd : b.coeff m ∣ a.coeff m) :
    ∃ c : R_111Op prm, b * c = a := by
  classical
  obtain ⟨c₀, hc₀⟩ := hdvd
  refine SkewPowerSeries.exists_mul_eq_right_of_dvd a b m
    (fun N => (((isUnit_phi prm (iterate_phi_ne_zero prm hbm N)).unit)⁻¹ : (Aalg prm)ˣ).val) c₀
    (fun N => ?_) hc₀.symm hblt halt
  rw [Function.iterate_succ_apply']
  exact IsUnit.mul_val_inv (isUnit_phi prm (iterate_phi_ne_zero prm hbm N))

/-- **Principal right ideals of `S` form a chain.** -/
theorem right_comparable (a b : R_111Op prm) :
    (∃ c : R_111Op prm, b * c = a) ∨ (∃ c : R_111Op prm, a * c = b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Or.inr ⟨0, by rw [mul_zero]⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl ⟨0, by rw [mul_zero]⟩
  obtain ⟨n, hn, hnlt⟩ := SkewPowerSeries.exists_ord ha
  obtain ⟨m, hm, hmlt⟩ := SkewPowerSeries.exists_ord hb
  rcases lt_trichotomy n m with h | h | h
  · exact Or.inr (exists_mul_right prm hn hnlt (fun q hq => hmlt q (by omega))
      (by rw [hmlt n h]; exact dvd_zero _))
  · subst h
    rcases dvd_total prm (b.coeff n) (a.coeff n) with hdvd | hdvd
    · exact Or.inl (exists_mul_right prm hm hmlt hnlt hdvd)
    · exact Or.inr (exists_mul_right prm hn hnlt hmlt hdvd)
  · exact Or.inl (exists_mul_right prm hm hmlt (fun q hq => hnlt q (by omega))
      (by rw [hnlt m h]; exact dvd_zero _))

end R_111

/-- `RING_000111` is a **uniserial domain on the left** (`PROP_000154`, `has_on_left = true`). -/
@[dart_ring_property]
theorem P_154_left_R_111 (prm : R_111.Param.{u}) : P_154.left (R_111 prm) := by
  refine ⟨inferInstance, fun I J => submodule_le_total_of_cyclic_comparable ?_ I J⟩
  intro x y
  rcases R_111.right_comparable prm (MulOpposite.unop (α := R_111Op prm) x)
      (MulOpposite.unop (α := R_111Op prm) y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inr ⟨MulOpposite.op c, MulOpposite.unop_injective hc⟩
  · exact Or.inl ⟨MulOpposite.op c, MulOpposite.unop_injective hc⟩

end DartLean
