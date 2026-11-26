module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.WithBot

@[expose] public section

/-! # The aleph index of a cardinal

`alephIndexENat c : ℕ∞` is the least `n : ℕ` with `c ≤ ℵ_ n`, and `⊤` if there is none (i.e. if
`ℵ_ω ≤ c`).  It is the `n` in the cardinal bounds on homological dimension of B. L. Osofsky,
*Upper bounds on homological dimensions*, Nagoya Math. J. **32** (1968) 315–322 (a ring of
cardinality `ℵ_n` has `gl.dim ≤ w.gl.dim + n + 1`) and *Homological dimension and cardinality*,
Trans. Amer. Math. Soc. **151** (1970) 641–649.

* `alephIndexENat_le_iff`: `alephIndexENat c ≤ n ↔ c ≤ ℵ_ n`;
* `alephIndexENat_aleph`: `alephIndexENat (ℵ_ n) = n`;
* `alephIndexENat_eq_top_iff`: `alephIndexENat c = ⊤ ↔ ℵ_ ω ≤ c`;
* `eq_aleph_alephIndexENat`: an infinite cardinal of finite index `n` is `ℵ_ n`;
* `one_le_alephIndexENat_continuum`: `1 ≤ alephIndexENat 𝔠`;
* `mk_Iic_le_aleph`: every initial segment of the well-order `(ℵ_ (n + 1)).ord.ToType` has
  cardinality `≤ ℵ_ n` — this is the index type along which an `ℵ_ (n + 1)`-generated module is
  filtered;
* `coe_alephIndexENat_add`: casting glue for statements of the form
  `globalDimension R = ((alephIndexENat κ + k : ℕ∞) : WithBot ℕ∞)`.
-/

universe u

open Cardinal

namespace DartLean

/-- The least `n : ℕ` with `c ≤ ℵ_ n`, or `⊤` if `ℵ_ω ≤ c`. -/
noncomputable def alephIndexENat (c : Cardinal.{u}) : ℕ∞ :=
  open Classical in
  if h : ∃ n : ℕ, c ≤ ℵ_ n then (Nat.find h : ℕ∞) else ⊤

theorem aleph_natCast_le_aleph_natCast {m n : ℕ} : ℵ_ (m : Ordinal.{u}) ≤ ℵ_ (n : Ordinal) ↔ m ≤ n := by
  rw [aleph_le_aleph]; exact_mod_cast Iff.rfl

theorem aleph_natCast_lt_aleph_natCast {m n : ℕ} : ℵ_ (m : Ordinal.{u}) < ℵ_ (n : Ordinal) ↔ m < n := by
  rw [aleph_lt_aleph]; exact_mod_cast Iff.rfl

/-- **`alephIndexENat c ≤ n ↔ c ≤ ℵ_ n`.** -/
theorem alephIndexENat_le_iff {c : Cardinal.{u}} (n : ℕ) :
    alephIndexENat c ≤ n ↔ c ≤ ℵ_ n := by
  classical
  unfold alephIndexENat
  split_ifs with h
  · rw [Nat.cast_le, Nat.find_le_iff]
    constructor
    · rintro ⟨m, hm, hcm⟩
      exact hcm.trans (aleph_natCast_le_aleph_natCast.mpr hm)
    · exact fun hc ↦ ⟨n, le_rfl, hc⟩
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    exact fun hc ↦ h ⟨n, hc⟩

theorem le_aleph_alephIndexENat {c : Cardinal.{u}} (h : alephIndexENat c ≠ ⊤) :
    c ≤ ℵ_ (alephIndexENat c).toNat :=
  (alephIndexENat_le_iff _).mp (ENat.natCast_toNat h).ge

theorem alephIndexENat_mono {c d : Cardinal.{u}} (h : c ≤ d) :
    alephIndexENat c ≤ alephIndexENat d := by
  rcases eq_or_ne (alephIndexENat d) ⊤ with hd | hd
  · rw [hd]; exact le_top
  · rw [← ENat.natCast_toNat hd, alephIndexENat_le_iff]
    exact h.trans (le_aleph_alephIndexENat hd)

/-- `ℵ_ n ≤ c` forces `n ≤ alephIndexENat c`. -/
theorem le_alephIndexENat_of_aleph_le {c : Cardinal.{u}} {n : ℕ} (h : ℵ_ n ≤ c) :
    (n : ℕ∞) ≤ alephIndexENat c := by
  by_contra hlt
  push Not at hlt
  have hne : alephIndexENat c ≠ ⊤ := hlt.ne_top
  have hm : (alephIndexENat c).toNat < n := by
    rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hne]; exact hlt
  exact absurd (h.trans (le_aleph_alephIndexENat hne))
    (not_le.mpr (aleph_natCast_lt_aleph_natCast.mpr hm))

@[simp]
theorem alephIndexENat_aleph (n : ℕ) : alephIndexENat (ℵ_ (n : Ordinal.{u})) = n :=
  le_antisymm ((alephIndexENat_le_iff n).mpr le_rfl) (le_alephIndexENat_of_aleph_le le_rfl)

theorem alephIndexENat_eq_zero_of_le_aleph0 {c : Cardinal.{u}} (h : c ≤ ℵ₀) :
    alephIndexENat c = 0 := by
  have : alephIndexENat c ≤ ((0 : ℕ) : ℕ∞) := (alephIndexENat_le_iff 0).mpr (by simpa using h)
  simpa using this

theorem alephIndexENat_eq_top_iff_forall {c : Cardinal.{u}} :
    alephIndexENat c = ⊤ ↔ ∀ n : ℕ, ℵ_ (n : Ordinal) < c := by
  constructor
  · intro h n
    by_contra hle
    push Not at hle
    have := (alephIndexENat_le_iff n).mpr hle
    rw [h] at this
    exact ENat.natCast_ne_top n (top_le_iff.mp this)
  · intro h
    by_contra hne
    exact absurd (le_aleph_alephIndexENat hne) (not_le.mpr (h _))

theorem aleph_omega0_eq_iSup : ℵ_ Ordinal.omega0.{u} = ⨆ n : ℕ, ℵ_ (n : Ordinal.{u}) := by
  rw [aleph_limit Ordinal.isSuccLimit_omega0]
  apply le_antisymm
  · refine ciSup_le' fun a ↦ ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp a.property
    rw [hn]
    exact le_ciSup Cardinal.bddAbove_of_small n
  · refine ciSup_le' fun n ↦ ?_
    exact le_ciSup (f := fun a : Set.Iio Ordinal.omega0 ↦ ℵ_ (a : Ordinal))
      Cardinal.bddAbove_of_small ⟨n, Ordinal.natCast_lt_omega0 n⟩

/-- **`alephIndexENat c = ⊤ ↔ ℵ_ω ≤ c`.** -/
theorem alephIndexENat_eq_top_iff {c : Cardinal.{u}} :
    alephIndexENat c = ⊤ ↔ ℵ_ Ordinal.omega0 ≤ c := by
  rw [alephIndexENat_eq_top_iff_forall]
  constructor
  · intro h
    rw [aleph_omega0_eq_iSup]
    exact ciSup_le' fun n ↦ (h n).le
  · intro h n
    exact (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)).trans_le h

/-- **An infinite cardinal of finite aleph index `n` is `ℵ_ n`** (every infinite cardinal below
`ℵ_ω` is some `ℵ_ n`). -/
theorem eq_aleph_alephIndexENat {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (h : alephIndexENat c ≠ ⊤) :
    c = ℵ_ (alephIndexENat c).toNat := by
  obtain ⟨o, rfl⟩ := mem_range_aleph_iff.mpr hc
  have hle := le_aleph_alephIndexENat h
  rw [aleph_le_aleph] at hle
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hle.trans_lt (Ordinal.natCast_lt_omega0 _))
  subst hk
  rw [alephIndexENat_aleph, ENat.toNat_natCast]

/-- The dichotomy for an infinite cardinal: either `c = ℵ_ n` with `n = alephIndexENat c` finite,
or `alephIndexENat c = ⊤` and `ℵ_ω ≤ c`. -/
theorem eq_aleph_or_aleph_omega0_le {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    (alephIndexENat c ≠ ⊤ ∧ c = ℵ_ (alephIndexENat c).toNat) ∨
      (alephIndexENat c = ⊤ ∧ ℵ_ Ordinal.omega0 ≤ c) := by
  by_cases h : alephIndexENat c = ⊤
  · exact Or.inr ⟨h, alephIndexENat_eq_top_iff.mp h⟩
  · exact Or.inl ⟨h, eq_aleph_alephIndexENat hc h⟩

/-- `1 ≤ alephIndexENat 𝔠`. -/
theorem one_le_alephIndexENat_continuum : 1 ≤ alephIndexENat 𝔠 := by
  have := le_alephIndexENat_of_aleph_le (c := 𝔠) (n := 1) (by simpa using aleph_one_le_continuum)
  simpa using this

theorem alephIndexENat_continuum_ne_zero : alephIndexENat 𝔠 ≠ 0 := by
  have := one_le_alephIndexENat_continuum
  intro h; rw [h] at this; exact absurd this (by decide)

/-! ### The index well-order of an `ℵ_ (n + 1)`-generated module -/

/-- Every initial segment of `(ℵ_ (n + 1)).ord.ToType` has cardinality `≤ ℵ_ n`. -/
theorem mk_Iic_le_aleph (n : ℕ) (j : (ℵ_ ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) :
    #(Set.Iic j) ≤ ℵ_ (n : Ordinal.{u}) := by
  have hlt : #(Set.Iio j) < ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) := by
    have := mk_Iio_lt j (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at this
  have hs : ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) = Order.succ (ℵ_ (n : Ordinal.{u})) := by
    rw [Nat.cast_succ, succ_aleph]
  replace hlt := Order.lt_succ_iff.mp (hlt.trans_eq hs)
  rw [← Set.Iio_union_right]
  refine (mk_union_le _ _).trans ?_
  rw [mk_singleton]
  exact add_le_of_le (aleph0_le_aleph _) hlt (one_le_aleph0.trans (aleph0_le_aleph _))

theorem mk_Iio_le_aleph (n : ℕ) (j : (ℵ_ ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) :
    #(Set.Iio j) ≤ ℵ_ (n : Ordinal.{u}) :=
  (mk_le_mk_of_subset Set.Iio_subset_Iic_self).trans (mk_Iic_le_aleph n j)

/-! ### Casting glue -/

theorem coe_alephIndexENat_add {c : Cardinal.{u}} {n : ℕ} (h : alephIndexENat c = n) (k : ℕ) :
    (((alephIndexENat c + k : ℕ∞)) : WithBot ℕ∞) = ((n + k : ℕ) : WithBot ℕ∞) := by
  rw [h]; norm_cast

theorem coe_alephIndexENat_aleph_add (n k : ℕ) :
    (((alephIndexENat (ℵ_ (n : Ordinal.{u})) + k : ℕ∞)) : WithBot ℕ∞) =
      ((n + k : ℕ) : WithBot ℕ∞) :=
  coe_alephIndexENat_add (alephIndexENat_aleph n) k

end DartLean
