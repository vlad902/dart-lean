module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Compactness
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-! # The finitary van der Waerden theorem

Mathlib has the *infinitary* van der Waerden theorem, in the guise of
`Combinatorics.exists_mono_homothetic_copy` (`Mathlib/Combinatorics/HalesJewett.lean`): every
finite colouring of a commutative monoid admits a monochromatic homothetic copy of any prescribed
finite subset.  Taking the monoid to be `ℕ` and the subset to be `Finset.range k`, this says that
every finite colouring of `ℕ` has a monochromatic `k`-term arithmetic progression — but with no
control on where that progression lives.

That file's own `TODO` asks for the **finitary** version: a single bound `N`, depending only on the
number of colours and on `k`, such that *every* colouring already has a monochromatic `k`-term
progression inside `{0, …, N}`.  This file supplies it, by the standard compactness argument, using
Rado's selection lemma `Finset.rado_selection` (`Mathlib/Combinatorics/Compactness.lean`) as the
compactness input.

## Main results

* `DartLean.VanDerWaerden.exists_mono_ap` — the finitary van der Waerden theorem.
* `DartLean.VanDerWaerden.number` — the resulting van der Waerden number `W(κ, k)`, together with
  `DartLean.VanDerWaerden.number_spec`.
* `DartLean.VanDerWaerden.exists_mono_ap_three` and `DartLean.VanDerWaerden.number_spec_three` —
  the `k = 3` specialisation, spelled out with the three terms `b`, `b + a`, `b + 2 * a`.

The progression is always recorded as `b, b + a, …, b + (k-1) * a` with common difference `a > 0`,
and the bound is `b + (k - 1) * a ≤ N`, so *every* term `b + i * a` with `i < k` is `≤ N`.
-/

namespace DartLean.VanDerWaerden

variable {κ : Type*}

/-- **The finitary van der Waerden theorem.**  For every finite set of colours `κ` and every `k`
there is an `N` such that *every* colouring `c : ℕ → κ` has a monochromatic `k`-term arithmetic
progression `b, b + a, …, b + (k-1) * a` with positive common difference `a`, entirely contained in
`{0, …, N}`.

Note that the conclusion only constrains `c` on `{0, …, N}`, so this applies verbatim to a
colouring defined only on an initial segment (extend it arbitrarily). -/
theorem exists_mono_ap (κ : Type*) [Finite κ] (k : ℕ) :
    ∃ N : ℕ, ∀ c : ℕ → κ, ∃ a b : ℕ, 0 < a ∧ b + (k - 1) * a ≤ N ∧
      ∀ i < k, c (b + i * a) = c b := by
  classical
  -- The case `k = 0` is vacuous.
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun c => ⟨1, 0, Nat.one_pos, by simp, by simp⟩⟩
  by_contra hcon
  push Not at hcon
  -- `bad N` is a colouring with no monochromatic `k`-term progression inside `{0, …, N}`.
  choose bad hbad using hcon
  -- Rado's selection lemma stitches the `bad N` together into a single global colouring `χ`.
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun _ : ℕ => κ) fun s => bad (s.sup id)
  -- The infinitary van der Waerden theorem gives `χ` a monochromatic progression somewhere.
  obtain ⟨a, ha, b, c₀, hc₀⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range k) χ
  have hc₀' : ∀ i < k, χ (b + i * a) = c₀ := by
    intro i hi
    have := hc₀ i (Finset.mem_range.mpr hi)
    rwa [smul_eq_mul, Nat.mul_comm a i, Nat.add_comm (i * a) b] at this
  -- That progression lives in a finite set, on which `χ` agrees with one of the bad colourings.
  set s₀ : Finset ℕ := (Finset.range k).image fun i => b + i * a with hs₀
  have hmem : ∀ i < k, b + i * a ∈ s₀ := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  obtain ⟨t, hst, hagree⟩ := hχ s₀
  set N : ℕ := t.sup id with hN
  have hle : b + (k - 1) * a ≤ N :=
    Finset.le_sup (f := id) (hst (hmem (k - 1) (by omega)))
  -- But `bad N` has no such progression below `N`, a contradiction.
  obtain ⟨i, hi, hne⟩ := hbad N a b ha hle
  refine hne ?_
  rw [← hagree _ (hmem i hi), ← hagree _ (by simpa using hmem 0 hk), hc₀' i hi,
    ← hc₀' 0 hk]
  simp

/-- The van der Waerden number `W(κ, k)`: a bound `N` witnessing `exists_mono_ap`. -/
noncomputable def number (κ : Type*) [Finite κ] (k : ℕ) : ℕ :=
  (exists_mono_ap κ k).choose

/-- Defining property of `DartLean.VanDerWaerden.number`: every colouring `c : ℕ → κ` has a
monochromatic `k`-term arithmetic progression inside `{0, …, number κ k}`. -/
theorem number_spec (κ : Type*) [Finite κ] (k : ℕ) (c : ℕ → κ) :
    ∃ a b : ℕ, 0 < a ∧ b + (k - 1) * a ≤ number κ k ∧ ∀ i < k, c (b + i * a) = c b :=
  (exists_mono_ap κ k).choose_spec c

/-- The `k = 3` case of the finitary van der Waerden theorem: every finite colouring of
`{0, …, N}` contains a monochromatic three-term arithmetic progression `b`, `b + a`, `b + 2 * a`
with `a > 0`. -/
theorem exists_mono_ap_three (κ : Type*) [Finite κ] :
    ∃ N : ℕ, ∀ c : ℕ → κ, ∃ a b : ℕ, 0 < a ∧ b + 2 * a ≤ N ∧
      c (b + a) = c b ∧ c (b + 2 * a) = c b := by
  obtain ⟨N, hN⟩ := exists_mono_ap κ 3
  refine ⟨N, fun c => ?_⟩
  obtain ⟨a, b, ha, hle, h⟩ := hN c
  exact ⟨a, b, ha, by simpa using hle, by simpa using h 1 (by norm_num),
    by simpa using h 2 (by norm_num)⟩

/-- `DartLean.VanDerWaerden.number_spec` in the `k = 3` case, with the three terms spelled out. -/
theorem number_spec_three (κ : Type*) [Finite κ] (c : ℕ → κ) :
    ∃ a b : ℕ, 0 < a ∧ b + 2 * a ≤ number κ 3 ∧ c (b + a) = c b ∧ c (b + 2 * a) = c b := by
  obtain ⟨a, b, ha, hle, h⟩ := number_spec κ 3 c
  exact ⟨a, b, ha, by simpa using hle, by simpa using h 1 (by norm_num),
    by simpa using h 2 (by norm_num)⟩

end DartLean.VanDerWaerden
