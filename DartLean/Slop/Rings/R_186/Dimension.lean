module

public import DartLean.Slop.Rings.R_186.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import TauCeti.RingTheory.Nagata

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `ringKrullDim R_186 = 3`

DART has no recorded `krull_dim` for `RING_000186`; this is new work.

`R_186 = (1 + I)⁻¹ℚ[a, b, c]`, `I = (a² - a + bc)`.  The primes of the localization correspond
(`IsLocalization.primeSpectrumOrderIso`) exactly to the primes of `ℚ[a, b, c]` disjoint from
`1 + I`, and any ideal `p ⊇ I` with `p ≠ ⊤` is automatically disjoint from `1 + I`: for
`x ∈ 1 + I`, `x - 1 ∈ I ⊆ p`, so `x ∈ p` would force `1 = x - (x - 1) ∈ p`, i.e. `p = ⊤`.

* **`≥ 3`**: the chain `0 ⊂ ker ρ₁ ⊂ ker ρ₂ ⊂ ker ev` of primes of `ℚ[a, b, c]`, where
  `ρ₁, ρ₂ : ℚ[a,b,c] →ₐ[ℚ] ℚ[a,b,c]` successively kill `a`, then `a, b`, and `ev` (from `Def.lean`)
  kills `a, b, c`.  Each kernel is prime because its target is the domain `ℚ[a, b, c]` itself
  (`RingHom.ker_isPrime`), the containments hold because `ρ₂ ∘ ρ₁ = ρ₂` and `ev ∘ ρ₂ = ev` (each
  later map already kills what the earlier one kills), and the containments are strict because
  `X 1 ∈ ker ρ₂ \ ker ρ₁` and `X 2 ∈ ker ev \ ker ρ₂`.  Since `ker ev ⊇ I` (`R_186.Core.I_le_ker`), the
  whole chain is disjoint from `1 + I`, giving a chain of length `3` in `Spec R_186`.
* **`≤ 3`**: `ringKrullDim ℚ[a,b,c] = 3` (`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`,
  a field has Krull dimension `0`), and the localization order-embeds `Spec R_186` into
  `Spec ℚ[a,b,c]`, so `ringKrullDim` cannot increase. -/

namespace R_186.Core

/-- Kill `X 0` (`a`), keep `X 1, X 2` (`b, c`) as themselves. -/
noncomputable def ρ1 : Base →ₐ[ℚ] Base :=
  aeval (fun i => if i = 0 then 0 else X i)

/-- Kill `X 0, X 1` (`a, b`), keep `X 2` (`c`). -/
noncomputable def ρ2 : Base →ₐ[ℚ] Base :=
  aeval (fun i => if i = 0 ∨ i = 1 then 0 else X i)

theorem ρ1_X0 : ρ1 (X 0) = 0 := by simp [ρ1]
theorem ρ1_X1 : ρ1 (X 1) = X 1 := by simp [ρ1]
theorem ρ1_X2 : ρ1 (X 2) = X 2 := by simp [ρ1]

theorem ρ2_X0 : ρ2 (X 0) = 0 := by simp [ρ2]
theorem ρ2_X1 : ρ2 (X 1) = 0 := by simp [ρ2]
theorem ρ2_X2 : ρ2 (X 2) = X 2 := by simp [ρ2]

theorem ev_X0 : ev (X 0) = 0 := by simp [ev]
theorem ev_X1 : ev (X 1) = 0 := by simp [ev]
theorem ev_X2 : ev (X 2) = 0 := by simp [ev]

/-- `p1 = ker ρ1` (contains `a`). -/
noncomputable def p1 : Ideal Base := RingHom.ker (ρ1 : Base →+* Base)

/-- `p2 = ker ρ2` (contains `a, b`). -/
noncomputable def p2 : Ideal Base := RingHom.ker (ρ2 : Base →+* Base)

/-- `p3 = ker ev` (contains `a, b, c`), the top of the chain. -/
noncomputable def p3 : Ideal Base := RingHom.ker ev

/-- Each kernel is prime: its target is the domain `Base` itself. -/
instance p1_isPrime : p1.IsPrime := RingHom.ker_isPrime (ρ1 : Base →+* Base)

instance p2_isPrime : p2.IsPrime := RingHom.ker_isPrime (ρ2 : Base →+* Base)

instance p3_isPrime : p3.IsPrime := RingHom.ker_isPrime ev

theorem p1_le_p2 : p1 ≤ p2 := by
  have key : ρ2.comp ρ1 = ρ2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ρ1_X0, ρ1_X1, ρ1_X2, ρ2_X0, ρ2_X1, ρ2_X2, AlgHom.comp_apply]
  intro x hx
  have hx0 : ρ1 x = 0 := RingHom.mem_ker.mp hx
  have heq : ρ2 (ρ1 x) = ρ2 x := AlgHom.congr_fun key x
  rw [hx0] at heq
  exact RingHom.mem_ker.mpr (by simpa using heq.symm)

theorem p2_le_p3 : p2 ≤ p3 := by
  have key : ev.comp (ρ2 : Base →+* Base) = ev := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ev, ρ2]
    · intro i
      fin_cases i <;> simp [ρ2_X0, ρ2_X1, ρ2_X2, ev_X0, ev_X1, ev_X2]
  intro x hx
  have hx0 : ρ2 x = 0 := RingHom.mem_ker.mp hx
  have heq : ev (ρ2 x) = ev x := RingHom.congr_fun key x
  rw [hx0] at heq
  exact RingHom.mem_ker.mpr (by simpa using heq.symm)

theorem p1_ne_bot : p1 ≠ ⊥ := by
  intro h
  have hx : (X 0 : Base) ∈ p1 := RingHom.mem_ker.mpr ρ1_X0
  rw [h] at hx
  exact X_ne_zero (0 : Fin 3) (Ideal.mem_bot.mp hx)

theorem p1_lt_p2 : p1 < p2 := by
  refine lt_of_le_of_ne p1_le_p2 fun h => ?_
  have hx : (X 1 : Base) ∈ p2 := RingHom.mem_ker.mpr ρ2_X1
  rw [← h] at hx
  have hc : ρ1 (X 1) = 0 := RingHom.mem_ker.mp hx
  rw [ρ1_X1] at hc
  exact X_ne_zero (1 : Fin 3) hc

theorem p2_lt_p3 : p2 < p3 := by
  refine lt_of_le_of_ne p2_le_p3 fun h => ?_
  have hx : (X 2 : Base) ∈ p3 := RingHom.mem_ker.mpr ev_X2
  rw [← h] at hx
  have hc : ρ2 (X 2) = 0 := RingHom.mem_ker.mp hx
  rw [ρ2_X2] at hc
  exact X_ne_zero (2 : Fin 3) hc

/-- Any ideal `p ⊇ I` other than `⊤` is disjoint from `1 + I`: for `x ∈ 1 + I`, `x - 1 ∈ I ⊆ p`,
so `x ∈ p` would give `1 = x - (x - 1) ∈ p`. -/
theorem disjoint_S_of_I_le {p : Ideal Base} (hp : I ≤ p) (hp' : p ≠ ⊤) :
    Disjoint (S : Set Base) (p : Set Base) := by
  rw [Set.disjoint_left]
  intro x hxS hxp
  have h1 : x - 1 ∈ I := mem_S_iff.mp hxS
  have h2 : x - 1 ∈ p := hp h1
  have h3 : (1 : Base) ∈ p := by
    have h4 := p.sub_mem hxp h2
    simpa using h4
  exact hp' (Ideal.eq_top_iff_one p |>.mpr h3)

theorem disjoint_p3 : Disjoint (S : Set Base) (p3 : Set Base) :=
  disjoint_S_of_I_le I_le_ker p3_isPrime.ne_top

theorem disjoint_p2 : Disjoint (S : Set Base) (p2 : Set Base) :=
  disjoint_p3.mono_right (SetLike.coe_subset_coe.mpr p2_le_p3)

theorem disjoint_p1 : Disjoint (S : Set Base) (p1 : Set Base) :=
  disjoint_p2.mono_right (SetLike.coe_subset_coe.mpr p1_le_p2)

theorem disjoint_bot : Disjoint (S : Set Base) ((⊥ : Ideal Base) : Set Base) :=
  disjoint_p1.mono_right (SetLike.coe_subset_coe.mpr bot_le)

/-- The chain `0 ⊂ p1 ⊂ p2 ⊂ p3` of primes of `Base`, disjoint from `S`, transported through
`IsLocalization.primeSpectrumOrderIso` into `PrimeSpectrum R_186`. -/
noncomputable def q0 : PrimeSpectrum R_186 :=
  (IsLocalization.primeSpectrumOrderIso S R_186).symm ⟨⟨⊥, Ideal.isPrime_bot⟩, disjoint_bot⟩

noncomputable def q1 : PrimeSpectrum R_186 :=
  (IsLocalization.primeSpectrumOrderIso S R_186).symm ⟨⟨p1, p1_isPrime⟩, disjoint_p1⟩

noncomputable def q2 : PrimeSpectrum R_186 :=
  (IsLocalization.primeSpectrumOrderIso S R_186).symm ⟨⟨p2, p2_isPrime⟩, disjoint_p2⟩

noncomputable def q3 : PrimeSpectrum R_186 :=
  (IsLocalization.primeSpectrumOrderIso S R_186).symm ⟨⟨p3, p3_isPrime⟩, disjoint_p3⟩

theorem q0_lt_q1 : q0 < q1 := (OrderIso.lt_iff_lt _).mpr (bot_lt_iff_ne_bot.mpr p1_ne_bot)

theorem q1_lt_q2 : q1 < q2 := (OrderIso.lt_iff_lt _).mpr p1_lt_p2

theorem q2_lt_q3 : q2 < q3 := (OrderIso.lt_iff_lt _).mpr p2_lt_p3

/-- **Lower bound**: the chain `q0 < q1 < q2 < q3` in `Spec R_186` gives `ringKrullDim R_186 ≥ 3`. -/
theorem three_le_ringKrullDim : 3 ≤ ringKrullDim R_186 := by
  let s : LTSeries (PrimeSpectrum R_186) :=
    { length := 3
      toFun := ![q0, q1, q2, q3]
      step := by
        intro i
        fin_cases i
        · exact q0_lt_q1
        · exact q1_lt_q2
        · exact q2_lt_q3 }
  have := Order.LTSeries.length_le_krullDim s
  simpa [ringKrullDim, s] using this

/-- `ℚ[a, b, c]` has Krull dimension `3`: a polynomial ring in `3` variables over a field. -/
theorem ringKrullDim_base : ringKrullDim Base = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field ℚ]
  simp

/-- **Upper bound**: localization order-embeds `Spec R_186` into `Spec ℚ[a,b,c]`, so
`ringKrullDim` cannot increase. -/
theorem ringKrullDim_le_base : ringKrullDim R_186 ≤ ringKrullDim Base := by
  apply Order.krullDim_le_of_strictMono
    (Subtype.val ∘ (IsLocalization.primeSpectrumOrderIso S R_186))
  intro a b hab
  exact Subtype.coe_lt_coe.mpr ((OrderIso.lt_iff_lt _).mpr hab)

end R_186.Core

/-- `RING_000186`'s Krull dimension: `3`.  DART does not record a `krull_dim` for this ring; this
is new work (see the module docstring for the argument). -/
@[dart_ring_fact]
theorem R_186_krullDim_eq : ringClassicalKrullDim R_186 = 3 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (le_antisymm (R_186.Core.ringKrullDim_base ▸ R_186.Core.ringKrullDim_le_base) R_186.Core.three_le_ringKrullDim)

end DartLean
