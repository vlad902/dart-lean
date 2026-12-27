module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

/-- `F₂((t))`, the field of formal Laurent series over `ZMod 2`.

This is deliberately spelled as `HahnSeries ℤ (ZMod 2)` rather than via the `LaurentSeries`
abbreviation/notation `ℚ_[2]`-style shortcut: merely *importing* `Mathlib.RingTheory.LaurentSeries`
(as opposed to the narrower `HahnSeries.Summable`/`HahnSeries.PowerSeries`) makes the `Field
(HahnSeries ℤ (ZMod 2))` instance unfindable by `infer_instance` in this checkout — some
transitively-imported file there registers a competing derivation of `PartialOrder ℤ` (distinct
from `Int`'s own direct instance) that isn't reducibly equal to the one used inside
`HahnSeries.instField`, i.e. a genuine instance diamond on `ℤ`'s order structure. `HahnSeries ℤ R`
*is* definitionally `LaurentSeries R` (an `abbrev`), so this is the same ring, just reached without
tripping the diamond. -/
@[implicit_reducible]
noncomputable def F₂t := HahnSeries ℤ (ZMod 2)

noncomputable instance : Field F₂t := by unfold F₂t; infer_instance

/-- `F₂((t))` embeds `ZMod 2` via `algebraMap`, which is injective (source is a field, target is
nontrivial), so it inherits `CharP _ 2`. -/
theorem F₂t_charP : CharP F₂t 2 := by
  dsimp [F₂t]
  exact charP_of_injective_algebraMap' (ZMod 2) 2

/-- `F₂((t))` has cardinality at least the continuum: formal power series `ZMod 2⟦X⟧` already
embed `ℕ → ZMod 2` (via `PowerSeries.mk`, injective by comparing coefficients), which has
cardinality `2 ^ ℵ₀ = 𝔠`; and power series embed the Laurent series `F₂((t))` via
`HahnSeries.ofPowerSeries` (injective). -/
theorem F₂t_card_ge : Cardinal.continuum ≤ Cardinal.mk F₂t := by
  dsimp [F₂t]
  have hinj : Function.Injective (PowerSeries.mk (R := ZMod 2)) := by
    intro f g h
    funext n
    have := congrArg (PowerSeries.coeff n) h
    simpa using this
  have h1 : Cardinal.mk (ℕ → ZMod 2) ≤ Cardinal.mk (PowerSeries (ZMod 2)) :=
    Cardinal.mk_le_of_injective hinj
  have h2 : Cardinal.mk (ℕ → ZMod 2) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow]; simp
  have h3 : Cardinal.mk (PowerSeries (ZMod 2)) ≤ Cardinal.mk (HahnSeries ℤ (ZMod 2)) :=
    Cardinal.mk_le_of_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ZMod 2))
  calc Cardinal.continuum = Cardinal.mk (ℕ → ZMod 2) := h2.symm
    _ ≤ Cardinal.mk (PowerSeries (ZMod 2)) := h1
    _ ≤ Cardinal.mk (HahnSeries ℤ (ZMod 2)) := h3

/-- `F₂((t))^alg`, an algebraic closure of `F₂((t))`.

DART's `RING_000178` is explicitly built over *the algebraic closure* of `𝔽₂((t))`, not over
`𝔽₂((t))` itself: see the expanded details of ring 178, "For concreteness, we take `n = 1`, `p = 2`
and `R` to be the algebraic closure of `𝔽₂((t))`". This matters — an algebraically closed field of
characteristic `p` is perfect, whereas `𝔽₂((t))` is the standard example of an imperfect field
(`t` has no square root), and perfectness of the base is exactly what makes `𝕎 R` a discrete
valuation ring and hence makes `R_178` a valuation ring / Artinian. -/
@[implicit_reducible]
noncomputable def F₂tbar := AlgebraicClosure F₂t

noncomputable instance : Field F₂tbar := by unfold F₂tbar; infer_instance

noncomputable instance : IsAlgClosed F₂tbar := by unfold F₂tbar; infer_instance

/-- `F₂((t))^alg` inherits `CharP _ 2` from `F₂((t))` along the (injective, as a ring hom out of a
field) structure map. Registered as an instance: everything downstream that needs the Witt-vector
machinery over this field needs `CharP F₂tbar 2` to be found by instance search — in particular
`IsAlgClosed.perfectRing`, which is what supplies `PerfectRing F₂tbar 2`. -/
instance F₂tbar_charP : CharP F₂tbar 2 := by
  have := F₂t_charP
  unfold F₂tbar
  exact charP_of_injective_algebraMap (algebraMap F₂t (AlgebraicClosure F₂t)).injective 2

/-- `F₂((t))^alg` has cardinality at least the continuum: it contains `F₂((t))`, which does
(`F₂t_card_ge`), via the injective structure map. -/
theorem F₂tbar_card_ge : Cardinal.continuum ≤ Cardinal.mk F₂tbar := by
  refine F₂t_card_ge.trans ?_
  change Cardinal.mk F₂t ≤ Cardinal.mk (AlgebraicClosure F₂t)
  exact Cardinal.mk_le_of_injective (algebraMap F₂t (AlgebraicClosure F₂t)).injective

/-- The 2-truncated Witt vectors over `F₂((t))^alg`, i.e. `𝕎(F₂((t))^alg) / 4`. -/
@[implicit_reducible]
noncomputable def R_178 := TruncatedWittVector 2 2 F₂tbar

noncomputable instance : CommRing R_178 := by unfold R_178 F₂tbar F₂t; infer_instance

theorem R_178_nontrivial : Nontrivial R_178 := by
  dsimp [R_178]
  refine ⟨(0 : TruncatedWittVector 2 2 F₂tbar), 1, fun h => ?_⟩
  have hc := congrArg (TruncatedWittVector.coeff (0 : Fin 2)) h
  rw [TruncatedWittVector.coeff_zero] at hc
  have h1 : (1 : TruncatedWittVector 2 2 F₂tbar).coeff (0 : Fin 2)
      = (1 : WittVector 2 F₂tbar).coeff 0 := by
    change (WittVector.truncateFun 2 (1 : WittVector 2 F₂tbar)).coeff (0 : Fin 2) = _
    rw [WittVector.coeff_truncateFun, Fin.val_zero]
  rw [h1, WittVector.one_coeff_zero] at hc
  exact zero_ne_one hc

instance : Nontrivial R_178 := R_178_nontrivial

/-- `R_178` is local: `WittVector 2 F₂tbar` is local (a Witt vector is a unit iff its 0th coefficient
is, by `WittVector.isUnit_of_coeff_zero_ne_zero`/`constantCoeff` being a ring hom — this needs only
`[Field F₂tbar] [CharP F₂tbar 2]`, not perfectness), and a surjective image of a local ring onto a
nontrivial ring is local (`IsLocalRing.of_surjective'`), applied to the truncation map. -/
theorem R_178_isLocalRing : IsLocalRing R_178 := by
  dsimp [R_178]
  have hCP : CharP F₂tbar 2 := F₂tbar_charP
  have hW : IsLocalRing (WittVector 2 F₂tbar) := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    by_cases h : a.coeff 0 = 0
    · right
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1a : (1 - a).coeff 0 = WittVector.constantCoeff (1 - a) :=
        (WittVector.constantCoeff_apply _).symm
      rw [h1a, map_sub, map_one, WittVector.constantCoeff_apply, h]
      simp
    · left
      exact WittVector.isUnit_of_coeff_zero_ne_zero a h
  have : Nontrivial (TruncatedWittVector 2 2 F₂tbar) := R_178_nontrivial
  exact IsLocalRing.of_surjective'
    (WittVector.truncate 2 : WittVector 2 F₂tbar →+* TruncatedWittVector 2 2 F₂tbar)
    (WittVector.truncate_surjective 2 2 F₂tbar)

/-- The product of two Witt vectors whose `0`th coefficients vanish is a *double* Verschiebung.

This is the structural substitute for an explicit formula for `(x * y).coeff 1`: writing
`x = V a`, `y = V b` (`WittVector.eq_iterate_verschiebung`), the projection formula
`V a * y = V (a * F y)` together with `F (V b) = b * p` and (in characteristic `p`)
`c * p = V (F c)` gives `x * y = V (V (F (a * b)))`. In particular no perfectness of the base
ring is needed — only `CharP K p`. -/
theorem wittVector_mul_of_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] [CharP K p]
    (x y : WittVector p K) (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) :
    x * y = WittVector.verschiebung (WittVector.verschiebung
      (WittVector.frobenius (x.shift 1 * y.shift 1))) := by
  have hx1 : x = WittVector.verschiebung (x.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := x) (n := 1)
      (by intro i hi; interval_cases i; exact hx)
  have hy1 : y = WittVector.verschiebung (y.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := y) (n := 1)
      (by intro i hi; interval_cases i; exact hy)
  calc x * y = WittVector.verschiebung (x.shift 1) * WittVector.verschiebung (y.shift 1) := by
        rw [← hx1, ← hy1]
    _ = WittVector.verschiebung
          (x.shift 1 * WittVector.frobenius (WittVector.verschiebung (y.shift 1))) :=
        (WittVector.verschiebung_mul_frobenius _ _).symm
    _ = WittVector.verschiebung (x.shift 1 * (y.shift 1 * (p : WittVector p K))) := by
        rw [WittVector.frobenius_verschiebung]
    _ = WittVector.verschiebung ((x.shift 1 * y.shift 1) * (p : WittVector p K)) := by
        rw [mul_assoc]
    _ = WittVector.verschiebung (WittVector.verschiebung
          (WittVector.frobenius (x.shift 1 * y.shift 1))) := by rw [WittVector.verschiebung_frobenius]

/-- Consequence of `wittVector_mul_of_coeff_zero`: a product of two Witt vectors with vanishing
`0`th coefficient has vanishing coefficients `0` *and* `1` (a double Verschiebung starts in
degree `2`). -/
theorem wittVector_mul_coeff_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] [CharP K p]
    (x y : WittVector p K) (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) {i : ℕ} (hi : i < 2) :
    (x * y).coeff i = 0 := by
  rw [wittVector_mul_of_coeff_zero x y hx hy]
  interval_cases i
  · rw [WittVector.verschiebung_coeff_zero]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, WittVector.verschiebung_coeff_succ,
      WittVector.verschiebung_coeff_zero]

/-- A truncated Witt vector over `F₂((t))` with nonzero `0`th coefficient is a unit: lift it along
the surjection `WittVector.truncate 2` and use `WittVector.isUnit_of_coeff_zero_ne_zero` (which
needs only `[Field]` + `[CharP _ p]`, not perfectness). -/
theorem R_178_isUnit_of_coeff_zero_ne_zero (x : TruncatedWittVector 2 2 F₂tbar)
    (hx : x.coeff 0 ≠ 0) : IsUnit x := by
  have := F₂tbar_charP
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective 2 2 F₂tbar x
  rw [WittVector.coeff_truncate] at hx
  exact (WittVector.isUnit_of_coeff_zero_ne_zero X hx).map (WittVector.truncate 2)

/-- `𝔪 ^ 2 = 0` in coefficient form: the product of two truncated Witt vectors with vanishing
`0`th coefficient is `0`. Immediate from `wittVector_mul_coeff_eq_zero` after lifting along
`WittVector.truncate 2`, since a `TruncatedWittVector 2 2 _` only has coefficients `0` and `1`. -/
theorem R_178_mul_eq_zero (x y : TruncatedWittVector 2 2 F₂tbar)
    (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) : x * y = 0 := by
  have := F₂tbar_charP
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective 2 2 F₂tbar x
  obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective 2 2 F₂tbar y
  rw [WittVector.coeff_truncate] at hx hy
  rw [← map_mul]
  ext i
  rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
  exact wittVector_mul_coeff_eq_zero X Y hx hy i.is_lt

/-- Every nonunit of `R_178` squares to zero: a nonunit has vanishing `0`th coefficient
(`R_178_isUnit_of_coeff_zero_ne_zero`), and `R_178_mul_eq_zero` kills such products. -/
theorem R_178_sq_eq_zero_of_not_isUnit (x : R_178) (hx : ¬ IsUnit x) : x * x = 0 := by
  dsimp [R_178] at x hx ⊢
  have h0 : x.coeff 0 = 0 := by
    by_contra h
    exact hx (R_178_isUnit_of_coeff_zero_ne_zero x h)
  exact R_178_mul_eq_zero x x h0 h0

/-- The coefficient formula for multiplying by an element of the maximal ideal: if `x.coeff 0 = 0`
then `(x * y).coeff 1 = x.coeff 1 * y.coeff 0 ^ 2`. (Again via the projection formula
`V a * y = V (a * F y)` — no perfectness needed.) Consequently the principal ideal generated by
such an `x` only reaches the *squares* `x.coeff 1 * F₂((t))²` in the second coefficient. -/
theorem R_178_mul_coeff_one (x y : TruncatedWittVector 2 2 F₂tbar) (hx : x.coeff 0 = 0) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 0 ^ 2 := by
  have := F₂tbar_charP
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective 2 2 F₂tbar x
  obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective 2 2 F₂tbar y
  rw [WittVector.coeff_truncate] at hx
  have hX : X = WittVector.verschiebung (X.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := X) (n := 1)
      (by intro i hi; interval_cases i; exact hx)
  have key : (X * Y).coeff 1 = X.coeff 1 * Y.coeff 0 ^ 2 := by
    calc (X * Y).coeff 1
        = (WittVector.verschiebung (X.shift 1 * WittVector.frobenius Y)).coeff 1 := by
          rw [WittVector.verschiebung_mul_frobenius, ← hX]
      _ = (X.shift 1 * WittVector.frobenius Y).coeff 0 := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, WittVector.verschiebung_coeff_succ]
      _ = X.coeff 1 * Y.coeff 0 ^ 2 := by
          rw [WittVector.mul_coeff_zero, WittVector.shift_coeff, WittVector.coeff_frobenius_charP]
  rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact key

/-- `R_178` has cardinality at least the continuum: the coefficient-`0` truncation
`x ↦ TruncatedWittVector.mk 2 (fun _ => x)` embeds `F₂tbar` into `R_178` (as a plain function, not a
ring hom — but injectivity is all that's needed for the cardinal bound). -/
theorem R_178_card_ge : Cardinal.continuum ≤ Cardinal.mk R_178 := by
  have h : Cardinal.mk F₂tbar ≤ Cardinal.mk R_178 := by
    apply Cardinal.mk_le_of_injective
      (f := fun (x : F₂tbar) => (TruncatedWittVector.mk 2 (fun _ => x) : R_178))
    intro x y h
    have := congrArg (TruncatedWittVector.coeff (0 : Fin 2)) h
    simpa [TruncatedWittVector.coeff_mk] using this
  exact F₂tbar_card_ge.trans h

/-- **The point of using the algebraic closure**: `𝕎(F₂((t))^alg)` is a discrete valuation ring.

This is Mathlib's `WittVector.isDiscreteValuationRing`, which needs `[Field k] [CharP k p]` *and*
`[PerfectRing k p]`. The last hypothesis is discharged by instance search: `F₂tbar` is
algebraically closed and has `CharP _ 2` (`F₂tbar_charP`), so `IsAlgClosed.perfectRing` applies.
This is exactly the step that fails over `F₂((t))` itself. -/
theorem wittVector_F₂tbar_isDiscreteValuationRing :
    IsDiscreteValuationRing (WittVector 2 F₂tbar) := inferInstance

/-- The truncation `𝕎(F₂((t))^alg) →+* R_178` is a surjective ring hom; `R_178` is by definition the
quotient of the DVR `𝕎(F₂((t))^alg)` by `(4)`. -/
theorem R_178_truncate_surjective :
    Function.Surjective (WittVector.truncate 2 : WittVector 2 F₂tbar →+* R_178) :=
  WittVector.truncate_surjective 2 2 F₂tbar

/-- `R_178` is a `PreValuationRing`: its ideals are totally ordered.

A DVR is in particular a valuation ring, hence a `PreValuationRing`, and `PreValuationRing`
descends along surjective multiplicative maps (`Function.Surjective.preValuationRing`) — so it
passes from `𝕎(F₂((t))^alg)` to its quotient `R_178`. -/
theorem R_178_preValuationRing : PreValuationRing R_178 := by
  have : IsDiscreteValuationRing (WittVector 2 F₂tbar) := wittVector_F₂tbar_isDiscreteValuationRing
  have : PreValuationRing (WittVector 2 F₂tbar) := inferInstance
  exact Function.Surjective.preValuationRing
    (WittVector.truncate 2 : WittVector 2 F₂tbar →+* R_178).toMulHom R_178_truncate_surjective

/-- `R_178` is Noetherian: it is a quotient of the DVR (hence PID, hence Noetherian)
`𝕎(F₂((t))^alg)`, and Noetherianity passes to surjective images
(`isNoetherianRing_of_surjective`). -/
theorem R_178_isNoetherianRing : IsNoetherianRing R_178 := by
  have : IsDiscreteValuationRing (WittVector 2 F₂tbar) := wittVector_F₂tbar_isDiscreteValuationRing
  have : IsNoetherianRing (WittVector 2 F₂tbar) := inferInstance
  exact isNoetherianRing_of_surjective (WittVector 2 F₂tbar) R_178
    (WittVector.truncate 2 : WittVector 2 F₂tbar →+* R_178) R_178_truncate_surjective

attribute [dart_ring] R_178

end DartLean
