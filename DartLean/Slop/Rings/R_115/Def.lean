module

public import DartLean.Slop.Rings.R_115.SkewInversePolynomials
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.LaurentSeries
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000115`: Dischinger–Müller's left-not-right pseudo-Frobenius ring

DaRT's `description`, verbatim:

> *"Let `L` be a field, `K=L((Y))`, and define an endomorphism of `K` by `α(Y)=Y^n`.  Let
> `S=K[X;α]` be the twisted power series with `Xk:=α(k)X`. The ring is `R=T(S, E)`, where `E` is
> `S`'s minimal left cogenerator. `E` can be realized as the set `[X^{-1}]`... ( to be completed)"*

The single citation DaRT records is `CITE_000335` = F. Dischinger and W. Müller, *Left PF is not
right PF*, Comm. Algebra **14** (1986), 1223–1227.  The description
breaks off mid-sentence, so — per the project's rule for an incomplete description with a usable
citation — the cited paper *is* the rest of the description, and this file completes DaRT's own
sentence from DaRT's own reference.  Beware the **naming swap**: the paper's `R` is DaRT's `S`
(the power series ring) and the paper's `S` is DaRT's `R` (the trivial extension).  DaRT's names
are used below.

## What is taken from where

* **p. 1223 (Theorem).** `S = K[[X; α]]` is the twisted power series ring with **left**
  coefficients, `Xⁱ k = αⁱ(k) Xⁱ` — exactly DaRT's `Xk := α(k)X`.  Then `R = S ⋉ ₛEₛ`, the trivial
  ring extension of `S` by its minimal left cogenerator `E`, is left PF but not right PF.
* **p. 1223 (the paragraph after the Theorem).** The instance of `α` used: `K = L((Y))` for a field
  `L`, with `α(Y) = Yⁿ`.  These are DaRT's `L`, `K` and `α`, and the source of the `n` that DaRT
  leaves free.
* **p. 1224.** `β := α⁻¹π`, where `π : K ↠ α(K)` is the projection along a chosen `α(K)`-subspace
  `U` with `K = α(K) ⊕ U`.  `β` is **additive only**, not a ring map.
* **p. 1225.** `E := [X⁻¹]K = {∑_{i=0}^m X⁻ⁱ kᵢ}` with `k X⁻ⁱ = X⁻ⁱ αⁱ(k)`, and the two actions
  (4) and (5), which by (6) make `E` an `S`-bimodule.  This is the part DaRT breaks off in the
  middle of.

## The hypothesis DaRT drops: `1 < n`

The paper's Theorem requires `[K : α(K)] = n` with **`1 < n < ∞`**, and in the Laurent-series
instance that `n` is the exponent in `α(Y) = Yⁿ`.  DaRT's description writes `α(Y) = Yⁿ` with no
constraint on `n` at all.  At `n = 1` the construction degenerates: `α = id`, so `S = K[[X]]` is
commutative, `E` is a symmetric bimodule and `R` is commutative — contradicting `RING_000115`'s
own recorded `commutative = False` cell.  `Param.two_le` below therefore carries the paper's
`1 < n`; recorded in `docs/definition_deviations.md`, row `R_115`.  Nothing else of the paper's
hypotheses is added: `[K : α(K)] = n` is a *consequence* of `α(Y) = Yⁿ` on `L((Y))`, not an extra
assumption, and is not needed to define the ring (it is Phase-2 material, as are the paper's
(7)–(10): `soc(ₛE) = X⁰K = soc(E_S)`, `ₛE` injective hence the minimal left cogenerator, `E_S` not
injective, and `S ≅ End(ₛE)`).

## The choice of complement `U`

The paper *chooses* `U` ("We choose an `α(K)`-subspace `U` of `K` with `K = α(K) ⊕ U`"); `U` is not
a parameter of the ring, so it is not a field of `Param`.  `AlphaSection.ofInjective`
(`DartLean/Slop/Rings/R_115/SkewInversePolynomials.lean`) makes that choice with `Classical.choice`, in the
equivalent form of an `α(K)`-linear left inverse `π` of the inclusion `α(K) ↪ K` — such a `π`
exists for *any* injective endomorphism of a field, because a subspace of a vector space is always
a direct summand, and `ker π` is the paper's `U`.  Equation (6) is then just `α(K)`-linearity
of `π`.

## The Lean model

`K := LaurentSeries param.L = HahnSeries ℤ param.L`, and `α` is substitution `Y ↦ Yⁿ`, i.e.
`HahnSeries.embDomain` along the order embedding `j ↦ n · j` of `ℤ` (`alpha_Y` below checks
`α(Y) = Yⁿ` on the nose).  `S` is `LeftSkewPowerSeries K α` (`X_mul_C` below is literally DaRT's
`Xk := α(k)X`), `E` is `SkewInversePoly K α β`, and `R_115 = TrivSqZeroExt S E`, whose `Ring`
instance is exactly DaRT's `T(S, E)`.  `Module S E`, `Module Sᵐᵒᵖ E` and `SMulCommClass S Sᵐᵒᵖ E`
come from the bimodule file; `IsCentralScalar S E` is *false* here — the bimodule is genuinely
two-sided, which is the whole point of the example — so the non-central `Ring` instance is the one
used.
-/

/-- The parameters of `RING_000115`, exactly as DaRT states them: a field `L` (so that
`K = L((Y))`) and the exponent `n` in `α(Y) = Yⁿ`, together with Dischinger–Müller's `1 < n`
(which DaRT drops; see the module docstring and `docs/definition_deviations.md`, row `R_115`). -/
structure R_115.Param where
  /-- DaRT's `L`: the coefficient field of `K = L((Y))`. -/
  L : Type u
  [field : Field L]
  /-- DaRT's `n`, the exponent in `α(Y) = Yⁿ`. -/
  n : ℕ
  /-- Dischinger–Müller p. 1223: `[K : α(K)] = n` with `1 < n`. -/
  two_le : 2 ≤ n

attribute [instance] R_115.Param.field

/-- Vacuity guard: an empty `Param` would make every cell about `R_115` vacuously true.  This is
the *only* place a concrete field and exponent may appear. -/
instance R_115.Param.nonempty : Nonempty R_115.Param.{u} :=
  ⟨{ L := ULift.{u} ℚ, n := 2, two_le := le_refl 2 }⟩

namespace R_115

/-- DaRT's `K = L((Y))`. -/
abbrev Coeffs (prm : Param.{u}) : Type u := LaurentSeries prm.L

theorem n_ne_zero (prm : Param.{u}) : prm.n ≠ 0 := by have := prm.two_le; omega

theorem n_pos (prm : Param.{u}) : 0 < prm.n := by have := prm.two_le; omega

/-- The exponent map `j ↦ n · j` of `ℤ`, along which `α` extends the domain: it sends `Y^j` to
`Y^{nj}`, i.e. `Y ↦ Yⁿ`. -/
def expMul (n : ℕ) : ℤ →+ ℤ where
  toFun j := (n : ℤ) * j
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

@[simp] theorem expMul_apply (n : ℕ) (j : ℤ) : expMul n j = (n : ℤ) * j := rfl

theorem expMul_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (expMul n) := fun _ _ h =>
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) h

theorem expMul_le {n : ℕ} (hn : 0 < n) (g g' : ℤ) : expMul n g ≤ expMul n g' ↔ g ≤ g' := by
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  exact ⟨fun h => le_of_mul_le_mul_left h hpos, fun h => mul_le_mul_of_nonneg_left h hpos.le⟩

/-- DaRT's `α`, the endomorphism of `K = L((Y))` with `α(Y) = Yⁿ`: extension of the domain of a
Hahn series along `j ↦ n · j`. -/
noncomputable def alpha (prm : Param.{u}) : Coeffs prm →+* Coeffs prm :=
  HahnSeries.embDomainRingHom (expMul prm.n) (expMul_injective (n_ne_zero prm))
    (expMul_le (n_pos prm))

theorem alpha_injective (prm : Param.{u}) : Function.Injective (alpha prm) :=
  fun _ _ h => HahnSeries.embDomain_injective h

/-- **`α(Y) = Yⁿ`**, DaRT's defining equation for `α`, with `Y^j` written as the Hahn series
`HahnSeries.single j 1`. -/
@[simp] theorem alpha_single (prm : Param.{u}) (j : ℤ) (c : prm.L) :
    alpha prm (HahnSeries.single j c) = HahnSeries.single ((prm.n : ℤ) * j) c :=
  HahnSeries.embDomain_single

/-- **`α(Y) = Yⁿ`** on the nose, with `Y = HahnSeries.single 1 1`. -/
theorem alpha_Y (prm : Param.{u}) : alpha prm (HahnSeries.single (1 : ℤ) (1 : prm.L))
    = HahnSeries.single ((prm.n : ℤ)) (1 : prm.L) := by
  rw [alpha_single, mul_one]

/-- Dischinger–Müller's `β = α⁻¹π` (p. 1224), for the chosen complement of `α(K)` in `K`. -/
noncomputable def beta (prm : Param.{u}) : AlphaSection (Coeffs prm) (alpha prm) :=
  AlphaSection.ofInjective (alpha prm) (alpha_injective prm)

/-- DaRT's `S = K[X; α]`, the twisted power series ring with `Xk := α(k)X`. -/
abbrev Series (prm : Param.{u}) : Type u := LeftSkewPowerSeries (Coeffs prm) (alpha prm)

/-- **DaRT's defining relation `Xk := α(k)X`** for `S`. -/
theorem X_mul_C (prm : Param.{u}) (k : Coeffs prm) :
    (LeftSkewPowerSeries.X : Series prm) * LeftSkewPowerSeries.C k
      = LeftSkewPowerSeries.C (alpha prm k) * LeftSkewPowerSeries.X :=
  LeftSkewPowerSeries.X_mul_C k

/-- DaRT's `E`, "realized as the set `[X⁻¹]`…": Dischinger–Müller's `E = [X⁻¹]K` of p. 1225,
with the bimodule actions (4) and (5). -/
abbrev Cogen (prm : Param.{u}) : Type u := SkewInversePoly (Coeffs prm) (alpha prm) (beta prm)

end R_115

/-- **`RING_000115`**: Dischinger–Müller's ring that is left pseudo-Frobenius but not right
pseudo-Frobenius, `R = T(S, E)` — the trivial (square-zero) extension of the twisted power series
ring `S = K[X; α]`, `K = L((Y))`, `α(Y) = Yⁿ` with `n ≥ 2`, by its minimal left cogenerator
`E = [X⁻¹]K`.  See the module docstring for the correspondence with DaRT's description and with
Dischinger–Müller, Comm. Algebra **14** (1986), 1223–1227. -/
@[implicit_reducible]
def R_115 (prm : R_115.Param.{u}) : Type u := TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)

noncomputable instance (prm : R_115.Param.{u}) : Ring (R_115 prm) :=
  inferInstanceAs (Ring (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)))

instance (prm : R_115.Param.{u}) : Nontrivial (R_115 prm) :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)))

attribute [dart_ring] R_115

end DartLean
