module

public import DartLean.Slop.OreExtension.OrePolyDegree

@[expose] public section

namespace DartLean

universe u

/-! # `R_118.Param` and the family `R_118.Gen`: Ore extensions satisfying Cohn's hypotheses

DaRT's `RING_000118` (*"a simple, left principal, right non-Noetherian domain"*, `CITE_000710` =
P. M. Cohn, *A construction of simple principal right ideal domains*, Proc. Amer. Math. Soc.
**66** (1977) 217–222, §5 p. 221) is
built from the free field `D` of `ℚ⟨x_{i,j} : i, j ∈ ℕ⟩` with `α(x_{ij}) = x_{i+1,j}`,
`δ(x_{ij}) = x_{i,j+1}`.  The concrete ring is `R_118` in `Def.lean`; this file isolates what
the proofs of its properties actually use, as the bundle `R_118.Param`, and defines the
Ore extension `R_118.Gen prm := K[t; α, δ]` (`t · a = α(a) · t + δ(a)`) for every such bundle.
Cohn states the same exercise in *Skew Fields: Theory of General Division Rings*, Encyclopedia of
Math. **57**, CUP 1995, Ch. 2 Notes, Exercise 8, p. 91.

The bundle records exactly the hypotheses of

> `OrePoly.isSimpleRing_of_not_inner` (`OrePolySimple.lean`). If `char K = 0`, `αδ = δα`, and
> there is no `m ≥ 0` and `a ∈ K` with `δ(c) = α(c)a − ac` for all `c ∈ im αᵐ`, then
> `K[t; α, δ]` is simple.

plus `α` not surjective (needed only for the right-hand failures).  `Param.cohn`
(`ParamNonempty.lean`) is Cohn's witness; `Witness*.lean` construct it from the free field
(`DartLean/Slop/FreeField/`).

## Layout

* `R_118.Param` — the bundled hypotheses, below.
* `R_118.Gen prm := OrePoly prm.δ` — the ring, with `Ring`, `Nontrivial`, `IsDomain`.
* `DartLean/Slop/OreExtension/OrePolyDegree.lean` — the degree / leading-coefficient theory of a general Ore
  extension `k[t; σ, δ]`, which all of the later stages (left division ⇒ left PID,
  `t·R ∩ (c·t)·R = 0` for `c ∉ im α` ⇒ not right Noetherian,
  `isSimpleRing_of_not_inner` ⇒ simple) run on.
-/

/-- **Cohn's hypotheses on the coefficient field of `RING_000118`**
([Cohn77] §5; *Skew Fields* 1995, Ch. 2 Notes Ex. 8 p. 91), in the form used by
`OrePoly.isSimpleRing_of_not_inner`.

Cohn's witness is `K = 𝔉(ℚ⟨x_{ij} : i, j ∈ ℕ⟩)`, the universal field of fractions of a free
algebra, with `α : x_{ij} ↦ x_{i+1,j}` and `δ : x_{ij} ↦ x_{i,j+1}`: `Param.cohn`
(`ParamNonempty.lean`); `Param.nonempty` shows `Param` is inhabited in every universe.

The four hypotheses:
* `alpha_not_surjective` — Cohn's *"`α` is not an automorphism"*.  Only needed for the
  right-hand side (`t·R ∩ (α-missing coefficient)·R = 0`), not for simplicity.
* `comm` — `αδ = δα`.
* `delta_not_inner` — Cohn's *"`δ` is not inner on `im αⁿ` for any `n`"*.
* `charZero` — characteristic `0`, used by `isSimpleRing_of_not_inner` through the factor `n` in
  `Σ_{k<n} αᵏ δ α^{n-1-k} = n · δ α^{n-1}`. -/
structure R_118.Param where
  /-- The coefficient division ring; Cohn's `K = 𝔉(k⟨x_{ij}⟩)`.  Necessarily
  **noncommutative**: by Cohn's lemma, over a
  *commutative* field every `σ`-derivation with `σ ≠ id` is inner — and `alpha_not_surjective`
  forces `α ≠ id` — so with `K` commutative `delta_not_inner` would be unsatisfiable. -/
  K : Type u
  [divisionRing : DivisionRing K]
  /-- Cohn: *"let `k` be a commutative field of characteristic 0"*. -/
  [charZero : CharZero K]
  /-- Cohn's `α : x_{ij} ↦ x_{i+1,j}`, extended to `K`. -/
  α : K →+* K
  /-- Cohn's `δ : x_{ij} ↦ x_{i,j+1}`, extended to `K` as an `α`-derivation. -/
  δ : OreDerivation K α
  /-- Cohn: *"verify that `α` is not an automorphism"*.  Since `α` is automatically injective
  (`Param.alpha_injective`), this says exactly that some element of `K` is not of the form `α c`. -/
  alpha_not_surjective : ¬ Function.Surjective α
  /-- `αδ = δα`: the commutation hypothesis of `isSimpleRing_of_not_inner`. -/
  comm : ∀ a : K, α (δ a) = δ (α a)
  /-- Cohn: *"`δ` is not inner on `im αⁿ` for any `n`"*, i.e. there is no `m` and no `a ∈ K` with
  `δ c = α c * a - a * c` for every `c ∈ im αᵐ`.

  Written with the witness in the form `α^[m] c` rather than as `∃ c ∈ Set.range (⇑α)^[m]`: the
  two are equivalent (`Param.not_inner_on_range`), but this form hands a *concrete preimage* `c`
  to the user, which is what the proof of `isSimpleRing_of_not_inner` needs — it compares
  `tⁿ⁻¹`-coefficients and must feed the resulting identity an element already presented as
  `α^[m] c`.  Nothing is lost: `α^[m]` is injective, so
  the two quantifications have the same content. -/
  delta_not_inner : ∀ (m : ℕ) (a : K), ∃ c : K,
    δ ((⇑α)^[m] c) ≠ α ((⇑α)^[m] c) * a - a * (⇑α)^[m] c

attribute [instance] R_118.Param.divisionRing R_118.Param.charZero

namespace R_118.Param

variable (prm : Param.{u})

/-- **`α` is automatically injective**: a ring homomorphism out of a division ring into a nonzero
ring has trivial kernel, so injectivity is not a hypothesis of `Param` — only surjectivity is at
issue.  (This is what makes `alpha_not_surjective` the exact content of Cohn's *"`α` is not an
automorphism"*.) -/
theorem alpha_injective : Function.Injective prm.α := by
  intro a b hab
  by_contra hne
  have hsub : prm.α (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h1 : prm.α ((a - b) * (a - b)⁻¹) = 0 := by rw [map_mul, hsub, zero_mul]
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one] at h1
  exact one_ne_zero h1

/-- Iterates of `α` are injective too; used whenever a leading coefficient `α^[n] a` has to be
shown nonzero. -/
theorem alpha_iterate_injective (n : ℕ) : Function.Injective ((⇑prm.α)^[n]) :=
  prm.alpha_injective.iterate n

/-- `delta_not_inner` in Cohn's own phrasing: `δ` is not inner *on* `im αᵐ`, for any `m`. -/
theorem not_inner_on_range (m : ℕ) (a : prm.K) :
    ¬ ∀ c ∈ Set.range ((⇑prm.α)^[m]), prm.δ c = prm.α c * a - a * c := by
  intro h
  obtain ⟨c, hc⟩ := prm.delta_not_inner m a
  exact hc (h _ ⟨c, rfl⟩)

/-- The case `m = 0`: `δ` is not an inner `α`-derivation of `K` at all. -/
theorem delta_ne_inner (a : prm.K) : prm.δ ≠ OreDerivation.inner prm.α a := by
  intro h
  obtain ⟨c, hc⟩ := prm.delta_not_inner 0 a
  simp only [Function.iterate_zero_apply] at hc
  exact hc (by rw [h, OreDerivation.inner_apply])

/-- Some element of `K` is not in the image of `α`.  This is the coefficient the failure of the
right Ore condition is built from. -/
theorem exists_notMem_range_alpha : ∃ c : prm.K, c ∉ Set.range prm.α := by
  by_contra h
  exact prm.alpha_not_surjective fun c => not_not.mp (not_exists.mp h c)

end R_118.Param

/-- **The family behind `RING_000118`**: the Ore extension `K[t; α, δ]` of a division ring `K` by
an injective endomorphism `α` and an `α`-derivation `δ` satisfying Cohn's hypotheses
(`R_118.Param`), with `t · a = α(a) · t + δ(a)`.

Every member is a simple, left principal, right non-Noetherian domain.  DaRT's ring is the member
at Cohn's witness over `Dᵒᵖ`: `R_118 := R_118.Gen R_118.Param.cohnOp` (`Def.lean`). -/
@[implicit_reducible]
def R_118.Gen (prm : R_118.Param.{u}) : Type u := OrePoly prm.δ

namespace R_118

variable (prm : Param.{u})

noncomputable instance instRing : Ring (R_118.Gen prm) :=
  inferInstanceAs (Ring (OrePoly prm.δ))

instance instNontrivial : Nontrivial (R_118.Gen prm) :=
  inferInstanceAs (Nontrivial (OrePoly prm.δ))

/-- `K[t; α, δ]` is a domain: `α` is injective because `K` is a division ring, so degrees add
(`OrePoly.natDegree_mul`). -/
instance instIsDomain : IsDomain (R_118.Gen prm) :=
  OrePoly.isDomain_of_injective prm.δ prm.alpha_injective

/-- The coefficient division ring `K`, as it sits in `R = K[t; α, δ]`. -/
noncomputable abbrev C : prm.K →+* R_118.Gen prm := OrePoly.C prm.δ

/-- The variable `t` of `R = K[t; α, δ]`. -/
noncomputable abbrev X : R_118.Gen prm := OrePoly.X prm.δ

/-- **The defining relation** `t · a = α(a) · t + δ(a)`. -/
theorem X_mul_C (a : prm.K) : X prm * C prm a = C prm (prm.α a) * X prm + C prm (prm.δ a) :=
  OrePoly.X_mul_C prm.δ a

theorem C_injective : Function.Injective (C prm) := OrePoly.C_injective prm.δ

/-- Nonzero constants are units: `K` is a division ring. -/
theorem isUnit_C {a : prm.K} (ha : a ≠ 0) : IsUnit (C prm a) :=
  ⟨⟨C prm a, C prm a⁻¹, by rw [← map_mul, mul_inv_cancel₀ ha, map_one],
      by rw [← map_mul, inv_mul_cancel₀ ha, map_one]⟩, rfl⟩

/-- The `n`-th coefficient of `f`, so that `f = Σₙ (coeff f n) · tⁿ`. -/
abbrev coeff (f : R_118.Gen prm) (n : ℕ) : prm.K := OrePoly.coeff prm.δ f n

/-- The `t`-degree, with the junk value `natDegree 0 = 0`. -/
abbrev natDegree (f : R_118.Gen prm) : ℕ := OrePoly.natDegree prm.δ f

/-- The top coefficient. -/
abbrev leadingCoeff (f : R_118.Gen prm) : prm.K := OrePoly.leadingCoeff prm.δ f

/-- **Degrees add.**  Specialization of `OrePoly.natDegree_mul`; the injectivity side condition is
discharged by `Param.alpha_injective`. -/
theorem natDegree_mul {f g : R_118.Gen prm} (hf : f ≠ 0) (hg : g ≠ 0) :
    natDegree prm (f * g) = natDegree prm f + natDegree prm g :=
  OrePoly.natDegree_mul prm.δ prm.alpha_injective hf hg

/-- **The leading coefficient of a product**: `lc (f g) = lc f · α^(deg f)(lc g)`.  `δ` does not
appear — it only ever contributes strictly lower-degree terms. -/
theorem leadingCoeff_mul {f g : R_118.Gen prm} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingCoeff prm (f * g)
      = leadingCoeff prm f * (⇑prm.α)^[natDegree prm f] (leadingCoeff prm g) :=
  OrePoly.leadingCoeff_mul prm.δ prm.alpha_injective hf hg

end R_118

end DartLean
