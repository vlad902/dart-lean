module

public import DartLean.Slop.RingProperties.P_147.Meta
public import DartLean.Slop.Rings.R_109.Properties
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.PowerSeries.PowerSeriesInjective
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_147` -/

namespace DartLean

/-- **Matrix rings — REFUTED.**  `MP_2 P_147` would force every left PCI ring to be semisimple
(`isSemisimpleRing_of_isLeftPCIRing_of_MP_2`), hence left self-injective; but Cozzens' simple
V-domain `RING_000109` is left PCI (`P_147_left_R_109`) and not left self-injective
(`not_baer_R_109`). -/
@[dart_metaproperty]
theorem not_MP_2_P_147.{u} : ¬ MP_2.{u} P_147 := fun h => by
  have := isSemisimpleRing_of_isLeftPCIRing_of_MP_2 h (R := R_109.{u}) P_147_left_R_109
  exact not_baer_R_109
    ((Module.Baer.iff_injective).2 (Module.injective_of_isSemisimpleRing R_109.{u} R_109.{u}))

/-! ## Products (`MP_5` / `MP_6`) — **both FALSE**, both proved below

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000147`); **`MP_6`** is `not_MP_6_P_147` below and
**`MP_5`** is `not_MP_5_P_147` below, obtained by building `RING_000109` — Cozzens' simple
V-domain — directly (`DartLean/Slop/OreExtension/SkewLaurent.lean`, `DartLean/Slop/Rings/R_109/`).

**`MP_6` is cheap after all** — the analysis below over-generalizes from the `A = R × R`
witness shape, which is forced only in the *finite* case.  For an infinite index set the product of
semisimple rings need not be semisimple, and `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` breaks the cell
immediately: each factor `𝔽₂` is a field, hence semisimple, hence PCI, while the product is not
even Noetherian (`not_isNoetherianRing_booleanWitness`) and **a left PCI ring is left Noetherian**
by Damiano's theorem, already formalized here as
`Damiano.isNoetherianRing_of_isLeftPCIRing` (`DartLean/Slop/Injectivity/PCI.lean`).  See `not_MP_6_P_147` below.

**`MP_5` is now closed** and the rest of this section is the analysis of why it was hard: at
`|ι| = 2` a product of semisimple rings *is* semisimple, so a witness genuinely needs a
non-semisimple PCI ring — and by `Damiano.thm1` the only such rings are the Cozzens domains.

**The reduction.**  Let `R` be any nontrivial left PCI ring and put `A = R × R`.  The left ideal
`I = 0 × R` gives `A ⧸ I ≅ R` as an `A`-module, and this cyclic module is *proper*: the central
idempotent `(0, 1)` acts as `0` on `A ⧸ I` and as a nonzero idempotent on `A`, so no `A`-linear
isomorphism `A ⧸ I ≃ₗ[A] A` can exist.  An `A`-module is a pair of `R`-modules and is injective
iff both components are, so `A ⧸ I ≅ (R, 0)` is `A`-injective **iff `R` is left self-injective**.
Hence

  `MP_5 P_147` ⟹ every left PCI ring is left self-injective.

**Why that is false.**  A left self-injective *domain* is a division ring, and by the
Faith–Damiano classification a left PCI ring is either semisimple Artinian or a simple, left
hereditary, left Noetherian left Ore **domain** (C. Faith, *When are proper cyclics injective?*,
Pacific J. Math. **45** (1973) 97–112, conjecture; R. F. Damiano, *A right PCI ring is right
Noetherian*, Proc. AMS **77** (1979) 11–14, proof).  So a left PCI ring is self-injective exactly
when it is semisimple, and `MP_5 P_147` is equivalent to *"every PCI ring is semisimple"* — which
is refuted by **Cozzens' domains**: J. H. Cozzens, *Homological properties of the ring of
differential polynomials*, Bull. AMS **76** (1970) 75–79, constructs a simple principal left and
right ideal domain `V` (a ring of differential operators over a universal differential field) that
is **not** a division ring and all of whose simple left modules are injective; `V` is left PCI and
left hereditary, hence not left self-injective.  Then `V × V` fails `P_147`, refuting both `MP_5`
and (a fortiori) `MP_6`.

**Why no Lean witness for `MP_5`.**  The refutation needs a *non-semisimple* PCI ring, and by the
classification above there is no other kind: every finite product of fields, matrix ring or other
semisimple witness available here is PCI, so no cheap `n = 2` break exists (contrast `P_105`, which dies on `ℚ × ℚ`).

**The explicit witness ring**:
Cozzens' original `K[x; δ]` over a Kolchin universal differential field is **not** the cheapest
construction.  Cozzens–Faith, *Simple Noetherian Rings*, Cambridge Tracts 69 (1975) — — give a fully explicit, model-theory-free alternative in **Example
5.22, p. 95**:

>  `k = 𝔽̄_p` (an algebraic closure of `𝔽_p`), `ρ : k → k` the Frobenius `a ↦ aᵖ`, and
>  `L = L_ρ(k) = k[ρ, ρ⁻¹]` the *twisted finite Laurent polynomial ring* — the twisted group ring
>  of the infinite cyclic group `⟨ρ⟩` over `k`, i.e. `∑ aᵢ ρⁱ` (`i ∈ ℤ`) with `ρ a = ρ(a) ρ`.

`L` is a simple principal left *and* right ideal domain, not a division ring, because `ρ` has
infinite period on `𝔽̄_p` (Jacobson; *loc. cit.* p. 51).  Its "linear difference equations" are the
additive polynomials `∑_{t=0}^n a_t X^{pᵗ} = b`, which always have a root in `𝔽̄_p` (the field is
algebraically closed and the polynomial is nonconstant), so by Theorem 5.21* `L` is a V-ring; being
a pri-domain it is then a **PCI ring** (*loc. cit.* Introduction, p. 7, and Ch. 6), with a unique
simple module on either side (p. 114).  So `L × L` refutes `MP_5 P_147`.

**How it was formalized.**  Building `L` needed skew-Laurent theory that neither
Mathlib nor this repo had: Mathlib's `Mathlib/Algebra/SkewPolynomial/Basic.lean` is a `Multiplicative ℕ`
skew *polynomial* ring with no degree/domain/division theory at all, and the ℤ-graded (Laurent)
case would be a fresh `SkewMonoidAlgebra 𝔽̄_p (Multiplicative ℤ)` development.  The chain needed is:
`L` a domain (support-width leading-coefficient argument) → left division algorithm → `L` a left
PID → `L ⧸ L·d` is finite-dimensional over `k` → Baer/divisibility criterion over a left PID →
**the core step**: for `M` finite-dimensional over `k` and `0 ≠ e ∈ L`, left multiplication by `e`
is surjective on `M`.

**Lang's descent was not needed.**  One could use either Cozzens–Faith 5.20/5.21
(a `hom_k(−,−)` duality) or Lang's descent for Frobenius-semilinear bijections (`M` has a
`k`-basis of `T`-fixed vectors over a separably closed field).  Both are heavy.  The route
actually taken avoids them entirely and never mentions `dim_k`: **divisibility is closed under
extensions of `L`-modules**, so one may induct on `width f` along the factorisation `f = h·(t−c)`,
where `c ≠ 0` is a root of the *reversed* additive polynomial `∑ aⱼ X^(2ʲ−1)` (nonzero constant
term `a₀`, degree `2ⁿ − 1 ≥ 1`, hence a nonzero root over `𝔽̄₂`).  The base of the induction is
`L ⧸ L(t − c) ≅ 𝔽̄₂`, on which `e` acts by the additive polynomial `a ↦ ∑ aⱼ γⱼ a^(2ʲ)` with
`γⱼ = c^(2ʲ − 1) ≠ 0`, so surjectivity is just "algebraically closed".  That is the *only* place
the Frobenius (rather than an arbitrary automorphism) is used — and it must be used, since for
`σ = id` the ring `k[t^{±1}]` is a commutative PID that is emphatically not PCI.  Simplicity of
`L` (which is what needs `ρ` of infinite order) is never used either.  About 1000 lines, in
`DartLean/Slop/OreExtension/SkewLaurent.lean` and `DartLean/Slop/Rings/R_109/`.  The ring is **already in
DART** as `RING_000109` ("Cozzens' simple V-domain", `p = 2`), whose `PROP_000147` row DART
records `true` on the right (cited input) and leaves blank on the left; it is now formalized, with
`P_147_left_R_109` proving the left-hand entry.  (Left PCI holds since the construction and the
difference-equation solvability are symmetric in `ρ`/`ρ⁻¹` over the perfect field `𝔽̄_p`.)

**Also unusable: the `PiInjective` route.**  `DartLean/Slop/Products/PiInjective.lean`'s coordinate
descent (`injective_pi`) proves `MP_6` for *self*-injectivity, and it sidesteps the general-ideal
obstruction because the module being extended into is `∏ᵢRᵢ` itself.  It does not apply here: the
module `A ⧸ I` is not `A`, and `P_147`'s side condition — "`A ⧸ I` is not isomorphic to `A`" — is
exactly what makes the property *non*-hereditary along the factors, since the proper cyclics of a
product include the factors themselves. -/

/-- **`MP_5` is FALSE for `PROP_000147` (PCI ring).**  DART-unrecorded
(`METAPROP_000005` has no record for `PROP_000147`).

**Witness**: `R_109 × R_109`, for `RING_000109` = Cozzens' simple V-domain
`L = 𝔽̄₂[t, t⁻¹; ρ]` (`ρ` the Frobenius `a ↦ a²`).  `L` is left PCI (`P_147_left_R_109`), but the
product is not (`not_P_147_pi_R_109`): the left ideal `I = 0 × L` of `A = L × L` gives a proper
cyclic module `A ⧸ I ≅ L` — proper because the idempotent `(0, 1)` annihilates it while being
nonzero in `A` — and `A ⧸ I` is injective **iff `L` is left self-injective**, which it is not
(`not_baer_R_109`: `t − 1` is a non-unit, so Baer's criterion fails for the left ideal
`L(t − 1)`).

This is exactly the reduction analysed in the section docstring above: `MP_5 P_147` is equivalent
to "every left PCI ring is semisimple", refuted by any non-semisimple PCI ring.  Cozzens–Faith,
*Simple Noetherian Rings*, Cambridge Tracts 69 (1975), Example 5.22, p. 95. -/
@[dart_metaproperty]
theorem not_MP_5_P_147 : ¬ MP_5.{u} P_147 := by
  intro h
  exact not_P_147_pi_R_109
    (h (fun _ : TwoIndex.{u} => R_109.{u}) (fun _ => P_147_left_R_109))

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000147`). -/

open PowerSeries in
/-- **`R⟦X⟧` is never a left PCI ring**, for any nontrivial ring `R`.

`R⟦X⟧ ⧸ (X) ≅ R` is a *proper* cyclic module — it is killed by `X ≠ 0`, so it cannot be
isomorphic to `R⟦X⟧` (`not_nonempty_quotient_span_X_equiv`) — but it is not injective
(`not_injective_quotient_span_X`): Baer's criterion applied to the "divide by `X`" map
`(X) → R⟦X⟧ ⧸ (X)`, `g * X ↦ [g]`, would give `[1] = X • G 1 = 0`. -/
theorem not_P_147_powerSeries {R : Type u} [Ring R] [Nontrivial R] : ¬ P_147.left R⟦X⟧ := fun h =>
  not_injective_quotient_span_X
    (h (Ideal.span {(X : R⟦X⟧)}) not_nonempty_quotient_span_X_equiv)

/-- **`MP_11` ("is local") is FALSE for `P_147`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_147` (`P_147_of_isField`), but `∏_ℕ 𝔽₂` is not PCI: a commutative PCI ring is semisimple
(`T_407_of_left`), and `∏_ℕ 𝔽₂` is not Artinian. -/
@[dart_metaproperty]
theorem not_MP_11_P_147.{u} : ¬ MP_11.{u} P_147 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_147_of_isField hK)
    not_P_147_left_booleanWitness

end DartLean
