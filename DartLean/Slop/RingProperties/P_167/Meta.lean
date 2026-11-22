module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset
import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_167` ("torch")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000167`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000167`).

`PROP_000167` ("torch") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_167.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_167 : MP_10 P_167 := MP_10_of_isMulCommutative P_167 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000167`).

`PROP_000167` ("torch") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_167.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_167 : MP_8 P_167 := MP_8_of_isMulCommutative P_167 fun ⟨h, _⟩ ↦ h


/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **false, modulo a witness**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000167`).  The
refutations *are* stated in Lean, as `not_MP_1_P_167_of_witness` / `not_MP_2_P_167_of_witness`
below, conditional on the one thing still missing: a torch ring in `Type u`.

The mathematics is settled and is the same one-line argument that kills every `commutative_only`
DART property: `PROP_000167` ("torch") is `commutative_only: true` and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_167.left R` forces `IsMulCommutative R`, while
`Matrix (Fin 2) (Fin 2) R` is never commutative once `R` is nontrivial
(`not_isMulCommutative_matrix_two`, `DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`).  `MP_2` at
`n = 2` and `MP_1` via `IsMoritaEquivalent.matrix` would both have to produce exactly that ring.
Commutativity is the textbook example of a non-Morita-invariant property (Lam, *Lectures on
Modules and Rings*, §18).

**What blocks the Lean statement is the witness, not the argument.**  Both
`not_MP_1_of_forces_mulComm` and `not_MP_2_of_forces_mulComm` need a *nontrivial ring in `Type u`
satisfying the property*, and no torch ring is formalized in this repo (nor in `DartLean/Rings/` or `DartLean/Slop/Rings/`).  This is the **same** witness gap already recorded for
`MP_7` in this file: fields and other cheap witnesses are excluded by definition, since
`Torch.IsTorch` demands `¬ IsLocalRing R` together with a *nonzero* minimal prime, and a field
is local with `⊥` its only prime.

**To close this cell**, formalize one of DART's own witnesses — `RING_000145` ("trivial extension
torch ring", Shores–Wiegand, *Rings whose finitely generated modules are direct sums of cyclics*,
J. Algebra **32** (1974) 152–172, Ex. 4.5 p. 166) or `RING_000146` ("Facchini's torch ring",
Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983) 423–428, §1) —
after which both lines above are one-liners.  That is a substantial ring construction (a trivial
extension whose localizations at maximal ideals are almost maximal valuation rings), not a
metaproperty task.

**Why no *cheap* torch witness exists — a structural obstruction.  It is
tempting to hope for a small split witness `R = D ⋉ M` (`D` a domain, `M` a `D`-module), the shape
that *does* work one property over for `P_175` (`?`-ring — DART's `RING_000063 = T(ℤ, ℤ(2^∞))`;
see `P_175/Meta.lean`, where the whole verification is written out).  It cannot be made to work
here, for the following reason:

* Bézout ⟹ arithmetical, and arithmeticity of `D ⋉ M` **forces `M` divisible** (`ArithCriterion`
  at `a = (a₀,a₁)`, `b = (0,b₁)` with `a₀ ≠ 0` forces `b₁ ∈ a₀M`).
* Uniseriality of the minimal prime `0 ⋉ M` forces `M` uniserial; a divisible uniserial module
  over a **non-local** `D` is torsion (a torsion-free one would be `≅ K` with `D`-submodules of
  `K` a chain, i.e. `D` a valuation domain, i.e. `D` local), hence `𝔪₀`-primary for a single
  maximal ideal `𝔪₀`, hence `M ≅ K / D_{𝔪₀}` in the localization at `𝔪₀`.
* Condition (5) evaluated at `𝔪₀` then asks that `V ⋉ (K/V)`, `V := D_{𝔪₀}`, be **almost
  maximal**.  Quotienting by the *nonzero* ideal `0 ⋉ N` gives back `V ⋉ (K/V)` up to isomorphism,
  so almost maximality of the localization demands *maximality*, which demands that `V` itself be
  a **maximal (linearly compact) valuation domain** — a discrete or otherwise incomplete `V` such
  as `ℤ_(p)` is immediately refuted by a `p`-adically Cauchy divergent congruence system.
* At the other maximal ideals nothing is needed: `M` dies under those localizations (each element
  is killed by a power of `𝔪₀`, which is inverted), so `R_𝔪 ≅ D_𝔪` and a DVR is already almost
  maximal (`isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing`).

So a torch ring needs a **non-local** `h`-local Bézout domain one of whose localizations is a
maximal valuation domain — exactly the hypothesis Osofsky's `RING_000144` was built to supply
(two independent maximal valuation rings inside the fraction field of `ℂ[[x^ℚ]]`).  Mathlib has
no linear-compactness theory for valuation rings and no such field, so this is a multi-hundred-
line construction on top of `DartLean/Slop/Completion/AlmostMaximalDomain.lean` and `HahnSeries`, not a
metaproperty task.

**The obstruction, in general and now Lean-verified.**  The bullet chain above only
covers *split* candidates and is prose.  It is subsumed by a single theorem,
`not_isTorch_of_countable` (`DartLean/Slop/RingProperties/P_167/Countable.lean`):

> **No countable commutative ring is a torch**, whatever its shape.

It uses only conditions (1), (2) and (5) — no Bézout, no `h`-local clause, no split hypothesis —
and rests on Shores–Wiegand's cardinality bound (`isArtinianRing_of_congruenceSolvable`, already in
`DartLean/Slop/Completion/CountableMaximal.lean`): a nonzero element of the minimal prime is nilpotent and
survives in some `R_𝔪`, condition (5) makes `R_𝔪 ⧸ (x/1)` a countable *maximal* valuation ring
hence Artinian, so every prime of `R_𝔪` is maximal, so `P·R_𝔪 = 𝔪·R_𝔪`, so `P = 𝔪` — and a
minimal prime that is maximal makes `R` local, contradicting (1).  In particular the `ℤ_(p)`
refutation above, and every `D ⋉ M` over a countable `D`, are special cases; DART's own two
torches (`RING_000145`, `RING_000146` — the only rings in DART's table carrying `PROP_000167`) are
of course uncountable, so this is a sharpening, not a DART correction.

**What is left of this cell.**  `not_MP_1_P_167_of_witness` / `not_MP_2_P_167_of_witness` below
discharge *everything except the witness*: the moment any `R : Type u` with `P_167.left R` exists
in this repo, both metaproperties are refuted by a one-line application.  So the whole remaining
gap is the construction of a torch ring, which by `not_isTorch_of_countable` provably cannot be
done cheaply. -/

/-- **Morita invariance (`MP_1`) — refuted modulo a witness.**  DART-unrecorded
(`METAPROP_000001` has no record for `PROP_000167`).

`PROP_000167` is `commutative_only`, so `P_167.left R` forces `IsMulCommutative R`, while the
Morita-equivalent `Matrix (Fin 2) (Fin 2) R` is not commutative for nontrivial `R`.  Nontriviality
is free: a torch has a *nonzero* minimal prime (`Torch.IsTorch.nontrivial`).

The hypothesis is exactly "a torch ring is formalized in `Type u`".  By
`not_isTorch_of_countable` no countable ring can supply it; DART's own witnesses are
`RING_000145` (Shores–Wiegand, J. Algebra **32** (1974) 152–172, Ex. 4.5 p. 166) and
`RING_000146` (Facchini, Rocky Mountain J. Math. **13** (1983) 423–428, §1), both built over
Osofsky's `RING_000144` inside `Frac(ℂ[[x^ℚ]])`. -/
theorem not_MP_1_P_167_of_witness {R : Type u} [Ring R] (hR : P_167.left R) :
    ¬ MP_1.{u} P_167 := by
  obtain ⟨hcomm, htorch⟩ := hR
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Nontrivial R := htorch.nontrivial
  exact not_MP_1_of_forces_mulComm (fun ⟨h, _⟩ ↦ h) ⟨hcomm, htorch⟩

/-- **Matrix rings (`MP_2`) — refuted modulo the same witness**, at `n = 2`.  DART-unrecorded
(`METAPROP_000002` has no record for `PROP_000167`).  See `not_MP_1_P_167_of_witness`. -/
theorem not_MP_2_P_167_of_witness {R : Type u} [Ring R] (hR : P_167.left R) :
    ¬ MP_2.{u} P_167 := by
  obtain ⟨hcomm, htorch⟩ := hR
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Nontrivial R := htorch.nontrivial
  exact not_MP_2_of_forces_mulComm (fun ⟨h, _⟩ ↦ h) ⟨hcomm, htorch⟩

/-- **Arbitrary corners (`MP_7`) — refuted modulo the same witness.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000167`).  The degenerate idempotent `e = 0` has
corner the zero ring, which has no prime ideals at all, so `Torch.IsTorch`'s "nonzero minimal
prime" clause fails there; compare `not_MP_7_P_167` in `P_167/MetaRefutations.lean`. -/
theorem not_MP_7_P_167_of_witness {R : Type u} [Ring R] (hR : P_167.left R) :
    ¬ MP_7.{u} P_167 := by
  refine not_MP_7_of_requires_nontrivial (fun {S} _ h ↦ ?_) hR
  obtain ⟨hc, htorch⟩ := h
  let _ : CommRing S := IsMulCommutative.instCommRing
  exact htorch.nontrivial

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000167`).  Both are **false**; proved as `not_MP_12_P_167` / `not_MP_14_P_167` in
`P_167/MetaRefutations.lean`, witnessed by the torch `RING_000145` (which has a nonzero
square-zero element, so `R_145[X]`, `R_145⟦X⟧` are not arithmetical; via `T_539`).

**The obstruction.**  A torch `R` is by definition **not local** and has a prime `P`
contained in *every* prime with `R ⧸ P` an `h`-local domain.  Neither condition survives the
extension, because of the following (`P_166/Meta.lean`, `not_isHLocal_of_surjective`):

> Let `S` be `R[X]` or `R⟦X⟧` and let `π : S → R` be evaluation at `0`, resp. `constantCoeff`.
> Suppose `S` satisfies the `?`-clause, i.e. `S` has a prime `P'` contained in every prime of `S`
> with `S ⧸ P'` an `h`-local domain.  Put `𝔮 := π⁻¹(P)`, a prime of `S` (its quotient is
> `R ⧸ P`, a domain).  Then `X ∈ 𝔮` and `X ∉ P'` (because `P' ⊆ Nil S` and `X` is not
> nilpotent), so `𝔮 ⧸ P'` is a **nonzero prime** of the `h`-local domain `S ⧸ P'`.  The maximal
> ideals of `S` containing `𝔮` are exactly the `π`-preimages of the maximal ideals of `R`
> containing `P` — that is, *all* of them, since `P` lies in every prime of `R`; the
> preimage map is injective on ideals containing `ker π`.  So `R` local is forced by the
> `h`-local uniqueness clause, contradicting "`R` is not local".

(For `R⟦X⟧` the maximal-ideal correspondence is even more immediate: `X ∈ J(R⟦X⟧)` always
(`PowerSeriesJacobson.lean`), so *every* maximal ideal of `R⟦X⟧` is `constantCoeff⁻¹(𝔪)`.)

So neither `R[X]` nor `R⟦X⟧` is ever a torch when `R` is one — indeed the argument shows a
polynomial or power series ring over a **non-local** ring never satisfies the
"`h`-local domain modulo the minimal prime" clause at all.  Independently, condition
(5) (every localization at a maximal ideal is an almost maximal *valuation* ring) also fails: with `a ≠ 0` nilpotent in `R` (`P ≠ ⊥` supplies one), the ideals `(X)`
and `(a)` are incomparable in `S` localized at any maximal ideal over `X` — comparing the
bottom two coefficients of `s·X = a·f` resp. `s·a = X·f` with `s` a unit at that maximal ideal
forces `a` to be a unit, resp. `a = 0` — so the localizations are not uniserial and hence not
(almost maximal) valuation rings.

Vámos, *Sheaf-theoretical methods in the solution of Kaplansky's problem*, in *Applications of
Sheaves*, LNM 753 (1979) 732–738 (the original torch construction); Brandal,
*Commutative rings whose finitely generated modules decompose*, LNM 723 (1979), §§2–4;
Matlis, *Cotorsion modules*, Mem. AMS 49 (1964) (`h`-local domains).
-/

/-- DaRT-unrecorded: `PROP_000167` (torch) **satisfies** `METAPROP_000011` (is local), vacuously.
A torch is by definition not local, but every localization at a prime is local, so for a
nontrivial `R` the hypothesis "every `R_𝔭` is a torch" already fails at any maximal ideal. -/
@[dart_metaproperty]
theorem MP_11_P_167 : MP_11 P_167 := by
  intro R _ _ H
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  obtain ⟨_, htorch⟩ := H M
  exact absurd (inferInstance : IsLocalRing (Localization.AtPrime M)) htorch.1

end DartLean
