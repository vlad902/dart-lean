module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimZero
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.LocalProperties.Reduced

@[expose] public section

universe u

namespace DartLean

/-! # `T_100036` — Krull dimension `0` reaches the chain conditions


T_100036 proposes three rules; **two survive as DaRT rows**, and the third is withdrawn as redundant
(see "Subsumption" below) while keeping its Lean content:

| file | rule | theorem |
|------|------|---------|
| `LOG.yaml`   | commutative ∧ Noetherian (left or right) ∧ `dim = 0` ⟹ Artinian (left and right) | `T_100036` |
| `LOG_2.yaml` | commutative ∧ reduced ∧ `dim = 0` ⟹ von Neumann regular | `T_100036_2` |
| *(withdrawn)* | commutative ∧ domain ∧ `dim = 0` ⟹ field | `T_100036_3` |

`ring_dim_deduced("0",0,1)` is `DIM_000001`, the classical Krull dimension, formalized as
`ringClassicalKrullDim` (`DartLean/Slop/Dimension/ClassicalKrullDimension.lean`) exactly as in `T_544`;
`ringClassicalKrullDim_eq_ringKrullDim` identifies it with Mathlib's `ringKrullDim` once
commutativity is in hand.

## Strengthening: all three are equivalences

Each of the three rules is recorded below **both** in DaRT's proposed one-way shape and as an
`⟺` (`T_100036_iff`, `T_100036_2_iff`, `T_100036_3_iff`).

* `T_100036_iff` is Akizuki–Hopkins in full: for a nontrivial commutative ring,
  *Artinian ⟺ Noetherian ∧ `dim = 0`*.  Its `←` half is the rule recorded here; its `→` half is DaRT's
  existing `LOG_000544` (`T_544`) plus `LOG_000378`-style "Artinian ⟹ Noetherian", so recording
  the `⟺` DaRT-side adds nothing — but the
  mathematical content is an equivalence and is stated as one here.
* `T_100036_2_iff`: for a nontrivial commutative ring, *von Neumann regular ⟺ reduced ∧
  `dim = 0`* (Goodearl, Thm 1.16 (a)⟺(c)).
* `T_100036_3_iff`: *field ⟺ commutative ∧ domain ∧ `dim = 0`*, with **no** side hypotheses at
  all — `IsDomain` and `IsField` each carry `Nontrivial`.

**`Nontrivial` in the first two.**  The zero ring is Artinian, Noetherian, reduced and von
Neumann regular, but has no prime ideal at all, so its `ringClassicalKrullDim` is `⊥`, not `0`;
the `→` halves therefore need `[Nontrivial R]`.  The `←` halves (DaRT's own rules) do **not**:
`nontrivial_of_ringClassicalKrullDim_ne_bot` recovers `Nontrivial R` from the hypothesis
`ringClassicalKrullDim R = 0` itself, so `T_100036` and `T_100036_2` are stated with no added
hypothesis whatsoever beyond DaRT's.

## Sidedness

`ring_deduced("has",4,64)` is side code `4`, the repo's disjunctive convention
`P_64.left R ∨ P_64.right R`; `ring_deduced("has",1,63)` is side `1`,
`P_63.left R ∧ P_63.right R`.  Under commutativity `left_iff_right_of_isMulCommutative` collapses
both, so DaRT's cautious side-`4` hypothesis and side-`1` conclusion are each redundant *given*
`PROP_000001` — but they are transcribed literally, since the engine has no way to know that
before the rule fires.

## Citations

* **Rule 1** — Matsumura, *Commutative Ring Theory* (CUP 1989) = DaRT's `PUB_000062`:
  **Exercise 5.2, p. 37** (*"A zero-dimensional Noetherian ring is Artinian"*, solved in full on
  p. 289) is exactly the rule; **Theorem 3.2 (Y. Akizuki), p. 16** (*"An Artinian ring is
  Noetherian"*, with Matsumura's own remark that Hopkins rediscovered it in 1939 for
  noncommutative rings) and **§5 Example 2, p. 30** (*"An Artinian ring is zero-dimensional"*)
  are the converse halves of `T_100036_iff`.
* **Rule 2** — Goodearl, *Von Neumann Regular Rings* = DaRT's `PUB_000007`, **Theorem 1.16,
  p. 7** (page from the 1979 Pitman first edition; `PUB_000007`
  records the 1991 Krieger reprint, same theorem number): for a commutative ring, (a) regular ⟺
  (c) no nonzero nilpotents and every prime
  maximal.  The proof of `isVonNeumannRegular_of_isReduced_of_krullDimLE_zero` below is
  Goodearl's (c)⟹(b)⟹(a) route, localized at a maximal ideal.
* **Rule 3** — Matsumura `PUB_000062`, **§5 Example 3, p. 30**: *"A zero-dimensional integral
  domain is just a field."*  (Kept in the docstring only; the row is withdrawn, so there is no
  `CITE_3.yaml`.)

T_100036's survey text originally recorded these as needing *"none needed (standard)"*.  That was
wrong: Akizuki–Hopkins is a named theorem (Akizuki 1935 / Hopkins 1939), not an unfolding of
definitions, and the other two are real arguments as well.  Both surviving rows now carry a
`CITE*.yaml` pointing at an upstream DaRT publication.

## Subsumption — rule 3 is withdrawn as a DaRT row

`LOG.yaml` and `LOG_2.yaml` are both **new** to DaRT's rule base, each with **ring-table
impact 0**: every zero-dimensional cell in the table already has its
consequences entered by hand, so these rules halve the input cost going forward rather than
filling a blank today.

Rule 3, however, comes out **SUBSUMED** *once rule 2 is adopted* (it is `NEW` against DaRT's
base alone).  The engine's own derivation is

> `LOG_000065` domain ⟹ reduced; then **rule 2** gives von Neumann regular; `LOG_000063` domain ⟹
> strongly connected; `LOG_000192` strongly connected ∧ von Neumann regular ⟺ division ring;
> `LOG_000301` commutative ∧ division ring ⟺ field.

So the row is not recorded (no `LOG_3.yaml`), per the `T_100002` precedent (rules subsumed by a sibling are dropped).  The *mathematics*
is untouched: `T_100036_3` and `T_100036_3_iff` below are proved and kept, because `SUBSUMED`
says only that DaRT can already reach the conclusion, not that the fact is uninteresting — and
the `⟺` form is strictly more than DaRT's derivation gives.
-/

section Aux

variable {R : Type u}

/-- A ring with a prime two-sided ideal is nontrivial, so `ringClassicalKrullDim R = 0` (as
opposed to `⊥`) already forces `Nontrivial R`: over a subsingleton ring every two-sided ideal is
`⊤`, hence none is prime, hence `Order.krullDim` of the empty poset of primes is `⊥`. -/
theorem nontrivial_of_ringClassicalKrullDim_ne_bot [Ring R]
    (h : ringClassicalKrullDim R ≠ ⊥) : Nontrivial R := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hempty : IsEmpty {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
    ⟨fun P => P.property.1 (TwoSidedIdeal.one_mem_iff _ |>.mp
      (Subsingleton.elim (1 : R) 0 ▸ P.val.zero_mem))⟩
  exact h (Order.krullDim_eq_bot_iff.mpr hempty)

variable [CommRing R]

/-- **Every element of a prime ideal of a reduced zero-dimensional commutative ring is
annihilated by something outside that prime.**

This is Goodearl's (c) ⟹ (b) step (*Von Neumann Regular Rings*, Theorem 1.16, p. 7): the
localization `R_p` is reduced, local and still zero-dimensional, hence a field, so `a ∈ p` dies
in `R_p`. -/
theorem exists_notMem_mul_eq_zero_of_isReduced [IsReduced R] [Ring.KrullDimLE 0 R]
    {p : Ideal R} [p.IsPrime] {a : R} (ha : a ∈ p) : ∃ s ∉ p, s * a = 0 := by
  have hmin : p ∈ minimalPrimes R := p.mem_minimalPrimes_of_krullDimLE_zero
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p hmin _
  have hfield : IsField (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced
  have hnu : ¬ IsUnit (algebraMap R (Localization.AtPrime p) a) := fun hu =>
    (IsLocalization.AtPrime.isUnit_to_map_iff _ p a).mp hu ha
  have hz : algebraMap R (Localization.AtPrime p) a = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hne
    exact hnu ⟨⟨_, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩
  obtain ⟨⟨s, hs⟩, hsa⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) a).mp hz
  exact ⟨s, hs, hsa⟩

/-- **A reduced commutative ring of Krull dimension `0` is von Neumann regular.**

Goodearl, *Von Neumann Regular Rings*, Theorem 1.16 (c) ⟹ (a), p. 7.  Given `a`, the ideal
`(a) + Ann(a)` meets no maximal ideal `m`: `a ∈ m` would produce `s ∉ m` with `s * a = 0`, i.e.
`s ∈ Ann(a) ⊆ m`.  So `1 = a * r + z` with `z * a = 0`, and then `a = a * r * a`. -/
theorem isVonNeumannRegular_of_isReduced_of_krullDimLE_zero
    [IsReduced R] [Ring.KrullDimLE 0 R] : IsVonNeumannRegular R := by
  intro a
  have htop : Ideal.span {a} ⊔ (Ideal.span {a}).annihilator = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmp : m.IsPrime := hm.isPrime
    have ham : a ∈ m := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    obtain ⟨s, hs, hsa⟩ := exists_notMem_mul_eq_zero_of_isReduced (p := m) ham
    refine hs (hle (Ideal.mem_sup_right ?_))
    exact Submodule.mem_annihilator_span_singleton _ _ |>.mpr (by simpa [smul_eq_mul] using hsa)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hza : z * a = 0 := by
    simpa [smul_eq_mul] using Submodule.mem_annihilator_span_singleton _ _ |>.mp hz
  refine ⟨r, ?_⟩
  calc a = a * (r * a) + a * z := by rw [← mul_add, hyz, mul_one]
    _ = a * r * a := by rw [mul_comm a z, hza, add_zero, mul_assoc]

end Aux

variable {R : Type u} [Ring R]

/-! ## Rule 1 — Akizuki–Hopkins -/

/-- **T_100036, rule 1** (`T_100036/LOG.yaml`): *"ring is commutative AND ring is Noetherian on the
left or right AND has Krull dimension (classical) 0 `===>` ring is Artinian on the left and
right."*

Matsumura, *Commutative Ring Theory*, **Exercise 5.2, p. 37** (solution p. 289); the underlying
Mathlib lemma is `IsNoetherianRing.isArtinianRing_of_krullDimLE_zero`
(`@[stacks 00KH]`).  `Nontrivial R` follows from `ringClassicalKrullDim R = 0`. -/
@[dart_ring_theorem]
theorem T_100036 :
    P_1 R ∧ (P_64.left R ∨ P_64.right R) ∧ ringClassicalKrullDim R = 0 →
      P_63.left R ∧ P_63.right R := by
  rintro ⟨hcomm, hnoeth, hdim⟩
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : Nontrivial R := nontrivial_of_ringClassicalKrullDim_ne_bot (by rw [hdim]; simp)
  have _ : IsNoetherianRing R :=
    hnoeth.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hcomm').mpr h
  have _ : Ring.KrullDimLE 0 R := by
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero, ← ringClassicalKrullDim_eq_ringKrullDim]
    exact hdim
  have hart : P_63.left R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact ⟨hart, RingProperty.right_of_isMulCommutative hcomm' hart⟩

/-- **Strengthening of T_100036's rule 1 to an equivalence** — Akizuki–Hopkins for commutative rings:
*Artinian `⟺` Noetherian `∧` Krull dimension `0`*.

`→` is Matsumura Theorem 3.2 (Akizuki), p. 16, together with §5 Example 2, p. 30 (equivalently
DaRT's own `LOG_000544`, `T_544`); `←` is Exercise 5.2, p. 37, i.e. `T_100036`.
`[Nontrivial R]` is needed only for `→`: the zero ring is Artinian with
`ringClassicalKrullDim = ⊥`. -/
theorem T_100036_iff [Nontrivial R] (hcomm : P_1 R) :
    (P_63.left R ∧ P_63.right R) ↔
      (P_64.left R ∧ P_64.right R) ∧ ringClassicalKrullDim R = 0 := by
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨fun ⟨hart, _⟩ => ?_, fun ⟨hnoeth, hdim⟩ => T_100036 ⟨hcomm, Or.inl hnoeth.1, hdim⟩⟩
  have _ : IsArtinianRing R := hart
  have hnoeth : P_64.left R := inferInstanceAs (IsNoetherianRing R)
  exact ⟨⟨hnoeth, RingProperty.right_of_isMulCommutative hcomm' hnoeth⟩,
    ringClassicalKrullDim_eq_zero_of_isArtinianRing R⟩

/-! ## Rule 2 — von Neumann regularity -/

/-- **T_100036, rule 2** (`T_100036/LOG_2.yaml`): *"ring is commutative AND ring is reduced AND has
Krull dimension (classical) 0 `===>` ring is von Neumann regular."*

Goodearl, *Von Neumann Regular Rings*, **Theorem 1.16 (c) ⟹ (a), p. 7**. -/
@[dart_ring_theorem]
theorem T_100036_2 :
    P_1 R ∧ P_10 R ∧ ringClassicalKrullDim R = 0 → P_14 R := by
  rintro ⟨hcomm, hred, hdim⟩
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsReduced R := hred
  have _ : Nontrivial R := nontrivial_of_ringClassicalKrullDim_ne_bot (by rw [hdim]; simp)
  have _ : Ring.KrullDimLE 0 R := by
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero, ← ringClassicalKrullDim_eq_ringKrullDim]
    exact hdim
  exact isVonNeumannRegular_of_isReduced_of_krullDimLE_zero

/-- **Strengthening of T_100036's rule 2 to an equivalence** (Goodearl, *Von Neumann Regular Rings*,
Theorem 1.16 (a) ⟺ (c), p. 7): for a nontrivial commutative ring, *von Neumann regular `⟺`
reduced `∧` Krull dimension `0`*.

`→` is `isReduced_of_mul_comm_of_vonNeumannRegular` together with
`ringKrullDim_eq_zero_of_isVonNeumannRegular`. -/
theorem T_100036_2_iff [Nontrivial R] (hcomm : P_1 R) :
    P_14 R ↔ P_10 R ∧ ringClassicalKrullDim R = 0 := by
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨fun hreg => ⟨isReduced_of_mul_comm_of_vonNeumannRegular (fun a b => mul_comm a b) hreg,
    ?_⟩, fun ⟨hred, hdim⟩ => T_100036_2 ⟨hcomm, hred, hdim⟩⟩
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_eq_zero_of_isVonNeumannRegular hreg

/-! ## Rule 3 — zero-dimensional domains -/

/-- **T_100036, rule 3** (*withdrawn as a DaRT row* — subsumed by rule 2 plus `LOG_000063`/`065`/`192`/
`301`; see the header): *"ring is commutative AND ring is domain AND has Krull dimension
(classical) 0 `===>` ring is field."*

Matsumura, *Commutative Ring Theory*, **§5 Example 3, p. 30**: *"A zero-dimensional integral
domain is just a field."*  In a domain `(0)` is prime; dimension `0` makes it maximal. -/
theorem T_100036_3 : P_1 R ∧ P_8 R ∧ ringClassicalKrullDim R = 0 → P_54 R := by
  rintro ⟨hcomm, hdom, hdim⟩
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  have _ : Ring.KrullDimLE 0 R := by
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero, ← ringClassicalKrullDim_eq_ringKrullDim]
    exact hdim
  exact Ring.KrullDimLE.isField_of_isDomain

/-- **Strengthening of T_100036's rule 3 to an equivalence**, with **no** added hypothesis: `IsDomain`
and `IsField` both carry `Nontrivial`, so the trivial ring is excluded on both sides. -/
theorem T_100036_3_iff : P_1 R ∧ P_8 R ∧ ringClassicalKrullDim R = 0 ↔ P_54 R := by
  refine ⟨T_100036_3, fun hfield => ?_⟩
  have hfield' : IsField R := hfield
  have hmc : IsMulCommutative R := ⟨⟨hfield'.mul_comm⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  let _ : Field R := hfield'.toField
  refine ⟨hmc, inferInstanceAs (IsDomain R), ?_⟩
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_eq_zero_of_isField hfield'

end DartLean
