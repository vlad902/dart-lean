module

public import DartLean.Slop.Products.PiCentralIdempotent
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

universe u

namespace DartLean

/-!
# `MP_5`/`MP_6` for the domain/valuation family

DART-unrecorded infrastructure for `MP_5` ("stable under finite products")
and `MP_6` ("stable under arbitrary products").

A product `∏_{i ∈ ι} R_i` of two or more nontrivial rings carries the coordinate idempotent
`e = Pi.single i 1`, which is central, idempotent, and different from both `0` and `1`
(`DartLean/Slop/Products/PiCentralIdempotent.lean`).  This was exploited to kill the
*indecomposability* family.  This file adds the three further obstructions such an `e` produces,
which between them settle the domain/valuation family:

* **not a domain** (`not_isDomain_of_idempotent`): `e·(1 - e) = 0` with both factors nonzero.
  This kills every property whose predicate literally contains `IsDomain` — `P_160` (DVR) and
  `P_161` (complete DVR).
* **the ideal `Ae` is finitely generated but not free** (`not_free_span_of_central_idempotent`):
  `1 - e` annihilates `Ae`, and no nonzero ring element annihilates a nonzero free module.  This
  kills the "f.g. (or all) ideals are free" family — `P_15` (semifir) and `P_93` (fir).
* **the pre-valuation condition fails** (`not_preValuationRing_of_idempotent`): neither
  `e = (1-e)·c` nor `(1-e) = e·c` can hold, by multiplying through by `e` resp. `1 - e`.
  This kills `P_173` (valuation ring), whose predicate — unlike `P_160`/`P_161` — does *not*
  bake in `IsDomain`, so the first mechanism does not apply to it.

None of the three needs an infinite index set, so `MP_5` already fails at `|ι| = 2` and `MP_6`
follows by contraposing the generic bridge `MP_5_of_MP_6` (`not_MP_6_of_not_MP_5`).

The witness layer reuses `PiPairWitness = ℚ × ℚ` and its coordinate idempotent
`pairIdem`; the two DVR properties additionally need a witness ring that is a DVR *and* lives in
`Type u`, supplied here as `QPowerSeries = (ULift ℚ)⟦X⟧`.
-/

namespace PiDomainObstruction

/-! ## The three obstructions from a nontrivial idempotent -/

section Obstructions

variable {A : Type u} [Ring A] {e : A}

/-- **A ring with an idempotent other than `0` and `1` is not a domain.**  `e·(1 - e) = 0` and
both factors are nonzero. -/
theorem not_isDomain_of_idempotent (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ IsDomain A := by
  intro _
  rcases mul_eq_zero.mp (IsIdempotentElem.mul_one_sub_self he) with h | h
  · exact h0 h
  · exact h1 (sub_eq_zero.mp h).symm

/-- **A ring with an idempotent other than `0` and `1` is not a `PreValuationRing`.**  Mathlib's
condition, applied to `a = e` and `b = 1 - e`, asks for a `c` with `e * c = 1 - e` or
`(1 - e) * c = e`.  In the first case multiply on the left by `e`: the left-hand side becomes
`(e * e) * c = e * c = 1 - e` and the right-hand side `e * (1 - e) = 0`, so `1 - e = 0`.  The
second case is symmetric (multiply on the left by `1 - e`) and gives `e = 0`.

No centrality is needed. -/
theorem not_preValuationRing_of_idempotent (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ PreValuationRing A := by
  intro hv
  obtain ⟨c, hc | hc⟩ := hv.cond e (1 - e)
  · -- `e * c = 1 - e`; multiply by `e` on the left.
    have h : e * (e * c) = e * (1 - e) := by rw [hc]
    rw [← mul_assoc, he.eq, hc, IsIdempotentElem.mul_one_sub_self he] at h
    exact h1 (sub_eq_zero.mp h).symm
  · -- `(1 - e) * c = e`; multiply by `1 - e` on the left.
    have h : (1 - e) * ((1 - e) * c) = (1 - e) * e := by rw [hc]
    rw [← mul_assoc, he.one_sub.eq, hc, IsIdempotentElem.one_sub_mul_self he] at h
    exact h0 h

/-- **In a nonzero free module, no nonzero ring element annihilates everything.**  Evaluate the
basis coordinate of `r • b i` at `i`. -/
theorem eq_zero_of_smul_eq_zero_of_free {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Free A M] [Nontrivial M] {r : A} (h : ∀ m : M, r • m = 0) : r = 0 := by
  classical
  obtain ⟨i⟩ := (Module.Free.chooseBasis A M).index_nonempty
  have := congrArg (fun x => (Module.Free.chooseBasis A M).repr x i) (h ((Module.Free.chooseBasis A M) i))
  simpa using this

/-- **For a central idempotent `e ∉ {0, 1}` the principal left ideal `Ae` is not free.**
Every element of `Ae` is `a * e`, and `(1 - e) * (a * e) = a * e - a * e * e = 0` by centrality,
so the nonzero element `1 - e` annihilates the nonzero module `Ae`, which
`eq_zero_of_smul_eq_zero_of_free` forbids for a free module. -/
theorem not_free_span_of_central_idempotent (he : IsIdempotentElem e)
    (hc : ∀ x : A, e * x = x * e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ Module.Free A ↥(Ideal.span ({e} : Set A)) := by
  intro _
  have : Nontrivial ↥(Ideal.span ({e} : Set A)) :=
    ⟨⟨⟨e, Ideal.mem_span_singleton_self e⟩, 0, by simpa using h0⟩⟩
  have hann : ∀ m : ↥(Ideal.span ({e} : Set A)), (1 - e) • m = 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    apply Subtype.ext
    change (1 - e) * (a * e) = 0
    have hae : e * (a * e) = a * e := by rw [← mul_assoc, hc a, mul_assoc, he.eq]
    rw [sub_mul, one_mul, hae, sub_self]
  exact h1 (sub_eq_zero.mp (eq_zero_of_smul_eq_zero_of_free hann)).symm

/-- The principal ideal `Ae` is finitely generated (by `{e}`). -/
theorem fg_span_singleton (a : A) : (Ideal.span ({a} : Set A)).FG :=
  ⟨{a}, by simp⟩

end Obstructions

/-! ## Products of two or more nontrivial rings -/

/-- **A product of at least two nontrivial rings is never a domain.**  The coordinate idempotent
`e = Pi.single i 1` satisfies `e·(1 - e) = 0` with `e ≠ 0` (coordinate `i`) and `1 - e ≠ 0`
(coordinate `j`). -/
theorem not_isDomain_pi {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)] [∀ i, Nontrivial (R i)]
    {i j : ι} (hij : i ≠ j) : ¬ IsDomain (∀ i, R i) := by
  classical
  exact not_isDomain_of_idempotent (isIdempotentElem_piSingle_one i)
    (piSingle_one_ne_zero i) (piSingle_one_ne_one hij.symm)

/-- **Generic `MP_5` refutation for any property whose predicate forces `IsDomain`.**  Given a
single nontrivial witness ring `W` satisfying the property, the square `W × W` would have to
satisfy it too, hence be a domain — which `not_isDomain_pi` forbids.

This is the domain-flavoured analogue of `PiLocalObstruction.not_MP_5_of_isLocalRing`
(`DartLean/Slop/Framework/LocalFamilyProducts.lean`); note that the witness ring is a *parameter*, since
the two DART properties needing it (`P_160`, `P_161`) are not satisfied by any field. -/
theorem not_MP_5_of_isDomain {P : RingProperty}
    (hdom : ∀ {A : Type u} [Ring A], P.left A → IsDomain A)
    (W : Type u) [Ring W] [Nontrivial W] (hW : P.left W) : ¬ MP_5.{u} P := by
  intro h
  have hP : P.left (∀ _ : PairIndex.{u}, W) := h (fun _ => W) (fun _ => hW)
  exact not_isDomain_pi (fun _ : PairIndex.{u} => W)
    (i := ULift.up 0) (j := ULift.up 1) (by simp) (hdom hP)

/-- `MP_6` version of `not_MP_5_of_isDomain`, via the bridge `MP_5_of_MP_6`. -/
theorem not_MP_6_of_isDomain {P : RingProperty}
    (hdom : ∀ {A : Type u} [Ring A], P.left A → IsDomain A)
    (W : Type u) [Ring W] [Nontrivial W] (hW : P.left W) : ¬ MP_6.{u} P :=
  fun h => not_MP_5_of_isDomain hdom W hW (MP_5_of_MP_6 h)

/-! ## The two-fold witness `ℚ × ℚ` -/

/-- `ℚ × ℚ` is not a domain. -/
theorem not_isDomain_piPairWitness : ¬ IsDomain PiPairWitness.{u} :=
  not_isDomain_of_idempotent pairIdem_isIdempotentElem pairIdem_ne_zero pairIdem_ne_one

/-- `ℚ × ℚ` is not a pre-valuation ring: `(1,0)` and `(0,1)` have no common divisibility. -/
theorem not_preValuationRing_piPairWitness : ¬ PreValuationRing PiPairWitness.{u} :=
  not_preValuationRing_of_idempotent pairIdem_isIdempotentElem pairIdem_ne_zero pairIdem_ne_one

/-- The f.g. ideal `(1,0)·(ℚ × ℚ) = ℚ × 0` of `ℚ × ℚ` is not free. -/
theorem not_free_span_pairIdem :
    ¬ Module.Free PiPairWitness.{u} ↥(Ideal.span ({pairIdem.{u}} : Set PiPairWitness.{u})) :=
  not_free_span_of_central_idempotent pairIdem_isIdempotentElem pairIdem_central
    pairIdem_ne_zero pairIdem_ne_one

/-- The ideal used by `not_free_span_pairIdem` is finitely generated. -/
theorem fg_span_pairIdem : (Ideal.span ({pairIdem.{u}} : Set PiPairWitness.{u})).FG :=
  fg_span_singleton _

/-! ## A discrete valuation ring in `Type u`

`P_160`/`P_161` are not satisfied by any field (Mathlib's `IsDiscreteValuationRing` demands
`maximalIdeal ≠ ⊥`), so `QWitness` does not serve as a positive witness for them.
`(ULift ℚ)⟦X⟧` does, and — unlike `ℤ_[p]` — it already lives in `Type u` without any
universe-lifting of instances, since `PowerSeries R : Type u` whenever `R : Type u`. -/

/-- Formal power series over `ULift ℚ`: a complete discrete valuation ring in `Type u`. -/
abbrev QPowerSeries : Type u := PowerSeries (ULift.{u} ℚ)

instance : IsAdicComplete (IsLocalRing.maximalIdeal QPowerSeries.{u}) QPowerSeries.{u} := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

end PiDomainObstruction

end DartLean
