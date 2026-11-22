module

public import DartLean.Slop.Rings.R_68.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_68.NonMinimalPrime
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # `R_68`: ring-property facts

Proofs of `P_m` facts about `R_68` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_68 (prm : R_68.Param) : P_1 (R_68 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- DART's recorded reason: *"The ring of real-valued continuous functions is always
semiprimitive."* This is a copy of `R_130_jacobson_eq` (`DartLean/Slop/Rings/R_130/Subsets.lean`),
whose proof uses no property of the underlying space at all: for `f` in the Jacobson radical,
pick `x` with `f x ≠ 0`; evaluation at `x` is a surjective ring hom onto the field `ℝ`, so its
kernel is a maximal ideal not containing `f`, and `Ring.jacobson_le_of_isMaximal` forces
`f x = 0`, a contradiction. -/
@[dart_ring_property]
theorem P_6_R_68 (prm : R_68.Param) : P_6 (R_68 prm) := by
  dsimp [P_6, R_68]
  rw [eq_bot_iff]
  intro f hf
  by_contra hf0
  obtain ⟨x, hx⟩ := not_forall.mp (fun h => hf0 (by ext y; simpa using h y))
  have hsurj : Function.Surjective (ContinuousMap.evalAlgHom ℝ ℝ x) :=
    fun r => ⟨ContinuousMap.const _ r, rfl⟩
  have hmax : (RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have hle := Ring.jacobson_le_of_isMaximal
    (RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom) hf
  rw [RingHom.mem_ker] at hle
  exact hx hle

end

section

/-! ### `RING_000068` is a Zorn ring (`PROP_000049`)

DaRT records `PROP_000049` for `RING_000068` as `has = true` — McGovern's Example 20 (Warren Wm.
McGovern, *Clean semiprime f-rings with bounded inversion*, Communications in Algebra **31**
(2003), no. 7, 3295–3304) produces "a potent `C(X)` which is not clean".

`P_49 = P_48 ∧ (J(R) is nil)`, and `C(X, ℝ)` is semiprimitive for *every* `X`
(`P_6_R_68`: evaluation at a point is a surjection onto the field `ℝ`, so its kernel is a maximal
ideal, and the Jacobson radical lies in all of them).  That makes the nil half vacuous and turns
`P_48` into: *every nonzero ideal contains a nonzero idempotent*.

For that, zero-dimensionality of `X` is exactly what is needed: given `0 ≠ f ∈ I`, pick `x₀` with
`f x₀ ≠ 0`, take a clopen `U ∋ x₀` inside the open set `{|f| > |f x₀|/2}`, and let `g` be `1/f` on
`U` and `0` off `U` — continuous because `U` is clopen.  Then `f * g` is the indicator of `U`: a
nonzero idempotent lying in `I`.  (`R_68.exists_idempotent_mul_of_ne_zero`.)
-/

/-- **`PROP_000049` ("Zorn") for `RING_000068`.** -/
@[dart_ring_property]
theorem P_49_R_68 (prm : R_68.Param.{u}) : P_49 (R_68 prm) := by
  have hjac : Ring.jacobson (R_68 prm) = ⊥ := P_6_R_68 prm
  refine ⟨?_, ?_⟩
  · intro I hI
    rw [hjac] at hI
    obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI fun x hx => by simpa using hcon x hx
    obtain ⟨g, hidem, hne⟩ :
        ∃ g : R_68 prm, IsIdempotentElem (f * g) ∧ f * g ≠ 0 :=
      R_68.exists_idempotent_mul_of_ne_zero (X := prm.X) prm.zeroDim hf0
    exact ⟨f * g, Ideal.mul_mem_right _ _ hfI, hidem, hne⟩
  · intro x hx
    rw [hjac, Submodule.mem_bot] at hx
    rw [hx]
    exact IsNilpotent.zero

end

section

universe u

/-! ### `RING_000068` is not coherent (`PROP_000087`)

Lemma CX (`R_68.sepZeroOne_of_coherent`): coherence of `C(X, ℝ)` separates the fibres
`{f = 0}`, `{f = 1}` of every `f` by clopen sets, which makes `βX` zero-dimensional
(`R_68.isTopologicalBasis_clopens_stoneCech_of_sepZeroOne`), contrary to the choice of `X`. -/

/-- **`PROP_000087` ("coherent") fails on the left for `RING_000068`.** -/
@[dart_ring_property]
theorem not_P_87_left_R_68 (prm : R_68.Param.{u}) : ¬ P_87.left (R_68 prm) := fun h =>
  R_68.not_sepZeroOne prm (R_68.sepZeroOne_of_coherent h)

/-- **`PROP_000087` ("coherent") fails on the right for `RING_000068`** (commutativity). -/
@[dart_ring_property]
theorem not_P_87_right_R_68 (prm : R_68.Param.{u}) : ¬ P_87.right (R_68 prm) := fun h =>
  not_P_87_left_R_68 prm (P_87.well_defined (RingEquiv.toOpposite (R_68 prm)).symm h)

end

section

universe u

/-! ### `RING_000068` is not a Jacobson ring (`PROP_000125`)

A minimal prime `P` strictly below another prime is not maximal; in `C(X, ℝ)` every prime lies in
a unique maximal ideal (Gelfand, Gillman–Jerison 2.11; `CXPrime.eq_of_isMaximal_of_le`), so the
Jacobson radical of `P` is that maximal ideal, not `P`
(`CXPrime.not_isJacobsonRing_of_not_isMaximal`). -/

/-- **`PROP_000125` ("Jacobson") fails for `RING_000068`.** -/
@[dart_ring_property]
theorem not_P_125_R_68 (prm : R_68.Param.{u}) : ¬ P_125 (R_68 prm) := by
  rintro ⟨_, h⟩
  have h' : IsJacobsonRing C(prm.X, ℝ) := h
  obtain ⟨P, hP, Q, hQ, hlt⟩ := R_68.exists_minimalPrimes_lt prm
  have : P.IsPrime := hP.1.1
  exact CXPrime.not_isJacobsonRing_of_not_isMaximal (P := P)
    (fun hmax => hlt.ne (hmax.eq_of_le hQ.ne_top hlt.le)) h'

end

section

universe u

/-! ### `RING_000068` is not catenary (`PROP_000131`)

Some minimal prime `P` lies strictly below a prime `Q` (`R_68.exists_minimalPrimes_lt`), and in
`C(X, ℝ)` no prime covers a minimal prime from below another prime
(`CXPrime.exists_isPrime_between`), so no finite saturated chain runs from `P` to `Q`. -/

/-- **`PROP_000131` ("catenary") fails for `RING_000068`.** -/
@[dart_ring_property]
theorem not_P_131_R_68 (prm : R_68.Param.{u}) : ¬ P_131 (R_68 prm) := by
  rintro ⟨_, h⟩
  have h' : IsCatenaryOrder (PrimeSpectrum C(prm.X, ℝ)) := h
  obtain ⟨P, hP, Q, hQ, hlt⟩ := R_68.exists_minimalPrimes_lt prm
  exact CXPrime.not_isCatenaryOrder_of_lt hP hlt h'

end

section

universe u

/-! ### `RING_000068` is not J-1 (`PROP_000141`)

In `C(X, ℝ)` the regular locus is exactly the set of minimal primes
(`CXPrime.mem_minimalPrimes_of_mem_regularLocus`, `CXPrime.mem_regularLocus_of_mem_minimalPrimes`).
With a minimal prime `P` strictly below a prime `Q` (`R_68.exists_minimalPrimes_lt`), every basic
open `D(f) ∋ P` contains a non-minimal prime (`Q`, or the prime between `P` and `Q` avoiding `f`
from `CXPrime.exists_isPrime_between`), so the regular locus is not open. -/

/-- **`PROP_000141` ("J-1") fails for `RING_000068`.** -/
@[dart_ring_property]
theorem not_P_141_R_68 (prm : R_68.Param.{u}) : ¬ P_141 (R_68 prm) := by
  rintro ⟨_, h⟩
  have h' : IsOpen (regularLocus C(prm.X, ℝ)) := h
  obtain ⟨P, hP, Q, hQ, hlt⟩ := R_68.exists_minimalPrimes_lt prm
  exact CXPrime.not_isOpen_regularLocus_of_lt hP hlt h'

end

section

/-- `C(X)` contains the constants `ℝ` (`X` is nonempty), so it is uncountable. -/
@[dart_ring_property]
theorem not_P_149_R_68 (prm : R_68.Param.{u}) : ¬ P_149 (R_68 prm) := by
  dsimp [P_149]
  intro h
  obtain ⟨x₀⟩ := prm.nonempty_X
  have hinj : Function.Injective (ContinuousMap.const prm.X : ℝ → R_68 prm) := by
    intro a b hab
    have := congrFun (congrArg DFunLike.coe hab) x₀
    simpa using this
  have hcr : Countable ℝ := @Function.Injective.countable _ _ h _ hinj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcr)

end

section

universe u

/-! ### `RING_000068` is not a UGP ring (`PROP_000157`)

`R_68.sepZeroOne_of_ugp`: if `C(X, ℝ)` has the unique generator property,
the fibres `{f = 0}`, `{f = 1}` of every `f` are separated by clopen sets (`a = (|φ| - 1/2)⁺` and
`b = s a` with `s = clamp(2φ)`, `φ = 1 - 2f`, generate the same ideal, and a unit `u` with
`a = u b` has `{u > 0}` clopen, containing `{f = 0}` and missing `{f = 1}`), which makes `βX`
zero-dimensional, contrary to the choice of `X`. -/

/-- **`PROP_000157` ("UGP ring") fails on the left for `RING_000068`.** -/
@[dart_ring_property]
theorem not_P_157_left_R_68 (prm : R_68.Param.{u}) : ¬ P_157.left (R_68 prm) := fun h =>
  R_68.not_sepZeroOne prm (R_68.sepZeroOne_of_ugp h)

/-- **`PROP_000157` ("UGP ring") fails on the right for `RING_000068`** (commutativity). -/
@[dart_ring_property]
theorem not_P_157_right_R_68 (prm : R_68.Param.{u}) : ¬ P_157.right (R_68 prm) := fun h =>
  not_P_157_left_R_68 prm (P_157.well_defined (RingEquiv.toOpposite (R_68 prm)).symm h)

end

end DartLean
