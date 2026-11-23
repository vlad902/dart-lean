module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_146.Meta
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.RingProperties.P_45.Meta
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_127
public import DartLean.Slop.RingTheorems.T_130
public import DartLean.Slop.RingTheorems.T_567
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

namespace DartLean

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000049`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_49` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_49 : MP_7 P_49 := by
  dsimp [MP_7, P_49, RingProperty.left]
  intro R _ e he h
  obtain ⟨h48, hnil⟩ := h
  refine ⟨MP_7_P_48 he h48, fun q hq ↦ ?_⟩
  exact (Corner.isNilpotent_coe_iff he).1 (hnil q.val ((mem_corner_jacobson_iff he).1 hq))

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000049`).

`P_49` is `P_48` (semipotent) together with "`J(R)` is nil".  The first conjunct is `MP_7_P_48`
(`DartLean/Slop/RingProperties/P_48/Meta.lean`), the second is the `P_22` argument:
`J(eRe) = e J(R) e` (`mem_corner_jacobson_iff`) and nilpotence in the corner is nilpotence in `R`
(`Corner.isNilpotent_coe_iff`).  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_49 : MP_8 P_49 := MP_8_of_MP_7 MP_7_P_49

/-! ### Localizations (`MP_9`) — **REFUTED**

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000049`).  **`MP_9 P_49` is false**: a localization of a commutative Zorn ring need not be a
Zorn ring.  (Two dead ends are kept at the bottom of this note.)

**Witness — "eventually polynomial" rational sequences.**  Inside `∏_{n∈ℕ} ℚ` put

  `R := {f : ℕ → ℚ | ∃ p ∈ ℚ[y], f n = p n for all but finitely many n}`,

equivalently `R = ι(ℚ[y]) + ⨁_{n∈ℕ} ℚ`, where `ι p = (p 0, p 1, p 2, …)`.  This is a subring of
`∏_ℕ ℚ` (`⨁_ℕ ℚ` is an ideal of the product, and `ι` is a ring map), and it is *reduced*.

* **`R` is a commutative Zorn ring.**  `J(R) = 0`: each evaluation `f ↦ f n` is onto `ℚ`, so
  `𝔪_n := {f | f n = 0}` is maximal and `⋂_n 𝔪_n = 0`.  So the nil-radical clause of `P_49` is
  vacuous, and `P_48` (semipotent) is "every nonzero ideal contains a nonzero idempotent": given
  `f ≠ 0` pick `n` with `f n ≠ 0`; then `χ_{n}` is a nonzero idempotent of `R` (it is finitely
  supported, hence eventually the zero polynomial) and `χ_{n} = f · (f n)⁻¹ χ_{n} ∈ f·R`.  This
  is the *general* mechanism already noted in the dead-end analysis below: **any subring of a
  product of fields containing all finitely supported functions is Zorn.**
* **`S := {χ_{[m,∞)} : m ∈ ℕ}`**, the tails, is a submonoid of `R` (each tail is eventually `1`,
  and `χ_{[m,∞)}·χ_{[m',∞)} = χ_{[max m m',∞)}`) consisting of **idempotents**.
* **`S⁻¹R ≅ ℚ[y]`.**  Localizing at an idempotent `e` gives `R/l(e)`, and
  `l(χ_{[m,∞)}) = {f | supp f ⊆ [0,m)}`, so `S⁻¹R = R/⋃_m l(χ_{[m,∞)}) = R/(⨁_ℕ ℚ)`; and
  `f ↦ (its eventual polynomial)` is a surjection `R ↠ ℚ[y]` with kernel exactly the finitely
  supported functions (a polynomial vanishing at almost every `n ∈ ℕ` is `0`).  In particular
  `Nontrivial (Localization S)` holds, so `MP_9`'s guard is satisfied.
* **`ℚ[y]` is not Zorn.**  `J(ℚ[y]) ⊆ ⋂_{a∈ℚ} (y − a) = 0` is nil, so the failure is entirely in
  the `P_48` clause: `(y) ⊄ 0` contains no nonzero idempotent, `ℚ[y]` being a domain whose only
  idempotents are `0, 1` and `1 ∉ (y)`.

So `P_49.left R` holds and `P_49.left (Localization S)` fails.  The `D = ℤ` instance of this engine is
`R_96 = R(ℚ, ℤ)` localized at `tail⁻¹{1}`, with `S⁻¹R_96 ≅ ℤ`.  Nothing in the literature was
needed — the witness is elementary and self-contained.

**Why this evades every family previously ruled out.**  The reduction below is the right one:
with `K := ker(R → T)` one always has `R/K ↪ T` with `S̄` non-zero-divisors, so `MP_9 P_49` is
exactly "is `R/K` Zorn?", and iterating the Zorn property produces an infinite orthogonal family
of idempotents inside `K` whenever it fails.  Here `K = ⨁_ℕ ℚ` **is** the span of an infinite
orthogonal family of idempotents, and `R` carries no idempotent outside it other than the
cofinite ones — precisely the "idempotents far from `S`" that such a witness needs.  The
general engine: *for any commutative ring `D` admitting a family of ring maps `ev_n : D → k_n`
to fields that is jointly injective and with no nonzero `d` vanishing at almost every `n`, the
ring `ι(D) + ⨁_n k_n ⊆ ∏_n k_n` is Zorn and has `D` as a localization.*  Take `D` to be any
non-Zorn ring of that shape (`ℚ[y]`, `ℤ`, `k[y]`, …).

---

**Dead ends.**  One route read: *`MP_9 P_49` holds if every
commutative Zorn ring is π-regular* (then `surjective_algebraMap_localization_of_forall_pow_eq`
makes the structure map onto and Zorn-ness is quotient-stable).  The premise is **false**, and
**DART's own ring table already refutes it**: `PROP_000049` (Zorn) true together with
`PROP_000046` (π-regular) false and `PROP_000001` (commutative) true holds for
`RING_000151` (the adeles `𝔸_ℚ`), `RING_000068` (McGovern's commutative Zorn ring that isn't
clean), `RING_000095` and `RING_000096`.  An elementary self-contained witness in the same family:

> **A commutative Zorn ring need not be π-regular.**  Let `B ⊆ ∏_ℕ ℚ` be the `ℚ`-subalgebra of all
> functions `ℕ → ℚ` with *finite image*, and let `R := B[x] ⊆ ∏_ℕ ℚ` where `x := (1,2,3,…)`, i.e.
> `R = {n ↦ ∑_{i≤d} c_i(n)·nⁱ : c_i ∈ B}`.  `R` is reduced, so by the commutative criterion below
> it is Zorn as soon as every nonzero `f` has an idempotent multiple — and it does: pick `n₀` with
> `f(n₀) ≠ 0`, then `f · (f(n₀)⁻¹ χ_{n₀}) = χ_{n₀}`. But `x` is a non-zero-divisor and is not a unit
> (`n ↦ 1/n` has infinite image, and on an infinite set where all the `c_i` are constant it would
> have to agree with a fixed polynomial), so `xⁿ ∉ (xⁿ⁺¹)` for every `n`: `R` is not π-regular.

A commutative ring is Zorn iff every non-nilpotent element has a nonzero idempotent multiple
(nilpotents lie in `J(R)`, which is then nil). With `K := ker (R → T)`, `T := S⁻¹R` this gives:

  `MP_9 P_49` ⟺ for every commutative Zorn `R`, every `S`, and every `a ∈ R` with `aⁿ ∉ K` for
  all `n`, **some idempotent of `a·R` survives in `T`** (i.e. is not `S`-torsion),

which the witness above defeats with `a = 1`.  Families checked and ruled out along the way:
`k·1 + ⨁ₙ k[t]/(t^{dₙ})` and the "eventually a fixed polynomial" subring of `∏ₙ k[t]/(t^{n+1})`;
the Boolean pair `∏_ℕ 𝔽₂ ↠ P(ℕ)/fin` (both sides von Neumann regular, hence Zorn);
**connected Zorn rings** (no nontrivial idempotents forces `R` local with nil maximal ideal, and
then every admissible `S` consists of units); and **`C(X, ℝ)` for `X` compact zero-dimensional**
(any clopen `V ⊆ {a ≠ 0} ∩ {s ≠ 0}` gives an idempotent `χ_V ∈ a·R` that is not `S`-torsion).
The successful witness differs from the last two in exactly one way: its idempotent Boolean
algebra is only `finite/cofinite`, so the "support of `S`" is *not* clopen in it.
-/

universe u

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000049`).

`P_49 = P_48 ∧ (J(R) nil)` splits along exactly this fault line: the `I₀` conjunct is
stable under **arbitrary** products (`P_48_pi`, `P_146/Meta.lean` — only one coordinate of the
ideal is ever needed), while the nil-radical conjunct is `P_22`'s predicate, which needs a
*uniform* nilpotency degree and therefore survives finite products only. -/

/-- **Finite products — TRUE.**  The `I₀` conjunct is `P_48_pi` (arbitrary products);
the nil conjunct is `MP_5_P_22`'s argument — an element of `J(∏ᵢRᵢ) = ∏ᵢJ(Rᵢ)`
(`PiIdeal.jacobson_pi`) is nilpotent in every coordinate, and over a finite index type the sup of
the finitely many degrees works (`PiNilIndex.isNilpotent_pi_of_finite`). -/
@[dart_metaproperty]
theorem MP_5_P_49 : MP_5.{u} P_49 := by
  classical
  dsimp [MP_5, P_49, RingProperty.left]
  intro ι _ _ R _ h
  refine ⟨P_48_pi R fun i => (h i).1, ?_⟩
  intro x hx
  rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hx
  exact PiNilIndex.isNilpotent_pi_of_finite fun i => (h i).2 (x i) (hx i)

/-! ## Quotients (`MP_4`) — **REFUTED**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000049`).  **A homomorphic image of a Zorn ring need not be a Zorn ring.**

**Same witness as `not_MP_10_P_49` (`P_49/MetaRefutations.lean`), with the centre replaced by a
quotient**:
`R := F + ℤ·1 ⊆ End_ℚ(V)` (`V` of countably infinite `ℚ`-dimension, `F` the finite-rank ideal),
and `I := F`, which is a proper two-sided ideal with

  `R ⧸ F ≅ ℤ = ` DART's **`RING_000001`**.

* `R` is Zorn: it is semipotent (every nonzero left ideal contains a nonzero idempotent — for
  `0 ≠ x` pick `v`, `λ` with `λ(x v) = 1`; the rank-one map `ψ = λ(·)v ∈ F` makes `ψ x ∈ R x`
  a nonzero idempotent) and `J(R) = 0`, so the "`J(R)` is nil" clause is vacuous.
* `ℤ` is not Zorn: `J(ℤ) = 0` is nil, but `2ℤ ⊄ J(ℤ)` contains no nonzero idempotent, so the
  `P_48` clause fails.  DART records `PROP_000049` **false** on `RING_000001`.

So the failure is inherited verbatim from `MP_4 P_48`, and it lands in the *`P_48` clause*, not in
the nil clause — the mirror image of the `MP_1`/`MP_2`/`MP_6` situation for this property, where
`P_48` is stable and the nil clause is what breaks.  Both endpoints are DART-recorded; the
generalized engine ("`A + F` is semipotent, semiprimitive and Zorn for *any* `A ⊆ End_k(V)` with
`A ∩ F = 0`, and `(A + F) ⧸ F ≅ A`") gives the same failure for other `A`.

No Lean theorem, per the repo's convention for refutations. -/

/-- **`MP_11` (locality) holds for `P_49`** (Zorn), DART-unrecorded.  A Zorn stalk is
local with nil radical (`T_130`), hence strongly π-regular (`T_567`); strong π-regularity is
stalk-local (`MP_11_P_45`), and strongly π-regular ⟹ π-regular ⟹ Zorn (`T_125`, `T_127`).  (A
commutative Zorn ring need not have Krull dimension `0` — `R_96 = R(ℚ, ℤ)` — but a ring all of
whose *stalks* are Zorn does.) -/
@[dart_metaproperty]
theorem MP_11_P_49 : MP_11.{u} P_49 := by
  intro R _ _ H
  refine T_127 (T_125 (MP_11_P_45 (R := R) fun 𝔭 _ => T_567 ⟨?_, (T_130.mp (H 𝔭)).2⟩))
  exact (inferInstance : IsLocalRing (Localization.AtPrime 𝔭))

end DartLean
