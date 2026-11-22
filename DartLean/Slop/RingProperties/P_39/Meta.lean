module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesIdempotent
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_39` (orthogonally finite)

DART records `MP_3` (subrings) and `MP_10` (center, via the generic `MP_10_of_MP_3` bridge). -/

/-- **Subrings.** If `S : Subring R` had an infinite family `e : ℕ → S` of nonzero orthogonal
idempotents, pushing it through the (injective) inclusion `S.subtype : S →+* R` gives an infinite
family of nonzero orthogonal idempotents in `R` (`OrthogonalIdempotents.map` for orthogonality/
idempotence, `S.subtype_injective` plus `map_zero` for nonzero-ness), contradicting `R`'s
orthogonal finiteness. -/
@[dart_metaproperty]
theorem MP_3_P_39 : MP_3 P_39 := by
  dsimp [MP_3, P_39, RingProperty.left]
  intro R _ S hR
  rintro ⟨e, he, hne⟩
  refine hR ⟨S.subtype ∘ e, he.map S.subtype, fun n hn => hne n ?_⟩
  simp only [Function.comp_apply] at hn
  exact S.subtype_injective (by rw [hn, map_zero])

@[dart_metaproperty]
theorem MP_10_P_39 : MP_10 P_39 := MP_10_of_MP_3 MP_3_P_39

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000039`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_39` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_39 : MP_7 P_39 := by
  dsimp [MP_7, P_39, RingProperty.left]
  intro R _ e he h
  rintro ⟨f, hf, hne⟩
  refine h ⟨fun n ↦ (f n).val, ⟨fun n ↦ congrArg Subtype.val (hf.idem n), ?_⟩,
    fun n hn ↦ hne n (Corner.val_inj he hn)⟩
  intro i j hij
  exact congrArg Subtype.val (hf.ortho hij)

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000039`).

A countable family of nonzero orthogonal idempotents of `eRe` *is* one in `R`: idempotence,
orthogonality and nonvanishing are all statements about `*` and `0`, which the corner inherits
verbatim.  So orthogonal finiteness of `R` forbids one in `eRe` too.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_39 : MP_8 P_39 := MP_8_of_MP_7 MP_7_P_39

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000039`).  This is the textbook finite/infinite split.
-/

/-- **Finite products — TRUE.**  Suppose `e : ℕ → ∀ i, R i` is an infinite family of nonzero
pairwise-orthogonal idempotents of a *finite* product.  Each `e n` is nonzero, so it has a nonzero
coordinate `c n`; since `ι` is finite and `ℕ` is infinite, some coordinate `i` occurs infinitely
often (`Finite.exists_infinite_fiber`).  Restricting `e` along an injection `ℕ ↪ c⁻¹{i}` and
evaluating at `i` produces an infinite family of nonzero orthogonal idempotents in the single
factor `R i` — idempotency and orthogonality are checked coordinatewise — contradicting that
factor's own orthogonal finiteness. -/
@[dart_metaproperty]
theorem MP_5_P_39 : MP_5.{u} P_39 := by
  dsimp [MP_5, P_39, RingProperty.left]
  intro ι _ _ R _ hR
  rintro ⟨e, he, hne⟩
  choose c hc using fun n : ℕ => Function.ne_iff.mp (hne n)
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
  have : Infinite (c ⁻¹' {i}) := hi
  set g := Infinite.natEmbedding (c ⁻¹' {i}) with hg
  have hidx : ∀ k : ℕ, c ((g k : ℕ)) = i := fun k => (g k).property
  have hinj : Function.Injective (fun k : ℕ => ((g k : ℕ))) := fun k l hkl =>
    g.injective (Subtype.ext hkl)
  refine hR i ⟨fun k => e ((g k : ℕ)) i, ⟨fun k => ?_, fun k l hkl => ?_⟩, fun k => ?_⟩
  · exact congrFun (he.idem ((g k : ℕ))) i
  · exact congrFun (he.ortho (fun h => hkl (hinj h))) i
  · have := hc ((g k : ℕ))
    rw [hidx k] at this
    simpa using this

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000039`).  **Both are false**, and the witness is a ring DART already owns.

**The witness: `RING_000035`, Shepherdson's domain.**  Shepherdson, *Inverses and zero-divisors in
matrix rings*, Proc. London Math. Soc. (2) **51** (1951) 71–85, constructs (see Lam, *Lectures on
Modules and Rings*, GTM 189, **Exercise (1.18)**, p. 19 for the presentation) the `k`-algebra
`R = k⟨s, t, u, v, w, x, y, z⟩` modulo the four relations spelled out by `A B = I₂` for
`A = !![s, u; t, v]`, `B = !![w, x; y, z]`.  `R` is a **domain**, yet `B A ≠ I₂`, so `M₂(R)` is
**not Dedekind-finite**.

**Why that refutes `MP_2`.**  Orthogonal finiteness — Nicholson–Yousif's *I-finite*, Lam's
"no infinite set of nonzero orthogonal idempotents" — sits at the bottom of Lam's hierarchy of
twenty finiteness conditions: it is equivalent to ACC on right direct summands and to DCC on left
direct summands (LMR **(6.59)**), and it *implies* Dedekind-finiteness (LMR **(6.60)(2)**, by
Jacobson's observation that `a b = 1 ≠ b a` makes `eᵢ = bⁱ (1 - b a) aⁱ` an infinite orthogonal
family of nonzero idempotents — formalized below as `exists_orthogonalIdempotents_of_mul_eq_one`).
A domain trivially satisfies `P_39` (no two nonzero elements multiply to `0`), so
`P_39 R` holds and `P_39 (M₂ R)` fails.  Lam states exactly this consequence in §6F, p. 233:
*"In contrast to (6.61), `ACC_rv` does not go up to matrix rings … Shepherdson's example of a
domain `R` for which `S = M₂(R)` is not Dedekind-finite.  By (6.60), `S` does not satisfy any of
the 20 finiteness conditions in (6.54)–(6.58)."*  `MP_1` then fails through the generic bridge
`MP_2_of_MP_1`.

**Row shape.**  `P_39` therefore joins `P_147` in the unusual class **`MP_3`/`MP_7`/`MP_8`
TRUE but `MP_1`/`MP_2` FALSE**: orthogonal finiteness is inherited by *subrings* and by *corners*
(both immediate, since the condition is a first-order statement about `*` and `0` — Lam makes the
subring remark on p. 233), yet it is not a Morita invariant.  It is the cleanest known example of a
"finiteness condition" that survives passage to smaller rings but not to matrix rings.

**Formalization status.**  The generic reduction is below
(`not_MP_2_P_39_of_matrix_mul_eq_one`, `matrix_mul_eq_one_comm_of_MP_2_P_39`); instantiated at
Shepherdson's ring `RING_000035` (now formalized, `DartLean/Slop/Rings/R_35/`) it closes both cells
unconditionally: `not_MP_2_P_39`/`not_MP_1_P_39` in
`DartLean/Slop/RingProperties/P_39/MetaRefutations.lean`.  DART could record both cells today with
no new ring at all. -/

section Dedekind

variable {R : Type u} [Ring R]

/-- **Jacobson's infinite orthogonal family** (Lam, LMR (6.60)(2); Lam, *A First Course in
Noncommutative Rings*, GTM 131, (21.26)).  If `a b = 1` but `b a ≠ 1`, then

  `eᵢ := bⁱ (1 - b a) aⁱ`   (`i ∈ ℕ`)

is an infinite family of **nonzero pairwise-orthogonal idempotents**.  Everything follows from the
three identities `aⁱ bⁱ = 1`, `(1 - b a) b = 0` and `a (1 - b a) = 0`: idempotence collapses the
middle `aⁱ bⁱ`; for `i < j` the middle term `aⁱ bʲ` is a positive power of `b`, killed on the left
by `1 - b a`; for `i > j` it is a positive power of `a`, killed on the right; and `eᵢ = 0` would
give `1 - b a = 0` after multiplying by `aⁱ` and `bⁱ`.

So a Dedekind-**in**finite ring is never orthogonally finite — this is the implication that turns
Shepherdson's domain into a refutation of `MP_2 P_39`. -/
theorem exists_orthogonalIdempotents_of_mul_eq_one {a b : R} (hab : a * b = 1) (hba : b * a ≠ 1) :
    ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, e n ≠ 0 := by
  set f : R := 1 - b * a with hf
  have hpow : ∀ i : ℕ, a ^ i * b ^ i = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ' b i, mul_assoc, ← mul_assoc a b, hab, one_mul, ih]
  have hfb : f * b = 0 := by
    rw [hf, sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
  have haf : a * f = 0 := by
    rw [hf, mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  have hff : f * f = f := by
    conv_lhs => rw [hf, mul_sub, mul_one, ← mul_assoc, hfb, zero_mul, sub_zero]
  have hfbpow : ∀ k : ℕ, f * b ^ (k + 1) = 0 := by
    intro k
    rw [pow_succ' b k, ← mul_assoc, hfb, zero_mul]
  have hafpow : ∀ k : ℕ, a ^ (k + 1) * f = 0 := by
    intro k
    rw [pow_succ, mul_assoc, haf, mul_zero]
  refine ⟨fun i => b ^ i * f * a ^ i, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i hi => ?_⟩
  · change b ^ i * f * a ^ i * (b ^ i * f * a ^ i) = b ^ i * f * a ^ i
    calc b ^ i * f * a ^ i * (b ^ i * f * a ^ i)
        = b ^ i * f * (a ^ i * b ^ i) * f * a ^ i := by simp only [mul_assoc]
      _ = b ^ i * (f * f) * a ^ i := by rw [hpow i, mul_one]; simp only [mul_assoc]
      _ = b ^ i * f * a ^ i := by rw [hff]
  · change b ^ i * f * a ^ i * (b ^ j * f * a ^ j) = 0
    rcases Nat.lt_or_ge i j with h | h
    · -- `aⁱ bʲ = b^(j - i)`, and `f` kills positive powers of `b` on the left
      obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      calc b ^ i * f * a ^ i * (b ^ (i + (d + 1)) * f * a ^ (i + (d + 1)))
          = b ^ i * (f * ((a ^ i * b ^ i) * b ^ (d + 1)) * f) * a ^ (i + (d + 1)) := by
            rw [pow_add b i (d + 1)]; simp only [mul_assoc]
        _ = b ^ i * (f * b ^ (d + 1) * f) * a ^ (i + (d + 1)) := by rw [hpow i, one_mul]
        _ = 0 := by rw [hfbpow d, zero_mul, mul_zero, zero_mul]
    · -- `aⁱ bʲ = a^(i - j)`, and `f` is killed by positive powers of `a` on the left
      have hji : j < i := lt_of_le_of_ne h (Ne.symm hij)
      obtain ⟨d, rfl⟩ : ∃ d, i = (d + 1) + j := ⟨i - j - 1, by omega⟩
      calc b ^ ((d + 1) + j) * f * a ^ ((d + 1) + j) * (b ^ j * f * a ^ j)
          = b ^ ((d + 1) + j) * f * (a ^ (d + 1) * ((a ^ j * b ^ j) * f)) * a ^ j := by
            rw [pow_add a (d + 1) j]; simp only [mul_assoc]
        _ = b ^ ((d + 1) + j) * f * (a ^ (d + 1) * f) * a ^ j := by rw [hpow j, one_mul]
        _ = 0 := by rw [hafpow d, mul_zero, zero_mul]
  · -- `bⁱ f aⁱ = 0` forces `f = 0`, i.e. `b a = 1`
    refine hba ?_
    have hi' : b ^ i * f * a ^ i = 0 := hi
    have h0 : a ^ i * (b ^ i * f * a ^ i) * b ^ i = 0 := by rw [hi', mul_zero, zero_mul]
    have : f = 0 := by
      calc f = (a ^ i * b ^ i) * f * (a ^ i * b ^ i) := by rw [hpow i, one_mul, mul_one]
        _ = a ^ i * (b ^ i * f * a ^ i) * b ^ i := by simp only [mul_assoc]
        _ = 0 := h0
    rw [hf] at this
    exact (sub_eq_zero.mp this).symm

end Dedekind

/-- A ring with no zero divisors is orthogonally finite for the cheapest possible reason: two
*nonzero* elements never multiply to `0`, so there is not even a pair of nonzero orthogonal
elements, let alone an infinite family.  In particular every domain satisfies `P_39`. -/
theorem P_39_left_of_noZeroDivisors {R : Type u} [Ring R] [NoZeroDivisors R] : P_39.left R := by
  rintro ⟨e, horth, hne⟩
  exact hne 0 ((mul_eq_zero.1 (horth.ortho (by decide : (0 : ℕ) ≠ 1))).resolve_right (hne 1))

/-- **`MP_2 P_39` is false, conditionally on Shepherdson's ring.**  Any ring `R` without zero
divisors (in particular any domain) in which some square matrix ring `Mₙ(R)` fails to be
Dedekind-finite refutes `MP_2 P_39`: `R` is orthogonally finite by `P_39_left_of_noZeroDivisors`,
while `Mₙ(R)` is not, by `exists_orthogonalIdempotents_of_mul_eq_one`.

Shepherdson's domain (DART's `RING_000035`; Lam LMR Exercise (1.18)) supplies exactly such an
`R` with `n = 2`. -/
theorem not_MP_2_P_39_of_matrix_mul_eq_one {R : Type u} [Ring R] [NoZeroDivisors R] {n : ℕ}
    (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (hBA : B * A ≠ 1) :
    ¬ MP_2.{u} P_39 := by
  intro h
  dsimp [MP_2, P_39, RingProperty.left] at h
  exact h n hn P_39_left_of_noZeroDivisors
    (exists_orthogonalIdempotents_of_mul_eq_one hAB hBA)

/-- **`MP_1 P_39` is false**, on the same witness, through the generic bridge `MP_2_of_MP_1`. -/
theorem not_MP_1_P_39_of_matrix_mul_eq_one {R : Type u} [Ring R] [NoZeroDivisors R] {n : ℕ}
    (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (hBA : B * A ≠ 1) :
    ¬ MP_1.{u} P_39 := fun h =>
  not_MP_2_P_39_of_matrix_mul_eq_one hn hAB hBA (MP_2_of_MP_1 h)

/-- The contrapositive, and the precise statement of what `MP_2 P_39` would buy: **every domain
would be stably finite**.  That is false (Shepherdson 1951), which is the refutation above read
backwards; it is recorded in this direction too because "every domain is stably finite" is the
memorable form of the obstruction, and the same shape as
`isSemisimpleRing_of_isLeftPCIRing_of_MP_2`. -/
theorem matrix_mul_eq_one_comm_of_MP_2_P_39 (h : MP_2.{u} P_39) {R : Type u} [Ring R]
    [NoZeroDivisors R] {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) :
    B * A = 1 := by
  by_contra hBA
  exact not_MP_2_P_39_of_matrix_mul_eq_one hn hAB hBA h

/-! ### Polynomial and power series rings (`MP_12`/`MP_14`) — **both true**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000039`).

An `ℕ`-indexed family of nonzero orthogonal idempotents of `R[X]` (resp. `R⟦X⟧`) pushes forward
along the ring hom `constantCoeff` to an `ℕ`-indexed family of orthogonal idempotents of `R`, and
those are still *nonzero*: an idempotent with vanishing constant coefficient is `0`
(`polynomial_eq_zero_of_isIdempotentElem` / `powerSeries_eq_zero_of_isIdempotentElem`,
`DartLean/Slop/Polynomial/PolynomialPowerSeriesIdempotent.lean`).  So `R` orthogonally finite forces `R[X]`
and `R⟦X⟧` orthogonally finite. -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000039`). -/
@[dart_metaproperty]
theorem MP_12_P_39 : MP_12 P_39 := by
  dsimp [MP_12, P_39]
  intro R _ h
  rintro ⟨e, he, hne⟩
  refine h ⟨fun n => Polynomial.constantCoeff (e n), ⟨fun n => ?_, fun i j hij => ?_⟩,
    fun n hn => ?_⟩
  · exact (he.idem n).map (Polynomial.constantCoeff (R := R))
  · simpa using congrArg (Polynomial.constantCoeff (R := R)) (he.ortho hij)
  · exact hne n (polynomial_eq_zero_of_isIdempotentElem (he.idem n) hn)

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000039`). -/
@[dart_metaproperty]
theorem MP_14_P_39 : MP_14 P_39 := by
  dsimp [MP_14, P_39]
  intro R _ h
  rintro ⟨e, he, hne⟩
  refine h ⟨fun n => PowerSeries.constantCoeff (e n), ⟨fun n => ?_, fun i j hij => ?_⟩,
    fun n hn => ?_⟩
  · exact (he.idem n).map (PowerSeries.constantCoeff (R := R))
  · simpa using congrArg (PowerSeries.constantCoeff (R := R)) (he.ortho hij)
  · exact hne n (powerSeries_eq_zero_of_isIdempotentElem (he.idem n) hn)

end DartLean
