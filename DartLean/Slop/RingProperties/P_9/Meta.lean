module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_9` (prime)

DART records exactly `MP_1` (Morita invariance), `MP_2` (matrix stability) and `MP_8` (the full
corner `eRe`) for `PROP_000009`. `MP_2` and `MP_8` are both proved here directly and
independently — `MP_8` in the stronger, unconditional form `MP_7` (the corner `eRe` for an
*arbitrary* idempotent, full or not, including `e = 0`) — and `MP_1` is then free from the two of
them via `DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8` (Lam's Theorem 18.33), which is exactly the
route Lam himself indicates for primeness: *"…primeness, semiprimeness, etc. can be shown to be
Morita invariant properties via (18.35)"* (Lam, *Lectures on Modules and Rings*, GTM 189, §18,
p. 482). -/

/-- **Matrix rings.** Direct, no Morita theory: `Mₙ(R)` is prime whenever `R` is (Lam, *A First
Course in Noncommutative Rings*, GTM 131, (10.20); or *Exercises in Classical Ring Theory*, Ex.
10.17).

Given nonzero `A B : Mₙ(R)`, pick entries `A i j ≠ 0` and `B k l ≠ 0`. For arbitrary `r : R` the
single-entry matrix `single j k r` gives
`(A * single j k r * B) i l = A i j * r * B k l`, so primeness of `R` applied to `A i j`,
`B k l` forces one of them to vanish — a contradiction. -/
@[dart_metaproperty]
theorem MP_2_P_9 : MP_2 P_9 := by
  dsimp [MP_2, P_9, RingProperty.left]
  intro R _ n _ hR A B hAB
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j => by simpa using h i j)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (Matrix.ext fun k l => by simpa using h k l)
  refine absurd (hR (A i j) (B k l) fun r => ?_) (by simp [hij, hkl])
  have h0 : (A * Matrix.single j k r * B) i l = 0 := by
    rw [hAB (Matrix.single j k r)]; rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at h0
  · rwa [Matrix.mul_single_apply_same] at h0
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **The corner `eRe` for an arbitrary idempotent.** No fullness hypothesis is needed. Given
`a b : eRe` with `∀ s ∈ eRe, a * s * b = 0`, we get `a.1 * r * b.1 = 0` for *every* `r : R` (not
just `r ∈ eRe`) by writing `a.1 * r * b.1 = a.1 * (e * r * e) * b.1` (using `a.1 * e = a.1`,
`e * b.1 = b.1`, the Peirce identities for elements of the corner) and recognizing `e * r * e` as
the value of `Corner.proj idem r ∈ eRe`. Primeness of `R` then forces `a.1 = 0` or `b.1 = 0`.

The degenerate case `e = 0` is not an obstruction: the corner is then the zero ring (`a = b = 0`
always), so the predicate holds vacuously.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000009`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_9 : MP_7 P_9 := by
  dsimp [MP_7, P_9, RingProperty.left]
  intro R _ e idem hR a b hab
  have key : ∀ r : R, a.val * r * b.val = 0 := by
    intro r
    have hcoe : (a * Corner.proj idem r * b : idem.Corner).val
        = a.val * (Corner.proj idem r).val * b.val := rfl
    have h0 : (a * Corner.proj idem r * b : idem.Corner).val = 0 := by
      rw [hab (Corner.proj idem r)]; rfl
    rw [hcoe, Corner.proj_val] at h0
    rw [show a.val * (e * r * e) * b.val = a.val * e * r * (e * b.val) by noncomm_ring,
      Corner.val_mul idem a, Corner.mul_val idem b] at h0
    exact h0
  rcases hR a.val b.val key with h0 | h0
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h0)

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_9` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_9 : MP_8 P_9 := MP_8_of_MP_7 MP_7_P_9

/-- **Morita invariance.** Free from `MP_2_P_9`/`MP_8_P_9` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`) — this is literally Lam's own suggested route
for primeness. -/
@[dart_metaproperty]
theorem MP_1_P_9 : MP_1 P_9 := MP_1_of_MP_2_and_MP_8 MP_2_P_9 MP_8_P_9

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000009`).

**The center of a prime ring is an integral domain**, hence a prime ring.  Given central `a, b`
with `a * r * b = 0` for every *central* `r`, taking `r = 1` already gives `a * b = 0`; centrality
then upgrades this to `a * r * b = r * (a * b) = 0` for **every** `r : R`, so primeness of `R`
applies and forces `a = 0` or `b = 0` in `R`, hence in `Z(R)` by injectivity of the coercion. -/
@[dart_metaproperty]
theorem MP_10_P_9 : MP_10 P_9 := by
  dsimp [MP_10, P_9, RingProperty.left]
  intro R _ h a b hab
  have hab0 : (a : R) * (b : R) = 0 := by
    have := congrArg Subtype.val (hab 1)
    simpa using this
  have hcen : ∀ r : R, r * (a : R) = (a : R) * r := fun r ↦ Subring.mem_center_iff.mp a.property r
  have key : ∀ r : R, (a : R) * r * (b : R) = 0 := fun r ↦ by
    rw [← hcen r, mul_assoc, hab0, mul_zero]
  rcases h (a : R) (b : R) key with h0 | h0
  · exact .inl (Subtype.ext (by simpa using h0))
  · exact .inr (Subtype.ext (by simpa using h0))

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000009`).

For a *commutative* ring `P_9`'s predicate (`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`)
collapses to `NoZeroDivisors` — note it does **not** include `Nontrivial`, so it is genuinely
weaker than `P_8` (`IsDomain`) and the zero ring satisfies it.  It localizes by clearing
denominators: if `(a/s) * v * (b/t) = 0` for all `v`, then taking `v = 1` gives some `c ∈ S` with
`c * (a * b) = 0`, whence `(c*a) * r * b = r * c * (a * b) = 0` for every `r`; `P_9 R` then makes
`c * a = 0` (so `a/s = 0`) or `b = 0` (so `b/t = 0`).
Lam, *A First Course in Noncommutative Rings*, GTM 131, §10. -/
@[dart_metaproperty]
theorem MP_9_P_9 : MP_9 P_9 := by
  dsimp [MP_9, P_9, RingProperty.left]
  intro R _ S _ h z w hzw
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S z
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq S w
  have hprod : IsLocalization.mk' (Localization S) (a * b) (s * t) = 0 := by
    rw [IsLocalization.mk'_mul]
    simpa using hzw 1
  obtain ⟨c, hc⟩ := (IsLocalization.mk'_eq_zero_iff (M := S) (a * b) (s * t)).mp hprod
  rcases h ((c : R) * a) b (fun r ↦ by
      calc (c : R) * a * r * b = r * ((c : R) * (a * b)) := by ring
        _ = 0 := by rw [hc, mul_zero]) with hca | hb
  · exact Or.inl ((IsLocalization.mk'_eq_zero_iff (M := S) a s).mpr ⟨c, hca⟩)
  · exact Or.inr ((IsLocalization.mk'_eq_zero_iff (M := S) b t).mpr ⟨1, by simp [hb]⟩)

/-! ### Polynomial rings (`MP_12`) and power series rings (`MP_14`) — both **TRUE**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000009`).

`R[X]` is prime iff `R` is, and likewise for `R⟦X⟧`; only the easy direction is needed here.  The
argument is the same in both cases and is completely elementary — no Amitsur-style radical theory
and no commutativity.  If `f R[X] g = 0` then already `f (C r) g = 0` for every `r ∈ R`, and
reading off the coefficient in degree `deg f + deg g` (every other term of the convolution has a
factor out of range) gives `lc f * r * lc g = 0`; primeness of `R` kills one of the two leading
coefficients, i.e. one of `f`, `g`.  For power series the same computation is read at the *order*
(the least index with a nonzero coefficient) instead of the degree.  Lam, *A First Course in
Noncommutative Rings*, 2nd ed., §10.

Engine: `DartLean/Slop/Polynomial/PolynomialPowerSeriesPrime.lean`
(`prime_polynomial`, `prime_powerSeries`, and the two coefficient rules they share with `P_11`). -/

/-- **Polynomial rings.**  `R[X]` is prime whenever `R` is. -/
@[dart_metaproperty]
theorem MP_12_P_9 : MP_12 P_9 := by
  dsimp [MP_12, P_9, RingProperty.left]
  intro R _ h
  exact prime_polynomial h

/-- **Power series rings.**  `R⟦X⟧` is prime whenever `R` is. -/
@[dart_metaproperty]
theorem MP_14_P_9 : MP_14 P_9 := by
  dsimp [MP_14, P_9, RingProperty.left]
  intro R _ h
  exact prime_powerSeries h

end DartLean
