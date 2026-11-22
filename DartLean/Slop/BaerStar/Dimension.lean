module

public import DartLean.Slop.BaerStar.DimensionInterface

@[expose] public section

/-! # The dimension function of a finite Baer \*-factor of type II (Berberian §19)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), §19 pp. 95–97
(Theorems 19.2, 19.4: (D1)–(D9), (D11)), halving 17.3–17.4 p. 85, additivity of
\*-equivalence 18.14–18.15 p. 88, parallelogram law (axiom H) 12.13.  The typescript only *states*
§19 (the proofs are in Berberian, *Baer \*-Rings*, Grundlehren 195, 1972, Ch. 6); the
proofs below are reconstructed for the scalar (factor) case, following the classical
Murray–von Neumann construction by dyadic comparison.

## Hypotheses (`DimensionAxioms`)

`A` is a nontrivial Baer \*-ring (`IsBaerStarRing`, so the involution is proper and every set of
projections has a supremum), `~` is \*-equivalence `SEquiv`, `≾` is `SLE`, and

* `finite`     — every projection is finite: `f ≤ e`, `f ~ e ⇒ f = e` (Kaplansky p. 240; for a
  finite AW\*-algebra this is literally
  `(isFiniteProjection_of_isFiniteAWStar hS he).2 f hf hequiv hle`, since Kaplansky's
  `ProjLE`/`ProjEquiv` unfold to `PLE`/`SEquiv`);
* `comparable` — `e ≾ f` or `f ≾ e` (generalized comparability GC, Berberian 13.1/13.9–13.10,
  in a factor, where the only central projections are `0, 1`; glue: `comparable_of_hasGC`);
* `halving`    — every projection `e` is `e₁ + (e - e₁)` with `e₁ ~ e - e₁` (Berberian 17.4 with
  `n = 2`, applied in the corner `eAe`, which is again continuous: type II);
* `addable`    — \*-equivalence is countably additive: orthogonal sequences `eₙ ~ fₙ` have
  `sup eₙ ~ sup fₙ` (Berberian 18.14 (i) / 18.15);
* `parallelogram` — `(e ∨ f) - f ≾ e` (the consequence of axiom H, `e ∨ f - f ~ e - e ∧ f`,
  Berberian 12.13, used here).

Only the last is not needed for (D1)–(D9), (D11); it gives the subadditivity fields.  All fields
are discharged from Baer + axiom H + no abelian projections + finiteness + factor in
`DartLean.Slop.BaerStar.DimensionGlue` (`DimensionAxioms.of_axiomH`).

## Informal proof

*Basic facts.*  With a proper involution `~` is an equivalence relation, finitely additive on
orthogonal pairs, and `≾` is a preorder, additive on orthogonal pairs (`Basic.lean`, `sle_add`).
**Cancellation** (`sequiv_sub`): if `e ~ f`, `e₁ ≤ e`, `f₁ ≤ f`, `e₁ ~ f₁` then
`e - e₁ ~ f - f₁`.  By comparability say `e - e₁ ~ q ≤ f - f₁`; then
`f ~ e = e₁ + (e - e₁) ~ f₁ + q ≤ f`, so `f₁ + q = f` by finiteness and `q = f - f₁`.

*Dyadic scale* (`Scale`, `scale`).  For each `n` a chain of projections
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n 2ⁿ = 1` whose `2ⁿ` consecutive differences ("pieces") are all
`~ s n 1`, with `s (n+1) (2k) = s n k`.  Level `0` is `0 ≤ 1`.  Given level `n`, halve
`h = s n 1 = a + (h - a)`, `a ~ h - a`; transport the halving into each piece `P ~ h` along the
equivalence (`SEquiv.exists_le`): `P = A + (P - A)` with `A ~ a`, `P - A ~ h - a ~ a`; insert
`s n k + A_k` between `s n k` and `s n (k+1)`.  Consequences: `s n 1 ≠ 0` (else all pieces vanish
and `1 = 0`); `s n (a+b) - s n a ~ s n b` (induction on `b`); and
(`scale_le_of_sle`) `s n k ≾ s n m`, `k ≤ 2ⁿ` ⇒ `k ≤ m` (if `m < k`, then
`s n k ~ p ≤ s n m ≤ s n k` gives `p = s n k` by finiteness, so the non-zero piece between `s n m` and `s n (m+1)` vanishes).

*Counting.*  `N n e = max {k ≤ 2ⁿ | s n k ≾ e}`.
* `e ≾ f ⇒ N n e ≤ N n f`; `N n 1 = 2ⁿ`.
* `2ʲ N n e ≤ N (n+j) e < 2ʲ (N n e + 1)` (compatibility `s (n+j) (2ʲ k) = s n k`).
* `e f = 0` ⇒ `N n e + N n f ≤ N n (e+f) ≤ N n e + N n f + 2`.  Lower: with `a = N n e`,
  `s n a ~ g ≤ e`, cancellation gives `1 - g ~ 1 - s n a ~ s n (2ⁿ - a)`, and `f ≤ 1 - g`, so
  `s n b ≾ s n (2ⁿ - a)`, i.e. `a + b ≤ 2ⁿ`; then `s n (a+b) = s n a + (s n (a+b) - s n a) ≾ e + f`.
  Upper: if `a + b + 2 ≤ 2ⁿ`, maximality and comparability give `e ≾ s n (a+1)`, `f ≾ s n (b+1)`,
  so `e + f ≾ s n (a+1) + (s n (a+b+2) - s n (a+1)) = s n (a+b+2)`.

*Dimension.*  `D e = sup_n N n e / 2ⁿ`, so `N n e / 2ⁿ ≤ D e ≤ (N n e + 1) / 2ⁿ` for all `n`.
Hence `0 ≤ D ≤ 1`, `D 1 = 1`, (D1), `≾`-monotonicity, and (D4) (the two sides differ by at most
`3 / 2ⁿ` for every `n`).  `D (s n 1) = 2⁻ⁿ` by additivity.

*(D7)* uses countable additivity.  If `D e = 0` then `N n e = 0` for all `n`, so by comparability
`e ≾ s (n+1) 1 ~ uₙ := s n 1 - s (n+1) 1`; the `uₙ` are orthogonal, so `e ~ eₙ ≤ uₙ` gives an
orthogonal sequence of copies of `e`.  With `E = sup eₙ`, `E' = sup eₙ₊₁`: `E ~ E'` (`addable`),
`E' ≤ E`, so `E' = E` (finite); but `E' ≤ 1 - e₀` and `e₀ ≤ E`, so `e₀ = 0` and `e = 0`.

*(D9)* If `D e ≤ D f` but not `e ≾ f`, comparability gives `f ~ f' ≤ e`, and
`D (e - f') = D e - D f ≤ 0` forces `e = f'`.  *(D8)* If `D e = D f`, `e ~ f' ≤ f` and
`D (f - f') = 0`.

*(D11)* Let `eₙ` be orthogonal with supremum `E`.  Partial sums are `≤ E`, so `Σ D eₙ ≤ D E`.  If
`Σ D eₙ < D E`, pick `n₀` with `2^{-n₀} < δ := D E - Σ D eₙ`; by (D9) `s n₀ 1 ~ g ≤ E`, `g ≠ 0`,
`D g < δ`.  Recursively choose `Fₙ₊₁ = Fₙ + fₙ ≤ E - g` with `fₙ ~ eₙ` (possible by (D9), since
`D (E - g - Fₙ) = D E - D g - Σ_{k<n} D e_k ≥ D eₙ`).  The `fₙ` are orthogonal, so
`E ~ sup fₙ ≤ E - g ≤ E` (`addable`), whence `sup fₙ = E` (finite) and `g = 0`: contradiction.

*Subadditivity.*  `D (e ∨ f) = D f + D (e ∨ f - f) ≤ D f + D e` by the parallelogram
hypothesis.  For arbitrary `rₙ` with supremum `E`: `v₀ = 0`, `vₙ₊₁ = rₙ ∨ vₙ`; the differences
`vₙ₊₁ - vₙ ≾ rₙ` are orthogonal with supremum `E`, so `D E = Σ D (vₙ₊₁ - vₙ) ≤ Σ D rₙ` by (D11).
-/

namespace DartLean

namespace BaerStar

/-- The hypotheses of Berberian §19 in the **factor** case (see the module docstring): a
nontrivial Baer \*-ring, finite, with comparability of projections, halving (type II), countable
additivity of \*-equivalence and the parallelogram law in the form `(e ∨ f) - f ≾ e`. -/
structure DimensionAxioms (A : Type*) [Ring A] [StarRing A] : Prop where
  /-- Baer \*-ring (Berberian 1.38, 4.1; Kaplansky 1951 Thm 2.3). -/
  baer : IsBaerStarRing A
  /-- Every projection is finite (Kaplansky p. 240; Berberian 9.5). -/
  finite : ∀ e f : A, IsStarProjection e → IsStarProjection f → f ≤ₚ e → SEquiv f e → f = e
  /-- Comparability (GC in a factor, Berberian 13.1). -/
  comparable : ∀ e f : A, IsStarProjection e → IsStarProjection f → SLE e f ∨ SLE f e
  /-- Halving (type II, Berberian 17.4 in `eAe`). -/
  halving : ∀ e : A, IsStarProjection e →
    ∃ e₁ : A, IsStarProjection e₁ ∧ e₁ ≤ₚ e ∧ SEquiv e₁ (e - e₁)
  /-- Countable additivity of \*-equivalence (Berberian 18.14 (i), 18.15). -/
  addable : ∀ (e f : ℕ → A) (E F : A), (∀ n, IsStarProjection (e n)) →
    (∀ n, IsStarProjection (f n)) → (∀ i j, i ≠ j → e i * e j = 0) →
    (∀ i j, i ≠ j → f i * f j = 0) → (∀ n, SEquiv (e n) (f n)) →
    IsPSup (Set.range e) E → IsPSup (Set.range f) F → SEquiv E F
  /-- Parallelogram law, in the form `(e ∨ f) - f ≾ e` (axiom H, Berberian 12.13). -/
  parallelogram : ∀ e f u : A, IsStarProjection e → IsStarProjection f → IsPSup {e, f} u →
    SLE (u - f) e

variable {A : Type*} [Ring A] [StarRing A]

/-! ### Generic lemmas -/

/-- Glue for `DimensionAxioms.comparable`: generalized comparability (Berberian 13.1) in a ring
whose only central projections are `0` and `1` (a factor) is comparability. -/
theorem comparable_of_hasGC (hGC : HasGC A)
    (hF : ∀ u : A, IsStarProjection u → IsCentral u → u = 0 ∨ u = 1) (e f : A)
    (he : IsStarProjection e) (hf : IsStarProjection f) : SLE e f ∨ SLE f e := by
  obtain ⟨u, hu, huc, h1, h2⟩ := hGC e f he hf
  rcases hF u hu huc with rfl | rfl
  · right; simpa using h2
  · left; simpa using h1


theorem sle_zero (he : IsStarProjection (0 : A)) {e : A} : SLE (0 : A) e :=
  ⟨0, he, zero_ple e, SEquiv.refl he⟩

/-- `≾` is additive on orthogonal pairs. -/
theorem sle_add (hB : IsBaerStarRing A) {x y x' y' : A} (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hx' : IsStarProjection x') (hy' : IsStarProjection y')
    (hxy : x * y = 0) (hxy' : x' * y' = 0) (h1 : SLE x x') (h2 : SLE y y') :
    SLE (x + y) (x' + y') := by
  obtain ⟨a, ha, hax, hxa⟩ := h1
  obtain ⟨b, hb, hby, hyb⟩ := h2
  have hab : a * b = 0 := PLE.mul_eq_zero ha hx' hax (PLE.mul_eq_zero' hby hxy')
  exact ⟨a + b, ha.add hb hab,
    add_ple (hax.trans (ple_add_left hx' hy' hxy')) (hby.trans (ple_add_right hy' hxy')),
    SEquiv.add hB hx hy hxa hyb hxy hab⟩

theorem chain_le {F : ℕ → A} (hp : ∀ n, IsStarProjection (F n)) (hF : ∀ n, F n ≤ₚ F (n + 1))
    {i j : ℕ} (hij : i ≤ j) : F i ≤ₚ F j := by
  induction j, hij using Nat.le_induction with
  | base => exact ple_refl (hp i)
  | succ j _ ih => exact ih.trans (hF j)

/-- Differences along an increasing chain of projections are orthogonal. -/
theorem chain_orth {F : ℕ → A} (hp : ∀ n, IsStarProjection (F n)) (hF : ∀ n, F n ≤ₚ F (n + 1))
    {i j : ℕ} (hij : i ≠ j) : (F (i + 1) - F i) * (F (j + 1) - F j) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hx : F (i + 1) - F i ≤ₚ F j := (sub_ple (hp _) (hF i)).trans (chain_le hp hF h)
    have hy : (F (j + 1) - F j) * F j = 0 := sub_mul_self_eq_zero (hp j) (hF j)
    have := PLE.mul_eq_zero' hx hy
    exact (mul_eq_zero_comm (isStarProjection_sub (hp i) (hp _) (hF i))
      (isStarProjection_sub (hp j) (hp _) (hF j))).2 this
  · have hy : F (j + 1) - F j ≤ₚ F i := (sub_ple (hp _) (hF j)).trans (chain_le hp hF h)
    exact PLE.mul_eq_zero' hy (sub_mul_self_eq_zero (hp i) (hF i))

namespace DimensionAxioms

variable (hA : DimensionAxioms A)
include hA

/-- Cancellation, one direction (uses finiteness). -/
theorem sequiv_sub_of_sle {e f e₁ f₁ : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (he₁ : IsStarProjection e₁) (hf₁ : IsStarProjection f₁) (h : SEquiv e f) (h1 : e₁ ≤ₚ e)
    (h2 : f₁ ≤ₚ f) (h3 : SEquiv e₁ f₁) (hle : SLE (e - e₁) (f - f₁)) :
    SEquiv (e - e₁) (f - f₁) := by
  obtain ⟨q, hq, hqle, heq⟩ := hle
  have hB := hA.baer
  have hf₁q : f₁ * q = 0 := PLE.mul_eq_zero' hqle (mul_sub_self_eq_zero hf₁ hf h2)
  have hsum : SEquiv e (f₁ + q) := by
    have := SEquiv.add hB he₁ (isStarProjection_sub he₁ he h1) h3 heq
      (mul_sub_self_eq_zero he₁ he h1) hf₁q
    rwa [add_sub_cancel] at this
  have hp : IsStarProjection (f₁ + q) := hf₁.add hq hf₁q
  have hle : f₁ + q ≤ₚ f := add_ple h2 (hqle.trans (sub_ple hf h2))
  have := hA.finite f (f₁ + q) hf hp hle (SEquiv.trans hB hp hsum.symm h)
  have hq' : q = f - f₁ := by rw [← this]; abel
  rwa [hq'] at heq

/-- **Cancellation**: `e ~ f`, `e₁ ≤ e`, `f₁ ≤ f`, `e₁ ~ f₁` ⇒ `e - e₁ ~ f - f₁`. -/
theorem sequiv_sub {e f e₁ f₁ : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (he₁ : IsStarProjection e₁) (hf₁ : IsStarProjection f₁) (h : SEquiv e f) (h1 : e₁ ≤ₚ e)
    (h2 : f₁ ≤ₚ f) (h3 : SEquiv e₁ f₁) : SEquiv (e - e₁) (f - f₁) := by
  rcases hA.comparable _ _ (isStarProjection_sub he₁ he h1) (isStarProjection_sub hf₁ hf h2)
    with hle | hle
  · exact hA.sequiv_sub_of_sle he hf he₁ hf₁ h h1 h2 h3 hle
  · exact (hA.sequiv_sub_of_sle hf he hf₁ he₁ h.symm h2 h1 h3.symm hle).symm

end DimensionAxioms

/-! ### The dyadic scale -/

/-- A level-`n` dyadic scale: `0 = s 0 ≤ s 1 ≤ ⋯ ≤ s 2ⁿ = 1`, all pieces `~ s 1`. -/
structure Scale (A : Type*) [Ring A] [StarRing A] (n : ℕ) where
  /-- The chain. -/
  s : ℕ → A
  proj : ∀ k, IsStarProjection (s k)
  zero : s 0 = 0
  top : ∀ k, 2 ^ n ≤ k → s k = 1
  mono : ∀ k, s k ≤ₚ s (k + 1)
  piece : ∀ k, k < 2 ^ n → SEquiv (s (k + 1) - s k) (s 1)

/-- The level-`0` scale `0 ≤ 1`. -/
noncomputable def Scale.base : Scale A 0 where
  s k := if k = 0 then 0 else 1
  proj k := by
    split_ifs
    exacts [IsStarProjection.zero A, IsStarProjection.one A]
  zero := by simp
  top k hk := by simp at hk; simp; omega
  mono k := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]; exact zero_ple _
    · simp only [hk, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact ple_refl (IsStarProjection.one A)
  piece k hk := by
    obtain rfl : k = 0 := by simpa using hk
    simp only [zero_add, one_ne_zero, ite_false, ite_true, sub_zero]
    exact SEquiv.refl (IsStarProjection.one A)

namespace Scale

variable {n : ℕ} (T : Scale A n)

theorem le_of_le {i j : ℕ} (h : i ≤ j) : T.s i ≤ₚ T.s j := chain_le T.proj T.mono h

theorem sub_proj {i j : ℕ} (h : i ≤ j) : IsStarProjection (T.s j - T.s i) :=
  isStarProjection_sub (T.proj i) (T.proj j) (T.le_of_le h)

theorem top_eq : T.s (2 ^ n) = 1 := T.top _ le_rfl

variable (hB : IsBaerStarRing A)
include hB

theorem s_one_ne_zero [Nontrivial A] : T.s 1 ≠ 0 := by
  intro h0
  have : ∀ k, T.s k = 0 := by
    intro k
    induction k with
    | zero => exact T.zero
    | succ k ih =>
      by_cases hk : k < 2 ^ n
      · have := (T.piece k hk)
        rw [h0] at this
        have := SEquiv.eq_zero_left hB this
        rw [sub_eq_zero] at this
        rw [this, ih]
      · rw [T.top _ (by omega)] at ih ⊢
        exact ih
  exact one_ne_zero (T.top_eq.symm.trans (this _))

theorem piece_ne [Nontrivial A] {k : ℕ} (hk : k < 2 ^ n) : T.s (k + 1) ≠ T.s k := by
  intro h
  have := T.piece k hk
  rw [h, sub_self] at this
  exact T.s_one_ne_zero hB (SEquiv.eq_zero_right hB this)

/-- `s (a + b) - s a ~ s b`. -/
theorem diff_sequiv {a b : ℕ} (hab : a + b ≤ 2 ^ n) :
    SEquiv (T.s (a + b) - T.s a) (T.s b) := by
  induction b with
  | zero => simp only [add_zero, sub_self, T.zero]; exact SEquiv.refl (IsStarProjection.zero A)
  | succ b ih =>
    have ih := ih (by omega)
    have e1 : T.s (a + (b + 1)) - T.s a =
        (T.s (a + b) - T.s a) + (T.s (a + b + 1) - T.s (a + b)) := by
      rw [← add_assoc]; abel
    have e2 : T.s (b + 1) = T.s b + (T.s (b + 1) - T.s b) := by abel
    rw [e1, e2]
    have hp1 := T.piece (a + b) (by omega)
    have hp2 := T.piece b (by omega)
    refine SEquiv.add hB (T.sub_proj (by omega)) (T.sub_proj (by omega)) ih
      (SEquiv.trans hB (T.sub_proj (by omega)) hp1 hp2.symm) ?_ ?_
    · exact PLE.mul_eq_zero (T.sub_proj (by omega)) (T.proj _) (sub_ple (T.proj _)
        (T.le_of_le (by omega))) (mul_sub_self_eq_zero (T.proj _) (T.proj _) (T.mono _))
    · exact mul_sub_self_eq_zero (T.proj _) (T.proj _) (T.mono _)

end Scale

/-! ### Construction of the scales -/

namespace DimensionAxioms

variable (hA : DimensionAxioms A)

/-- A chosen half of a projection (`halving`). -/
noncomputable def half (e : A) : A :=
  open Classical in if h : IsStarProjection e then Classical.choose (hA.halving e h) else 0

theorem half_spec {e : A} (he : IsStarProjection e) :
    IsStarProjection (hA.half e) ∧ hA.half e ≤ₚ e ∧ SEquiv (hA.half e) (e - hA.half e) := by
  simp only [half, he, ↓reduceDIte]; exact Classical.choose_spec (hA.halving e he)

/-- Transport of a subprojection `a ≤ h` along `h ~ P` (`SEquiv.exists_le`). -/
noncomputable def transport (h P a : A) : A :=
  open Classical in
  if H : IsStarProjection h ∧ SEquiv h P ∧ IsStarProjection a ∧ a ≤ₚ h then
    Classical.choose (SEquiv.exists_le hA.baer H.1 H.2.1 H.2.2.1 H.2.2.2) else 0

theorem transport_spec {h P a : A} (hh : IsStarProjection h) (hP : SEquiv h P)
    (ha : IsStarProjection a) (hah : a ≤ₚ h) :
    IsStarProjection (hA.transport h P a) ∧ hA.transport h P a ≤ₚ P ∧
      SEquiv a (hA.transport h P a) ∧ SEquiv (h - a) (P - hA.transport h P a) := by
  simp only [transport, hh, hP, ha, hah, and_self, ↓reduceDIte]
  exact Classical.choose_spec (SEquiv.exists_le hA.baer hh hP ha hah)

variable {n : ℕ}

/-- The first half of the `k`-th piece of a scale. -/
noncomputable def halfPiece (T : Scale A n) (k : ℕ) : A :=
  open Classical in
  if k < 2 ^ n then hA.transport (T.s 1) (T.s (k + 1) - T.s k) (hA.half (T.s 1)) else 0

theorem halfPiece_spec (T : Scale A n) {k : ℕ} (hk : k < 2 ^ n) :
    IsStarProjection (hA.halfPiece T k) ∧ hA.halfPiece T k ≤ₚ T.s (k + 1) - T.s k ∧
      SEquiv (hA.half (T.s 1)) (hA.halfPiece T k) ∧
      SEquiv (T.s 1 - hA.half (T.s 1)) (T.s (k + 1) - T.s k - hA.halfPiece T k) := by
  simp only [halfPiece, hk, ↓reduceIte]
  exact hA.transport_spec (T.proj 1) (T.piece k hk).symm (hA.half_spec (T.proj 1)).1
    (hA.half_spec (T.proj 1)).2.1

theorem halfPiece_of_le (T : Scale A n) {k : ℕ} (hk : 2 ^ n ≤ k) : hA.halfPiece T k = 0 := by
  simp only [halfPiece, show ¬ k < 2 ^ n by omega, ↓reduceIte]

theorem halfPiece_proj (T : Scale A n) (k : ℕ) : IsStarProjection (hA.halfPiece T k) := by
  by_cases hk : k < 2 ^ n
  · exact (hA.halfPiece_spec T hk).1
  · rw [hA.halfPiece_of_le T (by omega)]; exact IsStarProjection.zero A

theorem halfPiece_le (T : Scale A n) (k : ℕ) : hA.halfPiece T k ≤ₚ T.s (k + 1) := by
  by_cases hk : k < 2 ^ n
  · exact (hA.halfPiece_spec T hk).2.1.trans (sub_ple (T.proj _) (T.mono k))
  · rw [hA.halfPiece_of_le T (by omega)]; exact zero_ple _

theorem halfPiece_orth (T : Scale A n) (k : ℕ) : T.s k * hA.halfPiece T k = 0 := by
  by_cases hk : k < 2 ^ n
  · exact PLE.mul_eq_zero' (hA.halfPiece_spec T hk).2.1
      (mul_sub_self_eq_zero (T.proj k) (T.proj _) (T.mono k))
  · rw [hA.halfPiece_of_le T (by omega), mul_zero]

/-- The refined chain. -/
noncomputable def nextS (T : Scale A n) (j : ℕ) : A :=
  if j % 2 = 0 then T.s (j / 2) else T.s (j / 2) + hA.halfPiece T (j / 2)

theorem nextS_even (T : Scale A n) (k : ℕ) : hA.nextS T (2 * k) = T.s k := by
  simp [nextS]

theorem nextS_odd (T : Scale A n) (k : ℕ) :
    hA.nextS T (2 * k + 1) = T.s k + hA.halfPiece T k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [nextS, h1, h2]

theorem nextS_proj (T : Scale A n) (j : ℕ) : IsStarProjection (hA.nextS T j) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [nextS_even]; exact T.proj k
  · rw [nextS_odd]; exact (T.proj k).add (hA.halfPiece_proj T k) (hA.halfPiece_orth T k)

/-- The refinement of a level-`n` scale to level `n + 1`, halving every piece. -/
noncomputable def nextScale (T : Scale A n) : Scale A (n + 1) where
  s := hA.nextS T
  proj := hA.nextS_proj T
  zero := by rw [show (0 : ℕ) = 2 * 0 from rfl, nextS_even, T.zero]
  top j hj := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [nextS_even, T.top k (by rw [pow_succ] at hj; omega)]
    · rw [nextS_odd, T.top k (by rw [pow_succ] at hj; omega),
        hA.halfPiece_of_le T (by rw [pow_succ] at hj; omega), add_zero]
  mono j := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [nextS_even, nextS_odd]
      exact ple_add_left (T.proj k) (hA.halfPiece_proj T k) (hA.halfPiece_orth T k)
    · rw [nextS_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nextS_even]
      exact add_ple (T.mono k) (hA.halfPiece_le T k)
  piece j hj := by
    have h0 : (0 : ℕ) < 2 ^ n := by positivity
    have hs1 : hA.nextS T 1 = hA.halfPiece T 0 := by
      rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, nextS_odd, T.zero, zero_add]
    rw [hs1]
    have hsp0 := hA.halfPiece_spec T h0
    have hhalf := hA.half_spec (T.proj 1)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hk : k < 2 ^ n := by rw [pow_succ] at hj; omega
      rw [nextS_odd, nextS_even, add_sub_cancel_left]
      exact SEquiv.trans hA.baer (hA.halfPiece_proj T k) (hA.halfPiece_spec T hk).2.2.1.symm
        hsp0.2.2.1
    · have hk : k < 2 ^ n := by rw [pow_succ] at hj; omega
      have hsp := hA.halfPiece_spec T hk
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nextS_even, nextS_odd,
        show T.s (k + 1) - (T.s k + hA.halfPiece T k) =
          T.s (k + 1) - T.s k - hA.halfPiece T k by abel]
      have hp : IsStarProjection (T.s (k + 1) - T.s k - hA.halfPiece T k) :=
        isStarProjection_sub hsp.1 (T.sub_proj (by omega)) hsp.2.1
      have hq : IsStarProjection (T.s 1 - hA.half (T.s 1)) :=
        isStarProjection_sub hhalf.1 (T.proj 1) hhalf.2.1
      exact SEquiv.trans hA.baer hp hsp.2.2.2.symm
        (SEquiv.trans hA.baer hq hhalf.2.2.symm hsp0.2.2.1)

theorem nextScale_s_two_mul (T : Scale A n) (k : ℕ) :
    (hA.nextScale T).s (2 * k) = T.s k := hA.nextS_even T k

/-- The dyadic scales `s n`, `n = 0, 1, 2, …`. -/
noncomputable def scale : (n : ℕ) → Scale A n
  | 0 => Scale.base
  | n + 1 => hA.nextScale (scale n)

theorem scale_two_mul (n k : ℕ) : (hA.scale (n + 1)).s (2 * k) = (hA.scale n).s k :=
  hA.nextScale_s_two_mul _ k

theorem scale_pow_mul (n j k : ℕ) : (hA.scale (n + j)).s (2 ^ j * k) = (hA.scale n).s k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 ^ (j + 1) * k = 2 * (2 ^ j * k) by ring, ← add_assoc, scale_two_mul, ih]

include hA in
/-- `s n k ≾ s n m` with `k ≤ 2ⁿ` forces `k ≤ m` (finiteness). -/
theorem scale_le_of_sle [Nontrivial A] (T : Scale A n) {k m : ℕ} (hk : k ≤ 2 ^ n)
    (h : SLE (T.s k) (T.s m)) : k ≤ m := by
  by_contra hmk
  replace hmk := not_le.1 hmk
  obtain ⟨p, hp, hpm, hkp⟩ := h
  have hmk' : T.s m ≤ₚ T.s k := T.le_of_le hmk.le
  have hpk := hA.finite (T.s k) p (T.proj k) hp (hpm.trans hmk') hkp.symm
  rw [hpk] at hpm
  have h1 : T.s (m + 1) ≤ₚ T.s m := (T.le_of_le hmk).trans hpm
  exact T.piece_ne hA.baer (by omega) (ple_antisymm (T.proj _) (T.proj _) h1 (T.mono m))

/-! ### Counting and the dimension function -/

/-- `N n e = max {k ≤ 2ⁿ | s n k ≾ e}`. -/
noncomputable def N (n : ℕ) (e : A) : ℕ :=
  open Classical in Nat.findGreatest (fun k => SLE ((hA.scale n).s k) e) (2 ^ n)

open Classical in
theorem N_le (n : ℕ) (e : A) : hA.N n e ≤ 2 ^ n := Nat.findGreatest_le _

open Classical in
theorem sle_N {e : A} (n : ℕ) : SLE ((hA.scale n).s (hA.N n e)) e := by
  unfold N
  exact Nat.findGreatest_spec (P := fun k => SLE ((hA.scale n).s k) e) (Nat.zero_le _)
    (by rw [(hA.scale n).zero]; exact sle_zero (IsStarProjection.zero A))

open Classical in
theorem le_N {e : A} {n k : ℕ} (hk : k ≤ 2 ^ n) (h : SLE ((hA.scale n).s k) e) :
    k ≤ hA.N n e := by
  unfold N
  exact Nat.le_findGreatest (P := fun k => SLE ((hA.scale n).s k) e) hk h

theorem sle_of_le_N {e : A} {n k : ℕ} (hk : k ≤ hA.N n e) : SLE ((hA.scale n).s k) e :=
  SLE.trans hA.baer ((hA.scale n).proj k) (SLE.of_ple ((hA.scale n).proj k)
    ((hA.scale n).le_of_le hk)) (hA.sle_N n)

theorem N_mono {e f : A} (n : ℕ) (h : SLE e f) : hA.N n e ≤ hA.N n f :=
  hA.le_N (hA.N_le n e) (SLE.trans hA.baer ((hA.scale n).proj _) (hA.sle_N n) h)

theorem N_one (n : ℕ) : hA.N n 1 = 2 ^ n :=
  le_antisymm (hA.N_le n 1) (hA.le_N le_rfl (by
    rw [(hA.scale n).top_eq]; exact SLE.of_ple (IsStarProjection.one A) (ple_refl
      (IsStarProjection.one A))))

theorem N_mul_pow_le (e : A) (n j : ℕ) : hA.N n e * 2 ^ j ≤ hA.N (n + j) e := by
  apply hA.le_N
  · calc hA.N n e * 2 ^ j ≤ 2 ^ n * 2 ^ j := Nat.mul_le_mul_right _ (hA.N_le n e)
      _ = 2 ^ (n + j) := (pow_add _ _ _).symm
  · rw [mul_comm, scale_pow_mul]
    exact hA.sle_N n

theorem N_lt (e : A) (n j : ℕ) : hA.N (n + j) e < 2 ^ j * (hA.N n e + 1) := by
  by_contra h
  replace h := not_lt.1 h
  have h1 : SLE ((hA.scale (n + j)).s (2 ^ j * (hA.N n e + 1))) e := hA.sle_of_le_N h
  rw [scale_pow_mul] at h1
  have h2 : hA.N n e + 1 ≤ 2 ^ n := by
    have := hA.N_le (n + j) e
    rw [pow_add, mul_comm] at this
    exact Nat.le_of_mul_le_mul_left (h.trans this) (by positivity)
  have := hA.le_N h2 h1
  omega

/-- The **dimension function** `D e = sup_n N n e / 2ⁿ`. -/
noncomputable def D (e : A) : ℝ := ⨆ n : ℕ, (hA.N n e : ℝ) / 2 ^ n

theorem bddAbove_N (e : A) : BddAbove (Set.range fun n : ℕ => (hA.N n e : ℝ) / 2 ^ n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hA.N_le n e

theorem N_div_le_D (e : A) (n : ℕ) : (hA.N n e : ℝ) / 2 ^ n ≤ hA.D e :=
  le_ciSup (hA.bddAbove_N e) n

theorem D_le_N_div (e : A) (n : ℕ) : hA.D e ≤ ((hA.N n e : ℝ) + 1) / 2 ^ n := by
  refine ciSup_le fun m => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total m n with hmn | hnm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have : (hA.N m e : ℝ) * 2 ^ j ≤ hA.N (m + j) e := by exact_mod_cast hA.N_mul_pow_le e m j
    rw [pow_add]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m, pow_pos (two_pos : (0 : ℝ) < 2) j]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have : (hA.N (n + j) e : ℝ) ≤ 2 ^ j * (hA.N n e + 1) := by
      exact_mod_cast (hA.N_lt e n j).le
    rw [pow_add]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n, pow_pos (two_pos : (0 : ℝ) < 2) j]

theorem N_le_D_mul (e : A) (n : ℕ) : (hA.N n e : ℝ) ≤ hA.D e * 2 ^ n := by
  have := hA.N_div_le_D e n
  rwa [div_le_iff₀ (by positivity)] at this

theorem D_mul_le_N (e : A) (n : ℕ) : hA.D e * 2 ^ n ≤ (hA.N n e : ℝ) + 1 := by
  have := hA.D_le_N_div e n
  rwa [le_div_iff₀ (by positivity)] at this

theorem D_nonneg (e : A) : 0 ≤ hA.D e :=
  le_trans (by positivity) (hA.N_div_le_D e 0)

theorem D_le_one (e : A) : hA.D e ≤ 1 :=
  ciSup_le fun n => by
    rw [div_le_one (by positivity)]
    exact_mod_cast hA.N_le n e

theorem D_one : hA.D 1 = 1 := by
  have : ∀ n : ℕ, (hA.N n (1 : A) : ℝ) / 2 ^ n = 1 := fun n => by
    rw [hA.N_one]; push_cast; exact div_self (by positivity)
  simp only [D, this, ciSup_const]

theorem D_mono {e f : A} (h : SLE e f) : hA.D e ≤ hA.D f :=
  ciSup_le fun n => le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hA.N_mono n h)
    (by positivity)) (hA.N_div_le_D f n)

/-- (D1) -/
theorem D_sequiv {e f : A} (he : IsStarProjection e) (h : SEquiv e f) : hA.D e = hA.D f :=
  le_antisymm (hA.D_mono (SLE.of_sequiv (h.isStarProjection_right hA.baer he) h))
    (hA.D_mono (SLE.of_sequiv he h.symm))

variable [Nontrivial A]

theorem N_super {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0)
    (n : ℕ) : hA.N n e + hA.N n f ≤ hA.N n (e + f) := by
  have hB := hA.baer
  set T := hA.scale n
  set a := hA.N n e
  set b := hA.N n f
  have one := IsStarProjection.one A
  have ha : a ≤ 2 ^ n := hA.N_le n e
  obtain ⟨g, hg, hge, hag⟩ := hA.sle_N (e := e) n
  have h1 : SEquiv (1 - T.s a) (1 - g) :=
    hA.sequiv_sub one one (T.proj a) hg (SEquiv.refl one) (ple_one _) (ple_one _) hag
  have h2 : SEquiv (1 - T.s a) (T.s (2 ^ n - a)) := by
    have := T.diff_sequiv hB (a := a) (b := 2 ^ n - a) (by omega)
    rwa [show a + (2 ^ n - a) = 2 ^ n by omega, T.top_eq] at this
  have hgf : g * f = 0 := by rw [← PLE.mul_left hg he hge, mul_assoc, hef, mul_zero]
  have hfg : f ≤ₚ 1 - g := by
    unfold PLE; rw [sub_mul, one_mul, hgf, sub_zero]
  have hb : SLE (T.s b) (T.s (2 ^ n - a)) :=
    SLE.trans_sequiv hB (T.proj b) hg.one_sub (SLE.trans_ple hB (T.proj b) hf (hA.sle_N n) hfg)
      (SEquiv.trans hB hg.one_sub h1.symm h2)
  have hab : b ≤ 2 ^ n - a := hA.scale_le_of_sle T (hA.N_le n f) hb
  apply hA.le_N (by omega)
  rw [show T.s (a + b) = T.s a + (T.s (a + b) - T.s a) by abel]
  exact sle_add hB (T.proj a) (T.sub_proj (by omega)) he hf
    (mul_sub_self_eq_zero (T.proj a) (T.proj _) (T.le_of_le (by omega))) hef (hA.sle_N n)
    (SEquiv.trans_sle hB (T.sub_proj (by omega)) (T.diff_sequiv hB (by omega)) (hA.sle_N n))

theorem N_sub {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0)
    (n : ℕ) : hA.N n (e + f) ≤ hA.N n e + hA.N n f + 2 := by
  have hB := hA.baer
  set T := hA.scale n
  set a := hA.N n e
  set b := hA.N n f
  by_cases hn : a + b + 2 ≤ 2 ^ n
  swap
  · have := hA.N_le n (e + f); omega
  have hea : SLE e (T.s (a + 1)) := by
    rcases hA.comparable _ _ he (T.proj (a + 1)) with h | h
    · exact h
    · have := hA.le_N (by omega) h; omega
  have hfb : SLE f (T.s (b + 1)) := by
    rcases hA.comparable _ _ hf (T.proj (b + 1)) with h | h
    · exact h
    · have := hA.le_N (by omega) h; omega
  have hd : SEquiv (T.s (b + 1)) (T.s (a + 1 + (b + 1)) - T.s (a + 1)) :=
    (T.diff_sequiv hB (by omega)).symm
  have key : SLE (e + f) (T.s (a + 1 + (b + 1))) := by
    have := sle_add hB he hf (T.proj (a + 1)) (T.sub_proj (by omega)) hef
      (mul_sub_self_eq_zero (T.proj _) (T.proj _) (T.le_of_le (by omega))) hea
      (SLE.trans_sequiv hB hf (T.proj _) hfb hd)
    rwa [add_sub_cancel] at this
  have := hA.scale_le_of_sle T (hA.N_le n (e + f))
    (SLE.trans hB (T.proj _) (hA.sle_N n) key)
  omega

omit [Nontrivial A] in
theorem eq_of_approx {x y : ℝ}
    (h : ∀ n : ℕ, x * 2 ^ n ≤ y * 2 ^ n + 3 ∧ y * 2 ^ n ≤ x * 2 ^ n + 3) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 / |x - y|) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hpos] at hn
  have := h n
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hn <;> nlinarith

/-- (D4) -/
theorem D_add {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    hA.D (e + f) = hA.D e + hA.D f := by
  apply eq_of_approx
  intro n
  have h1 := hA.N_le_D_mul e n
  have h2 := hA.D_mul_le_N e n
  have h3 := hA.N_le_D_mul f n
  have h4 := hA.D_mul_le_N f n
  have h5 := hA.N_le_D_mul (e + f) n
  have h6 := hA.D_mul_le_N (e + f) n
  have hs : (hA.N n e : ℝ) + hA.N n f ≤ hA.N n (e + f) := by
    exact_mod_cast hA.N_super he hf hef n
  have hu : (hA.N n (e + f) : ℝ) ≤ hA.N n e + hA.N n f + 2 := by
    exact_mod_cast hA.N_sub he hf hef n
  rw [add_mul]
  constructor <;> linarith

theorem D_zero : hA.D 0 = 0 := by
  have := hA.D_add (IsStarProjection.zero A) (IsStarProjection.zero A) (mul_zero 0)
  rw [add_zero] at this
  linarith

theorem D_sub {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) :
    hA.D (f - e) = hA.D f - hA.D e := by
  have := hA.D_add he (isStarProjection_sub he hf h) (mul_sub_self_eq_zero he hf h)
  rw [add_sub_cancel] at this
  linarith

/-- `D (s n 1) = 2⁻ⁿ`. -/
theorem D_scale_one (n : ℕ) : hA.D ((hA.scale n).s 1) = 1 / 2 ^ n := by
  set T := hA.scale n
  have key : ∀ k, k ≤ 2 ^ n → hA.D (T.s k) = k * hA.D (T.s 1) := by
    intro k
    induction k with
    | zero => intro; simp [T.zero, hA.D_zero]
    | succ k ih =>
      intro hk
      rw [show T.s (k + 1) = T.s k + (T.s (k + 1) - T.s k) by abel,
        hA.D_add (T.proj k) (T.sub_proj (by omega))
          (mul_sub_self_eq_zero (T.proj _) (T.proj _) (T.mono k)),
        ih (by omega), hA.D_sequiv (T.sub_proj (by omega)) (T.piece k (by omega))]
      push_cast; ring
  have := key (2 ^ n) le_rfl
  rw [T.top_eq, hA.D_one] at this
  push_cast at this
  rw [eq_div_iff (by positivity)]
  linarith

omit [Nontrivial A] in
/-- (D7): `D e = 0 ⇒ e = 0` (uses countable additivity of `~`). -/
theorem D_eq_zero {e : A} (he : IsStarProjection e) (h0 : hA.D e = 0) : e = 0 := by
  have hB := hA.baer
  have hN : ∀ n, hA.N n e = 0 := fun n => by
    have := hA.N_le_D_mul e n
    rw [h0, zero_mul] at this
    exact_mod_cast le_antisymm this (by positivity)
  set h : ℕ → A := fun n => (hA.scale n).s 1 with hh
  have hp : ∀ n, IsStarProjection (h n) := fun n => (hA.scale n).proj 1
  have h2 : ∀ n, (hA.scale (n + 1)).s 2 = h n := fun n => by
    simpa using hA.scale_two_mul n 1
  have hle : ∀ n, h (n + 1) ≤ₚ h n := fun n => by
    rw [← h2 n]; exact (hA.scale (n + 1)).mono 1
  set u : ℕ → A := fun n => h n - h (n + 1) with hu
  have hup : ∀ n, IsStarProjection (u n) := fun n => isStarProjection_sub (hp _) (hp n) (hle n)
  have hu_equiv : ∀ n, SEquiv (u n) (h (n + 1)) := fun n => by
    have h1 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    have := (hA.scale (n + 1)).piece 1 h1
    simp only [hu]
    rw [← h2 n]
    exact this
  -- `u n` are the differences of the increasing chain `1 - h n`
  have hFp : ∀ n, IsStarProjection (1 - h n) := fun n => (hp n).one_sub
  have hFmono : ∀ n, 1 - h n ≤ₚ 1 - h (n + 1) := fun n => by
    unfold PLE
    rw [sub_mul, one_mul, mul_sub, mul_one, PLE.mul_left (hp _) (hp n) (hle n)]
    abel
  have huo : ∀ i j, i ≠ j → u i * u j = 0 := fun i j hij => by
    have := chain_orth hFp hFmono hij
    simpa only [sub_sub_sub_cancel_left] using this
  have hsle : ∀ n, SLE e (u n) := fun n => by
    rcases hA.comparable _ _ ((hA.scale (n + 1)).proj 1) he with h' | h'
    · have := hA.le_N Nat.one_le_two_pow h'
      rw [hN] at this; omega
    · exact SLE.trans_sequiv hB he (hp _) h' (hu_equiv n).symm
  choose e' he'p he'u he'e using hsle
  have ho : ∀ i j, i ≠ j → e' i * e' j = 0 := fun i j hij =>
    PLE.mul_eq_zero (he'p i) (hup i) (he'u i) (PLE.mul_eq_zero' (he'u j) (huo i j hij))
  obtain ⟨E, hE⟩ := hB.exists_isPSup (Set.range e') (by rintro _ ⟨n, rfl⟩; exact he'p n)
  obtain ⟨E', hE'⟩ := hB.exists_isPSup (Set.range fun n => e' (n + 1))
    (by rintro _ ⟨n, rfl⟩; exact he'p _)
  have hEE' : SEquiv E E' := hA.addable e' (fun n => e' (n + 1)) E E' he'p (fun n => he'p _) ho
    (fun i j hij => ho _ _ (by omega))
    (fun n => SEquiv.trans hB (he'p n) (he'e n).symm (he'e (n + 1))) hE hE'
  have hE'E : E' ≤ₚ E := hE'.2.2 E hE.1 (by rintro _ ⟨n, rfl⟩; exact hE.2.1 _ ⟨n + 1, rfl⟩)
  have hEq : E' = E := hA.finite E E' hE.1 hE'.1 hE'E hEE'.symm
  have h0' : E' ≤ₚ 1 - e' 0 := hE'.2.2 _ (he'p 0).one_sub (by
    rintro _ ⟨n, rfl⟩
    unfold PLE
    rw [sub_mul, one_mul, ho 0 (n + 1) (by omega), sub_zero])
  have h00 : e' 0 ≤ₚ 1 - e' 0 := (hE.2.1 _ ⟨0, rfl⟩).trans (hEq ▸ h0')
  have hz : e' 0 = 0 := by
    unfold PLE at h00
    rw [sub_mul, one_mul, proj_mul_self (he'p 0), sub_self] at h00
    exact h00.symm
  exact SEquiv.eq_zero_left hB (hz ▸ he'e 0)

/-- (D9), the hard direction. -/
theorem sle_of_D_le {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : hA.D e ≤ hA.D f) : SLE e f := by
  rcases hA.comparable e f he hf with h' | ⟨f', hf', hf'e, hff'⟩
  · exact h'
  · have hD := hA.D_sub hf' he hf'e
    have := hA.D_sequiv hf hff'
    have hz := hA.D_eq_zero (isStarProjection_sub hf' he hf'e)
      (le_antisymm (by linarith) (hA.D_nonneg _))
    obtain rfl : e = f' := sub_eq_zero.1 hz
    exact SLE.of_sequiv hf hff'.symm

/-- (D8), the hard direction. -/
theorem sequiv_of_D_eq {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : hA.D e = hA.D f) : SEquiv e f := by
  obtain ⟨f', hf', hf'f, hef'⟩ := hA.sle_of_D_le he hf h.le
  have := hA.D_sequiv he hef'
  have hz := hA.D_eq_zero (isStarProjection_sub hf' hf hf'f)
    (by rw [hA.D_sub hf' hf hf'f]; linarith)
  rw [sub_eq_zero] at hz
  rw [hz]; exact hef'

/-- (D11): countable additivity. -/
theorem hasSum_D (e : ℕ → A) (E : A) (hp : ∀ n, IsStarProjection (e n))
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (hE : IsPSup (Set.range e) E) :
    HasSum (fun n => hA.D (e n)) (hA.D E) := by
  have hB := hA.baer
  have hpart : ∀ N, IsStarProjection (∑ i ∈ Finset.range N, e i) ∧
      (∑ i ∈ Finset.range N, e i) ≤ₚ E ∧
      hA.D (∑ i ∈ Finset.range N, e i) = ∑ i ∈ Finset.range N, hA.D (e i) := by
    intro N
    induction N with
    | zero => simp [IsStarProjection.zero, zero_ple, hA.D_zero]
    | succ N ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have horth : (∑ i ∈ Finset.range N, e i) * e N = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun i hi => ho i N (by simp at hi; omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ⟨h1.add (hp N) horth, add_ple h2 (hE.2.1 _ ⟨N, rfl⟩),
        by rw [hA.D_add h1 (hp N) horth, h3]⟩
  have hbound : ∀ N, ∑ i ∈ Finset.range N, hA.D (e i) ≤ hA.D E := fun N => by
    rw [← (hpart N).2.2]; exact hA.D_mono (SLE.of_ple (hpart N).1 (hpart N).2.1)
  have hsum : Summable fun n => hA.D (e n) :=
    summable_of_sum_range_le (fun n => hA.D_nonneg _) hbound
  have hle : ∑' n, hA.D (e n) ≤ hA.D E :=
    Real.tsum_le_of_sum_range_le (fun n => hA.D_nonneg _) hbound
  suffices hge : hA.D E ≤ ∑' n, hA.D (e n) by
    rw [← le_antisymm hle hge]
    exact hsum.hasSum
  by_contra hlt
  replace hlt := not_le.1 hlt
  set t := ∑' n, hA.D (e n) with ht
  have ht0 : 0 ≤ t := tsum_nonneg fun n => hA.D_nonneg _
  have hδ : 0 < hA.D E - t := sub_pos.2 hlt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (1 / (hA.D E - t)) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hδ] at hn₀
  have hsmall : hA.D ((hA.scale n₀).s 1) < hA.D E - t := by
    rw [hA.D_scale_one, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨g, hg, hgE, hsg⟩ :=
    hA.sle_of_D_le ((hA.scale n₀).proj 1) hE.1 (by linarith)
  have hDg : hA.D g < hA.D E - t := by rw [← hA.D_sequiv ((hA.scale n₀).proj 1) hsg]; exact hsmall
  have hg0 : g ≠ 0 := fun h0 =>
    (hA.scale n₀).s_one_ne_zero hB (SEquiv.eq_zero_left hB (h0 ▸ hsg))
  set E₀ := E - g with hE₀def
  have hE₀ : IsStarProjection E₀ := isStarProjection_sub hg hE.1 hgE
  have hE₀E : E₀ ≤ₚ E := sub_ple hE.1 hgE
  let Inv : ℕ → A → Prop := fun n F =>
    IsStarProjection F ∧ F ≤ₚ E₀ ∧ hA.D F = ∑ i ∈ Finset.range n, hA.D (e i)
  have step : ∀ n F, Inv n F → ∃ F', Inv (n + 1) F' ∧ F ≤ₚ F' ∧ SEquiv (e n) (F' - F) := by
    rintro n F ⟨hF, hFE, hDF⟩
    have hrest : IsStarProjection (E₀ - F) := isStarProjection_sub hF hE₀ hFE
    have hDrest : hA.D (e n) ≤ hA.D (E₀ - F) := by
      rw [hA.D_sub hF hE₀ hFE, hA.D_sub hg hE.1 hgE, hDF]
      have := hsum.sum_le_tsum (Finset.range (n + 1)) (fun i _ => hA.D_nonneg (e i))
      rw [Finset.sum_range_succ] at this
      linarith
    obtain ⟨f, hf, hfle, hef⟩ := hA.sle_of_D_le (hp n) hrest hDrest
    have hFf : F * f = 0 := PLE.mul_eq_zero' hfle (mul_sub_self_eq_zero hF hE₀ hFE)
    refine ⟨F + f, ⟨hF.add hf hFf, add_ple hFE (hfle.trans (sub_ple hE₀ hFE)), ?_⟩,
      ple_add_left hF hf hFf, by rwa [add_sub_cancel_left]⟩
    rw [hA.D_add hF hf hFf, hDF, Finset.sum_range_succ, hA.D_sequiv (hp n) hef]
  let seq : (n : ℕ) → {F : A // Inv n F} := fun n =>
    Nat.rec (motive := fun n => {F : A // Inv n F})
      ⟨0, IsStarProjection.zero A, zero_ple _, by simp [hA.D_zero]⟩
      (fun n F => ⟨Classical.choose (step n F.val F.property), (Classical.choose_spec (step n F.val F.property)).1⟩)
      n
  have hseq : ∀ n, (seq n).val ≤ₚ (seq (n + 1)).val ∧ SEquiv (e n) ((seq (n + 1)).val - (seq n).val) :=
    fun n => (Classical.choose_spec (step n (seq n).val (seq n).property)).2
  set F : ℕ → A := fun n => (seq n).val with hFdef
  have hFp : ∀ n, IsStarProjection (F n) := fun n => (seq n).property.1
  have hFmono : ∀ n, F n ≤ₚ F (n + 1) := fun n => (hseq n).1
  set f : ℕ → A := fun n => F (n + 1) - F n with hfdef
  have hfp : ∀ n, IsStarProjection (f n) := fun n =>
    isStarProjection_sub (hFp n) (hFp _) (hFmono n)
  have hfo : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij => chain_orth hFp hFmono hij
  obtain ⟨G, hG⟩ := hB.exists_isPSup (Set.range f) (by rintro _ ⟨n, rfl⟩; exact hfp n)
  have hEG : SEquiv E G := hA.addable e f E G hp hfp ho hfo (fun n => (hseq n).2) hE hG
  have hGE₀ : G ≤ₚ E₀ := hG.2.2 _ hE₀ (by
    rintro _ ⟨n, rfl⟩
    exact (sub_ple (hFp _) (hFmono n)).trans (seq (n + 1)).property.2.1)
  have hGE : G = E := hA.finite E G hE.1 hG.1 (hGE₀.trans hE₀E) hEG.symm
  apply hg0
  have h1 : E ≤ₚ E - g := by
    have := hGE₀
    rw [hGE] at this
    exact this
  unfold PLE at h1
  rw [sub_mul, proj_mul_self hE.1, sub_eq_self] at h1
  rwa [PLE.mul_left hg hE.1 hgE] at h1

/-- `D (e ∨ f) ≤ D e + D f`. -/
theorem D_sup_le_add {e f u : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hu : IsPSup {e, f} u) : hA.D u ≤ hA.D e + hA.D f := by
  have hfu : f ≤ₚ u := hu.2.1 f (Set.mem_insert_of_mem _ rfl)
  have h1 := hA.D_mono (hA.parallelogram e f u he hf hu)
  rw [hA.D_sub hf hu.1 hfu] at h1
  linarith

/-- Countable subadditivity: `D (sup rₙ) ≤ Σ D rₙ`. -/
theorem D_le_tsum (r : ℕ → A) (E : A) (hr : ∀ n, IsStarProjection (r n))
    (hE : IsPSup (Set.range r) E) (hs : Summable fun n => hA.D (r n)) :
    hA.D E ≤ ∑' n, hA.D (r n) := by
  have hB := hA.baer
  have step : ∀ n (v : {v : A // IsStarProjection v}), ∃ w, IsPSup {r n, v.val} w :=
    fun n v => hB.exists_isPSup _ (by rintro p (rfl | rfl); exacts [hr n, v.property])
  let V : (n : ℕ) → {v : A // IsStarProjection v} := fun n =>
    Nat.rec (motive := fun _ => {v : A // IsStarProjection v}) ⟨0, IsStarProjection.zero A⟩
      (fun n v => ⟨Classical.choose (step n v), (Classical.choose_spec (step n v)).1⟩) n
  have hV : ∀ n, IsPSup {r n, (V n).val} (V (n + 1)).val := fun n =>
    Classical.choose_spec (step n (V n))
  set v : ℕ → A := fun n => (V n).val with hvdef
  have hvp : ∀ n, IsStarProjection (v n) := fun n => (V n).property
  have hvmono : ∀ n, v n ≤ₚ v (n + 1) := fun n => (hV n).2.1 _ (Set.mem_insert_of_mem _ rfl)
  have hrv : ∀ n, r n ≤ₚ v (n + 1) := fun n => (hV n).2.1 _ (Set.mem_insert _ _)
  set d : ℕ → A := fun n => v (n + 1) - v n with hddef
  have hdp : ∀ n, IsStarProjection (d n) := fun n =>
    isStarProjection_sub (hvp n) (hvp (n + 1)) (hvmono n)
  have hdo : ∀ i j, i ≠ j → d i * d j = 0 := fun i j hij => chain_orth hvp hvmono hij
  have hvE : ∀ n, v n ≤ₚ E := by
    intro n
    induction n with
    | zero => exact zero_ple E
    | succ n ih =>
      exact (hV n).2.2 E hE.1 (by rintro p (rfl | rfl); exacts [hE.2.1 _ ⟨n, rfl⟩, ih])
  have hdE : IsPSup (Set.range d) E := by
    refine ⟨hE.1, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (sub_ple (hvp (n + 1)) (hvmono n)).trans (hvE (n + 1))
    · intro q hq hub
      have hvq : ∀ n, v n ≤ₚ q := by
        intro n
        induction n with
        | zero => exact zero_ple q
        | succ n ih =>
          rw [show v (n + 1) = v n + d n by simp only [hddef]; abel]
          exact add_ple ih (hub _ ⟨n, rfl⟩)
      exact hE.2.2 q hq (by rintro _ ⟨n, rfl⟩; exact (hrv n).trans (hvq (n + 1)))
  exact hasSum_le (fun n => hA.D_mono (hA.parallelogram (r n) (v n) (v (n + 1)) (hr n) (hvp n)
    (hV n))) (hA.hasSum_D d E hdp hdo hdE) hs.hasSum

/-- **Berberian 19.2 / 19.4 (factor case).**  The dimension function of a nontrivial finite
Baer \*-ring satisfying `DimensionAxioms`. -/
noncomputable def dimensionFunction : DimensionFunction A where
  D := hA.D
  nonneg e _ := hA.D_nonneg e
  le_one e _ := hA.D_le_one e
  map_one := hA.D_one
  map_zero := hA.D_zero
  sequiv _ _ he h := hA.D_sequiv he h
  add _ _ he hf h := hA.D_add he hf h
  eq_zero _ he h := hA.D_eq_zero he h
  sequiv_iff _ _ he hf := ⟨hA.D_sequiv he, hA.sequiv_of_D_eq he hf⟩
  sle_iff _ _ he hf := ⟨hA.D_mono, hA.sle_of_D_le he hf⟩
  hasSum := hA.hasSum_D
  sup_le_add _ _ _ he hf hu := hA.D_sup_le_add he hf hu
  le_tsum := hA.D_le_tsum

omit hA in
/-- A nontrivial Baer \*-ring satisfying `DimensionAxioms` has a dimension function. -/
theorem nonempty_dimensionFunction (hA : DimensionAxioms A) : Nonempty (DimensionFunction A) :=
  ⟨hA.dimensionFunction⟩

end DimensionAxioms

end BaerStar

end DartLean
