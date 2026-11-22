module

public import DartLean.Slop.BaerStar.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # The dimension-function interface (Berberian §19, factor case)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), §19, pp. 95–96:
Theorem 19.2 (D1)–(D4) and Theorem 19.4 (D5)–(D9), (D11).

For a **factor** the centre-valued dimension `D : P(A) → C(X)` is scalar valued (`X` is a point),
so a dimension function is a map `D : A → ℝ` whose values on projections satisfy

* (D1) `e ~ f ⇒ D e = D f`                    (`DimensionFunction.sequiv`)
* (D2)/(D5) `0 ≤ D e ≤ 1`                      (`nonneg`, `le_one`)
* (D3) `D 1 = 1` (and `D 0 = 0`; `0, 1` are the only central projections of a factor)
* (D4) `e f = 0 ⇒ D (e + f) = D e + D f`       (`add`)
* (D6) is vacuous for a factor
* (D7) `D e = 0 ⇔ e = 0`                        (`eq_zero`)
* (D8) `e ~ f ⇔ D e = D f`                     (`sequiv_iff`)
* (D9) `e ≾ f ⇔ D e ≤ D f`                     (`sle_iff`)
* (D11) orthogonal `eₙ` with supremum `e` ⇒ `D e = Σ D eₙ` (`hasSum`; countable form, which is
  what the rank-completion construction consumes; in a factor every orthogonal
  family of non-zero projections is countable, Berberian 19.5); the version for an arbitrary
  orthogonal *set* of projections is derived below (`DimensionFunction.hasSum_set`)

and two consequences of the parallelogram law (axiom H, Berberian 12.13) that route E′ needs:

* `D (e ∨ f) ≤ D e + D f`                       (`sup_le_add`)
* countable subadditivity `D (sup rₙ) ≤ Σ D rₙ` for *arbitrary* projections `rₙ` (`le_tsum`).

Here `~` is \*-equivalence `SEquiv`, `≾` is `SLE`, `≤ₚ` is `PLE` and `sup` is `IsPSup`, all from
`DartLean.Slop.BaerStar.Basic`.  The construction of such a `D` from the axioms of §19 is in
`DartLean.Slop.BaerStar.Dimension` (`DimensionAxioms.dimensionFunction`).
-/

namespace DartLean

namespace BaerStar

/-- A (scalar-valued) **dimension function** on the projections of a \*-ring `A`
(Berberian 19.2, 19.4, factor case). -/
structure DimensionFunction (A : Type*) [Ring A] [StarRing A] where
  /-- The dimension of a projection (junk on non-projections). -/
  D : A → ℝ
  /-- (D2) -/
  nonneg : ∀ e : A, IsStarProjection e → 0 ≤ D e
  /-- (D5) -/
  le_one : ∀ e : A, IsStarProjection e → D e ≤ 1
  /-- (D3) for the central projection `1`. -/
  map_one : D 1 = 1
  /-- (D3) for the central projection `0`. -/
  map_zero : D 0 = 0
  /-- (D1) -/
  sequiv : ∀ e f : A, IsStarProjection e → SEquiv e f → D e = D f
  /-- (D4) -/
  add : ∀ e f : A, IsStarProjection e → IsStarProjection f → e * f = 0 → D (e + f) = D e + D f
  /-- (D7) -/
  eq_zero : ∀ e : A, IsStarProjection e → D e = 0 → e = 0
  /-- (D8) -/
  sequiv_iff : ∀ e f : A, IsStarProjection e → IsStarProjection f → (SEquiv e f ↔ D e = D f)
  /-- (D9) -/
  sle_iff : ∀ e f : A, IsStarProjection e → IsStarProjection f → (SLE e f ↔ D e ≤ D f)
  /-- (D11), countable form: `D (sup eₙ) = Σ D eₙ` for an orthogonal sequence. -/
  hasSum : ∀ (e : ℕ → A) (E : A), (∀ n, IsStarProjection (e n)) →
    (∀ i j, i ≠ j → e i * e j = 0) → IsPSup (Set.range e) E → HasSum (fun n => D (e n)) (D E)
  /-- `D (e ∨ f) ≤ D e + D f` (from axiom H). -/
  sup_le_add : ∀ e f u : A, IsStarProjection e → IsStarProjection f → IsPSup {e, f} u →
    D u ≤ D e + D f
  /-- Countable subadditivity: `D (sup rₙ) ≤ Σ D rₙ` for arbitrary projections `rₙ`. -/
  le_tsum : ∀ (r : ℕ → A) (E : A), (∀ n, IsStarProjection (r n)) → IsPSup (Set.range r) E →
    Summable (fun n => D (r n)) → D E ≤ ∑' n, D (r n)

namespace DimensionFunction

variable {A : Type*} [Ring A] [StarRing A] (d : DimensionFunction A) {e f : A}

/-- `D` is monotone for the order of projections. -/
theorem mono (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) : d.D e ≤ d.D f :=
  (d.sle_iff e f he hf).1 (SLE.of_ple he h)

/-- `D (f - e) = D f - D e` for `e ≤ f`. -/
theorem sub (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) :
    d.D (f - e) = d.D f - d.D e := by
  have := d.add e (f - e) he (isStarProjection_sub he hf h) (mul_sub_self_eq_zero he hf h)
  rw [add_sub_cancel] at this
  linarith

/-- `D (1 - e) = 1 - D e`. -/
theorem one_sub (he : IsStarProjection e) : d.D (1 - e) = 1 - d.D e := by
  rw [d.sub he (IsStarProjection.one A) (ple_one e), d.map_one]

/-- `D e = 1 ⇔ e = 1`. -/
theorem eq_one_iff (he : IsStarProjection e) : d.D e = 1 ↔ e = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ d.map_one⟩
  have := d.eq_zero (1 - e) he.one_sub (by rw [d.one_sub he, h, sub_self])
  exact (sub_eq_zero.1 this).symm

/-- `D e ≠ 0` for a non-zero projection. -/
theorem pos (he : IsStarProjection e) (h0 : e ≠ 0) : 0 < d.D e :=
  lt_of_le_of_ne (d.nonneg e he) fun h => h0 (d.eq_zero e he h.symm)

/-- Finite orthogonal sums: `D (Σ_{p ∈ s} p) = Σ_{p ∈ s} D p`, and the sum lies below any
common upper bound. -/
theorem finset_sum {P : Set A} (hp : ∀ p ∈ P, IsStarProjection p)
    (ho : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) {E : A} (hE : ∀ p ∈ P, p ≤ₚ E)
    (s : Finset P) :
    IsStarProjection (∑ p ∈ s, (p : A)) ∧ (∑ p ∈ s, (p : A)) ≤ₚ E ∧
      d.D (∑ p ∈ s, (p : A)) = ∑ p ∈ s, d.D p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨IsStarProjection.zero A, zero_ple E, d.map_zero⟩
  | insert a s has ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have horth : (a : A) * ∑ p ∈ s, (p : A) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun p hps => ho a a.property p p.property fun h => has ?_
      rwa [show a = p from Subtype.ext h]
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨(hp a a.property).add h1 horth, add_ple (hE a a.property) h2,
      by rw [d.add _ _ (hp a a.property) h1 horth, h3]⟩

/-- (D11) for an **arbitrary** orthogonal family `P` of projections with supremum `E`:
`D E = Σ_{p ∈ P} D p`.  (Only countably many `p ∈ P` are non-zero, Berberian 19.5; we enumerate
them and apply the sequential field `hasSum`.) -/
theorem hasSum_set (P : Set A) (E : A) (hp : ∀ p ∈ P, IsStarProjection p)
    (ho : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) (hE : IsPSup P E) :
    HasSum (fun p : P => d.D p) (d.D E) := by
  classical
  -- countably many non-zero members
  have hbound : ∀ s : Finset P, ∑ p ∈ s, d.D p ≤ d.D E := fun s => by
    obtain ⟨h1, h2, h3⟩ := d.finset_sum hp ho hE.2.1 s
    rw [← h3]; exact d.mono h1 hE.1 h2
  have hsum : Summable fun p : P => d.D p :=
    summable_of_sum_le (fun p => d.nonneg _ (hp p p.property)) hbound
  set S : Set A := {x | x ∈ P ∧ x ≠ 0} with hS
  have hSc : S.Countable := by
    have := hsum.countable_support
    refine (this.image Subtype.val).mono ?_
    rintro x ⟨hxP, hx0⟩
    exact ⟨⟨x, hxP⟩, fun h => hx0 (d.eq_zero x (hp x hxP) h), rfl⟩
  have : Countable S := hSc.to_subtype
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat S
  let e : ℕ → A := Function.extend ι (fun x : S => x.val) 0
  have he_ι : ∀ x : S, e (ι x) = x.val := fun x => hι.extend_apply _ _ x
  have he_out : ∀ n, n ∉ Set.range ι → e n = 0 := fun n hn => by
    simp only [e]
    rw [Function.extend_apply' _ _ _ (fun h => hn h), Pi.zero_apply]
  have hcases : ∀ n, (∃ x : S, e n = x.val ∧ ι x = n) ∨ e n = 0 := fun n => by
    by_cases h : n ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := h; exact Or.inl ⟨x, he_ι x, rfl⟩
    · exact Or.inr (he_out n h)
  have hep : ∀ n, IsStarProjection (e n) := fun n => by
    rcases hcases n with ⟨x, hx, -⟩ | hx
    · rw [hx]; exact hp _ x.property.1
    · rw [hx]; exact IsStarProjection.zero A
  have heo : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij => by
    rcases hcases i with ⟨x, hx, hxi⟩ | hx
    · rcases hcases j with ⟨y, hy, hyj⟩ | hy
      · rw [hx, hy]
        refine ho _ x.property.1 _ y.property.1 fun h => hij ?_
        rw [← hxi, ← hyj, show x = y from Subtype.ext h]
      · rw [hy, mul_zero]
    · rw [hx, zero_mul]
  have heE : IsPSup (Set.range e) E := by
    refine ⟨hE.1, ?_, fun q hq hub => hE.2.2 q hq fun p hpP => ?_⟩
    · rintro _ ⟨n, rfl⟩
      rcases hcases n with ⟨x, hx, -⟩ | hx
      · rw [hx]; exact hE.2.1 _ x.property.1
      · rw [hx]; exact zero_ple E
    · by_cases hp0 : p = 0
      · rw [hp0]; exact zero_ple q
      · have := hub _ ⟨ι ⟨p, hpP, hp0⟩, rfl⟩
        rwa [he_ι] at this
  have h1 := d.hasSum e E hep heo heE
  -- transfer along `ι : S → ℕ`
  have h2 : HasSum (fun x : S => d.D x.val) (d.D E) := by
    have := (hι.hasSum_iff (f := fun n => d.D (e n)) (a := d.D E)
      fun n hn => by simp only [he_out n hn, d.map_zero]).2 h1
    simpa only [Function.comp_def, he_ι] using this
  -- transfer along the inclusion `S → P`
  let j : S → P := fun x => ⟨x.val, x.property.1⟩
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (by simpa [j] using congrArg Subtype.val h)
  refine (hj.hasSum_iff (f := fun p : P => d.D p) (a := d.D E) fun p hpj => ?_).1 h2
  have : (p : A) = 0 := by
    by_contra h0
    exact hpj ⟨⟨p, p.property, h0⟩, rfl⟩
  simp only [this, d.map_zero]

end DimensionFunction

end BaerStar

end DartLean
