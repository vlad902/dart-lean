module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.Fields.TranscendenceAutomorphism
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# Independent valuation subrings of a field, and `V₁ + V₂ = K`

This file supplies the *downstream* half of Vámos's Theorem A (P. Vámos, *Multiply maximally
complete fields*, J. London Math. Soc. (2) **12** (1975), 103–111): given **one** archimedean
maximal valuation subring of an algebraically closed field `K`, it produces **two** of them whose
sum is all of `K` — which is exactly DaRT's hypothesis for `RING_000146`
(`DartLean/Slop/Rings/R_146/Def.lean`).

## Main results

* `IndepVal.IsArchimedean` — the rank-one condition, phrased purely by membership: for every
  `x : K` and every nonunit `z` of `V`, some `x * z ^ n` lies in `V`.  (For the Hahn-series
  valuation subring over an archimedean value group this is immediate.)
* `IndepVal.eq_top_of_lt` — an archimedean valuation subring has **no proper coarsening**:
  `V ≤ W`, `V ≠ W` forces `W = ⊤`.  (Mathlib's `ValuationSubring.eq_self_or_eq_top_of_le` says
  this under `Ring.KrullDimLE 1`; the archimedean hypothesis is what we can actually supply.)
* `IndepVal.exists_nonunit_inv_nonunit` — two distinct proper archimedean valuation subrings are
  *incomparable*, and therefore admit `z` with `z ∈ V.nonunits` and `z⁻¹ ∈ W.nonunits`.
* `IndepVal.add_eq_of_nonunit` — **`V + W = K`** for any such `z`: the decomposition is
  `x = x·zⁿ/(1+zⁿ) + x·z⁻ⁿ/(1+z⁻ⁿ)`, with `n` large enough that archimedeanness puts the first
  numerator in `V` and the second in `W`.  This is Vámos's definition of *independence*
  (§1, p. 103: "`v₁` and `v₂` are independent if `K_{v₁} + K_{v₂} = K`").
* `IndepVal.mapEquiv` and its transport lemmas — a ring isomorphism of fields carries valuation
  subrings to valuation subrings, preserving archimedeanness and
  `Torch.IsMaximalValuationRing`.
* `IndepVal.exists_pair_of_isAlgClosed` — **the packaged statement**: an algebraically closed
  field with one archimedean maximal valuation subring `V` that contains the constants but is not
  the whole field and is not itself contained in the constants has *two* maximal valuation
  subrings summing to `K`.  The second one is `σ(V)` for an automorphism `σ` moving a
  transcendental element of `V` to one outside `V` (`TranscendenceAutomorphism.lean`).

Nothing here needs pseudo-convergence, linear compactness or immediate extensions: the input
`Torch.IsMaximalValuationRing V` is transported as a black box.
-/

noncomputable section

universe u

namespace DartLean

namespace IndepVal

open ValuationSubring

variable {K : Type u} [Field K]

/-! ### Archimedean valuation subrings -/

/-- A valuation subring `V` of `K` is **archimedean** if for every `x : K` and every nonunit `z`
of `V` some power `x * z ^ n` lies in `V`.

In terms of the value group this says that the negative part of `Γ_V` is cofinal under the
multiples of any positive element, i.e. that `Γ_V` is an archimedean ordered group — equivalently
that `V` has rank at most one. -/
def IsArchimedean (V : ValuationSubring K) : Prop :=
  ∀ x z : K, z ∈ V.nonunits → ∃ n : ℕ, x * z ^ n ∈ V

/-- Once `x * z ^ n` lies in `V`, so does every later power: `z` itself lies in `V`. -/
theorem mem_of_mem_of_le {V : ValuationSubring K} {x z : K} (hz : z ∈ V.nonunits) {n : ℕ}
    (hn : x * z ^ n ∈ V) {m : ℕ} (hnm : n ≤ m) : x * z ^ m ∈ V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => simpa using hn
  | succ e ih =>
    have : x * z ^ (n + (e + 1)) = (x * z ^ (n + e)) * z := by ring
    rw [this]
    exact V.mul_mem _ _ ih (V.nonunits_subset hz)

/-- An archimedean valuation subring has **no proper coarsening** other than `K` itself: if
`V ≤ W` and `V ≠ W` then `W = ⊤`.  (Rank one, in elementary form.) -/
theorem eq_top_of_lt {V W : ValuationSubring K} (hV : IsArchimedean V) (hle : V ≤ W)
    (hne : V ≠ W) : W = ⊤ := by
  -- pick `x ∈ W \ V`; then `x⁻¹` is a nonunit of `V`, and multiplying by large powers of it
  -- drags every element of `K` into `V ≤ W`.
  obtain ⟨x, hxW, hxV⟩ : ∃ x, x ∈ W ∧ x ∉ V := by
    by_contra h
    exact hne (le_antisymm hle fun y hy => by
      by_contra hy'; exact h ⟨y, hy, hy'⟩)
  have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
  have hc : x⁻¹ ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    exact Or.inr (by rwa [inv_inv])
  refine ValuationSubring.ext _ _ fun y => ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨n, hn⟩ := hV y x⁻¹ hc
  have hxn : (x ^ n : K) ≠ 0 := pow_ne_zero _ hx0
  have : y = (y * (x⁻¹) ^ n) * x ^ n := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  rw [this]
  exact W.mul_mem _ _ (hle hn) (pow_mem hxW n)

/-- Two **distinct proper** archimedean valuation subrings are incomparable, so there is a `z`
which is a nonunit of `V` and whose inverse is a nonunit of `W`.  This `z` is what makes the
approximation argument in `add_eq_of_nonunit` run. -/
theorem exists_nonunit_inv_nonunit {V W : ValuationSubring K} (hV : IsArchimedean V)
    (hW : IsArchimedean W) (hVW : V ≠ W) (hVtop : V ≠ ⊤) (hWtop : W ≠ ⊤) :
    ∃ z : K, z ≠ 0 ∧ z ∈ V.nonunits ∧ z⁻¹ ∈ W.nonunits := by
  have hnotVW : ¬ V ≤ W := fun h => hWtop (eq_top_of_lt hV h hVW)
  have hnotWV : ¬ W ≤ V := fun h => hVtop (eq_top_of_lt hW h (Ne.symm hVW))
  obtain ⟨u, huV, huW⟩ : ∃ u, u ∈ V ∧ u ∉ W := by
    by_contra h
    exact hnotVW fun y hy => by by_contra hy'; exact h ⟨y, hy, hy'⟩
  obtain ⟨w, hwW, hwV⟩ : ∃ w, w ∈ W ∧ w ∉ V := by
    by_contra h
    exact hnotWV fun y hy => by by_contra hy'; exact h ⟨y, hy, hy'⟩
  have hu0 : u ≠ 0 := fun h => huW (h ▸ W.zero_mem)
  have hw0 : w ≠ 0 := fun h => hwV (h ▸ V.zero_mem)
  refine ⟨u * w⁻¹, mul_ne_zero hu0 (inv_ne_zero hw0), ?_, ?_⟩
  · -- `(u/w)⁻¹ = w/u ∉ V`, else `w = (w/u)·u ∈ V`
    rw [ValuationSubring.mem_nonunits_iff_or]
    refine Or.inr fun hmem => hwV ?_
    rw [mul_inv_rev, inv_inv] at hmem
    have : w = (w * u⁻¹) * u := by field_simp
    rw [this]
    exact V.mul_mem _ _ hmem huV
  · -- `((u/w)⁻¹)⁻¹ = u/w ∉ W`, else `u = (u/w)·w ∈ W`
    rw [ValuationSubring.mem_nonunits_iff_or, inv_inv]
    refine Or.inr fun hmem => huW ?_
    have : u = (u * w⁻¹) * w := by field_simp
    rw [this]
    exact W.mul_mem _ _ hmem hwW

/-! ### The sum of two independent valuation subrings is the whole field -/

/-- A positive power of a nonunit is a nonunit. -/
theorem pow_mem_nonunits {V : ValuationSubring K} {z : K} (hz : z ∈ V.nonunits) {n : ℕ}
    (hn : n ≠ 0) : z ^ n ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hz ⊢
  rw [map_pow]
  exact pow_lt_one₀ zero_le hz hn

/-- If `z` is a nonunit of `V` then `1 + z` is a **unit** of `V`: its valuation is `1`. -/
theorem valuation_one_add_eq_one {V : ValuationSubring K} {z : K} (hz : z ∈ V.nonunits) :
    V.valuation (1 + z) = 1 := by
  rw [ValuationSubring.mem_nonunits_iff] at hz
  have hne : V.valuation 1 ≠ V.valuation z := by
    rw [map_one]; exact fun h => absurd (h ▸ hz) (lt_irrefl _)
  rw [Valuation.map_add_of_distinct_val _ hne, map_one]
  exact (max_eq_left hz.le)

/-- `1 + z` and its inverse lie in `V`, for `z` a nonunit of `V`. -/
theorem one_add_mem {V : ValuationSubring K} {z : K} (hz : z ∈ V.nonunits) :
    (1 + z) ∈ V ∧ (1 + z)⁻¹ ∈ V ∧ (1 + z : K) ≠ 0 := by
  have hval := valuation_one_add_eq_one hz
  have h0 : (1 + z : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact zero_ne_one hval
  refine ⟨V.mem_of_valuation_le_one _ hval.le, V.mem_of_valuation_le_one _ ?_, h0⟩
  rw [map_inv₀, hval, inv_one]

/-- **`V + W = K`.**  Given `z` a nonunit of `V` whose inverse is a nonunit of `W`, every `x : K`
splits as `x = a + b` with `a ∈ V`, `b ∈ W`.

The decomposition is the classical two-valuation approximation trick
`x = x·zⁿ/(1+zⁿ) + x·z⁻ⁿ/(1+z⁻ⁿ)`: both denominators are units (of `V`, resp. `W`) by
`valuation_one_add_eq_one`, and archimedeanness of `V` and of `W` supplies a *single* `n` making
`x·zⁿ ∈ V` and `x·z⁻ⁿ ∈ W`. -/
theorem add_eq_of_nonunit {V W : ValuationSubring K} (hV : IsArchimedean V)
    (hW : IsArchimedean W) {z : K} (hz0 : z ≠ 0) (hz : z ∈ V.nonunits) (hz' : z⁻¹ ∈ W.nonunits)
    (x : K) : ∃ a ∈ V, ∃ b ∈ W, x = a + b := by
  obtain ⟨n₁, hn₁⟩ := hV x z hz
  obtain ⟨n₂, hn₂⟩ := hW x z⁻¹ hz'
  set n := max n₁ n₂ + 1 with hn
  have hxV : x * z ^ n ∈ V :=
    mem_of_mem_of_le hz hn₁ (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hxW : x * (z⁻¹) ^ n ∈ W :=
    mem_of_mem_of_le hz' hn₂ (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hnz : n ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨huV, huV', hu0⟩ := one_add_mem (pow_mem_nonunits hz hnz)
  obtain ⟨hwW, hwW', hw0⟩ := one_add_mem (pow_mem_nonunits hz' hnz)
  refine ⟨(x * z ^ n) * (1 + z ^ n)⁻¹, V.mul_mem _ _ hxV huV',
    (x * (z⁻¹) ^ n) * (1 + (z⁻¹) ^ n)⁻¹, W.mul_mem _ _ hxW hwW', ?_⟩
  have hzn : (z ^ n : K) ≠ 0 := pow_ne_zero _ hz0
  rw [inv_pow] at hw0 ⊢
  -- `1 + z⁻ⁿ = (1 + zⁿ)·z⁻ⁿ`, so `(1 + z⁻ⁿ)⁻¹ = zⁿ·(1 + zⁿ)⁻¹` and the second summand
  -- collapses to `x·(1 + zⁿ)⁻¹`.
  have h0 : (1 : K) + (z ^ n)⁻¹ = (1 + z ^ n) * (z ^ n)⁻¹ := by
    field_simp
    ring
  have h1 : (1 + (z ^ n)⁻¹)⁻¹ = z ^ n * (1 + z ^ n)⁻¹ := by
    rw [h0, mul_inv_rev, inv_inv]
  have h2 : x * (z ^ n)⁻¹ * (z ^ n * (1 + z ^ n)⁻¹) = x * (1 + z ^ n)⁻¹ := by
    field_simp
  rw [h1, h2, show x * z ^ n * (1 + z ^ n)⁻¹ + x * (1 + z ^ n)⁻¹
      = (x * (1 + z ^ n)) * (1 + z ^ n)⁻¹ by ring, mul_assoc, mul_inv_cancel₀ hu0, mul_one]

/-! ### Transport along a ring isomorphism -/

variable {L : Type u} [Field L]

/-- The image of a valuation subring of `K` under a ring isomorphism `K ≃+* L`. -/
def mapEquiv (φ : K ≃+* L) (V : ValuationSubring K) : ValuationSubring L :=
  ValuationSubring.ofSubring (V.toSubring.map (φ : K →+* L)) (by
    intro x
    rcases V.mem_or_inv_mem (φ.symm x) with h | h
    · exact Or.inl ⟨φ.symm x, h, by simp⟩
    · exact Or.inr ⟨(φ.symm x)⁻¹, h, by rw [map_inv₀]; simp⟩)

@[simp]
theorem mem_mapEquiv {φ : K ≃+* L} {V : ValuationSubring K} {x : L} :
    x ∈ mapEquiv φ V ↔ φ.symm x ∈ V := by
  rw [mapEquiv, ValuationSubring.mem_ofSubring]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨φ.symm x, h, by simp⟩

theorem mapEquiv_apply_mem {φ : K ≃+* L} {V : ValuationSubring K} {x : K} (hx : x ∈ V) :
    φ x ∈ mapEquiv φ V := by simp [hx]

/-- `V` and its image are isomorphic as rings, so any ring-theoretic property transports. -/
def mapEquivRingEquiv (φ : K ≃+* L) (V : ValuationSubring K) : V ≃+* mapEquiv φ V where
  toFun a := ⟨φ a, mapEquiv_apply_mem a.property⟩
  invFun b := ⟨φ.symm b, mem_mapEquiv.mp b.property⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

/-- A proper valuation subring stays proper under a field isomorphism. -/
theorem mapEquiv_ne_top {φ : K ≃+* L} {V : ValuationSubring K} (hV : V ≠ ⊤) :
    mapEquiv φ V ≠ ⊤ := by
  intro h
  refine hV (ValuationSubring.ext _ _ fun y => ⟨fun _ => trivial, fun _ => ?_⟩)
  have : φ y ∈ mapEquiv φ V := h ▸ trivial
  simpa using this

theorem IsArchimedean.mapEquiv {V : ValuationSubring K} (h : IsArchimedean V) (φ : K ≃+* L) :
    IsArchimedean (IndepVal.mapEquiv φ V) := by
  intro x z hz
  have hz' : φ.symm z ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or] at hz ⊢
    rcases hz with h0 | hinv
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr fun hmem => hinv (by rw [← map_inv₀] at hmem; simpa using hmem)
  obtain ⟨n, hn⟩ := h (φ.symm x) (φ.symm z) hz'
  exact ⟨n, by simpa using hn⟩

theorem IsMaximalValuationRing.mapEquiv {V : ValuationSubring K}
    (h : Torch.IsMaximalValuationRing V) (φ : K ≃+* L) :
    Torch.IsMaximalValuationRing (IndepVal.mapEquiv φ V) :=
  DartLean.Torch.IsMaximalValuationRing.of_ringEquiv' (mapEquivRingEquiv φ V) h

/-- Transport of the whole conclusion along a field isomorphism. -/
theorem exists_pair_mapEquiv (φ : K ≃+* L)
    (h : ∃ V₁ V₂ : ValuationSubring K, Torch.IsMaximalValuationRing V₁ ∧
      Torch.IsMaximalValuationRing V₂ ∧ V₁ ≠ ⊤ ∧ V₂ ≠ ⊤ ∧
      ∀ x : K, ∃ a ∈ V₁, ∃ b ∈ V₂, x = a + b) :
    ∃ V₁ V₂ : ValuationSubring L, Torch.IsMaximalValuationRing V₁ ∧
      Torch.IsMaximalValuationRing V₂ ∧ V₁ ≠ ⊤ ∧ V₂ ≠ ⊤ ∧
      ∀ x : L, ∃ a ∈ V₁, ∃ b ∈ V₂, x = a + b := by
  obtain ⟨V₁, V₂, h₁, h₂, ht₁, ht₂, hsum⟩ := h
  refine ⟨mapEquiv φ V₁, mapEquiv φ V₂, IsMaximalValuationRing.mapEquiv h₁ φ,
    IsMaximalValuationRing.mapEquiv h₂ φ, mapEquiv_ne_top ht₁, mapEquiv_ne_top ht₂, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hx⟩ := hsum (φ.symm x)
  refine ⟨φ a, mapEquiv_apply_mem ha, φ b, mapEquiv_apply_mem hb, ?_⟩
  rw [← map_add, ← hx, RingEquiv.apply_symm_apply]

/-! ### Producing the second valuation subring by an automorphism -/

/-- **One archimedean maximal valuation subring of an algebraically closed field yields two whose
sum is the field.**

`V₂` is `σ(V)` for a field automorphism `σ` fixing the constants `k` and carrying a transcendental
`a ∈ V` to a transcendental `b ∉ V` (`DartLean.exists_ringEquiv_of_transcendental`).  Then
`b ∈ V₂ \ V`, so `V ≠ V₂`, both are proper, and `add_eq_of_nonunit` applies.

This is the `n = 2` case of Vámos's Theorem A once the *input* — a single maximal valuation
subring — is available. -/
theorem exists_pair_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] [Algebra k K]
    [IsAlgClosed K] (V : ValuationSubring K) (hmax : Torch.IsMaximalValuationRing V)
    (harch : IsArchimedean V) (hconst : ∀ c : k, algebraMap k K c ∈ V)
    {a : K} (haV : a ∈ V) (ha : ∀ c : k, algebraMap k K c ≠ a)
    {b : K} (hbV : b ∉ V) :
    ∃ V₁ V₂ : ValuationSubring K, Torch.IsMaximalValuationRing V₁ ∧
      Torch.IsMaximalValuationRing V₂ ∧ V₁ ≠ ⊤ ∧ V₂ ≠ ⊤ ∧
      ∀ x : K, ∃ p ∈ V₁, ∃ q ∈ V₂, x = p + q := by
  have hta : Transcendental k a := transcendental_of_forall_ne ha
  have htb : Transcendental k b :=
    transcendental_of_forall_ne fun c hc => hbV (hc ▸ hconst c)
  obtain ⟨σ, hσa, _⟩ := exists_ringEquiv_of_transcendental hta htb
  set W := mapEquiv σ V with hW
  have hbW : b ∈ W := by rw [hW, ← hσa]; exact mapEquiv_apply_mem haV
  have hVW : V ≠ W := fun h => hbV (h ▸ hbW)
  have hVtop : V ≠ ⊤ := fun h => hbV (h ▸ trivial)
  have hWtop : W ≠ ⊤ := by
    intro h
    refine hVtop (ValuationSubring.ext _ _ fun y => ⟨fun _ => trivial, fun _ => ?_⟩)
    have : σ y ∈ W := h ▸ trivial
    rw [hW, mem_mapEquiv] at this
    simpa using this
  have hWarch : IsArchimedean W := harch.mapEquiv σ
  obtain ⟨z, hz0, hz, hz'⟩ := exists_nonunit_inv_nonunit harch hWarch hVW hVtop hWtop
  exact ⟨V, W, hmax, IsMaximalValuationRing.mapEquiv hmax σ, hVtop, hWtop,
    add_eq_of_nonunit harch hWarch hz0 hz hz'⟩

end IndepVal

end DartLean
