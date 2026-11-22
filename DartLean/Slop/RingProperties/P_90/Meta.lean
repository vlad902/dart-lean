module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_89.Meta

@[expose] public section

namespace DartLean

/-! `P_90` ("DCC annihilator") passes to subrings (`MP_3`), and `MP_10` (center) follows for free
via the generic `MP_10_of_MP_3` bridge. This is the exact dual of `P_89`'s `MP_3_P_89` (`P_90`
is `P_89`'s descending-chain mirror), with the same genuinely non-trivial obstruction: a subring
`S ≤ R`'s intrinsic left annihilators are not simply the trace on `S` of `R`'s left annihilators.

The argument is identical to `MP_3_P_89` up to reversing every inclusion: given a *descending*
`S`-chain `f` (with witnesses `X n`, `f n = l_S(X n)`), attach the **`R`-level** left annihilator
`h n := l_R(r_R(S.subtype '' f n))`. Antitone-antitone composition makes `h` *descending* too
(matching `P_90`'s hypothesis shape), so `P_90 R` applies directly to `h` and supplies an index
`n` with `h n ⊆ h (n + 1)`. The same two `Subring`/`Annihilator` lemmas
(`Subring.image_subset_rightAnnihilator_image_leftAnnihilator`, `Subring.preimage_leftAnnihilator`)
then pull `h n ⊆ h (n + 1)` back down to `f n ⊆ f (n + 1)` at that same index. -/

@[dart_metaproperty]
theorem MP_3_P_90 : MP_3 P_90 := by
  dsimp [MP_3, P_90]
  intro R _ S hR f hann hmono
  choose X hX using hann
  set Y : ℕ → Set R := fun n ↦ (rightAnnihilator (S.subtype '' f n) : Set R) with hYdef
  set h : ℕ → Set R := fun n ↦ (leftAnnihilator (Y n) : Set R) with hhdef
  have hdesc : ∀ n, h (n + 1) ⊆ h n :=
    fun n ↦ leftAnnihilator_antitone (rightAnnihilator_antitone (Set.image_mono (hmono n)))
  obtain ⟨n, hn⟩ := hR h (fun n ↦ ⟨Y n, rfl⟩) hdesc
  refine ⟨n, fun a ha ↦ ?_⟩
  -- `a ∈ f n`; show `a ∈ f (n + 1)`.
  have step1 : S.subtype '' f n ⊆ h n := subset_leftAnnihilator_rightAnnihilator _
  have claim1 : S.subtype '' (X (n + 1)) ⊆ Y (n + 1) := by
    change S.subtype '' (X (n + 1)) ⊆ (rightAnnihilator (S.subtype '' f (n + 1)) : Set R)
    rw [hX (n + 1)]
    exact Subring.image_subset_rightAnnihilator_image_leftAnnihilator S (X (n + 1))
  have step3 : h (n + 1) ⊆ (leftAnnihilator (S.subtype '' (X (n + 1))) : Set R) :=
    leftAnnihilator_antitone claim1
  have hmem : S.subtype a ∈ (leftAnnihilator (S.subtype '' (X (n + 1))) : Set R) :=
    step3 (hn (step1 ⟨a, ha, rfl⟩))
  have hmem2 : a ∈ (leftAnnihilator (X (n + 1)) : Set S) := by
    have heq := Subring.preimage_leftAnnihilator S (X (n + 1))
    rw [Set.ext_iff] at heq
    exact (heq a).mp hmem
  rw [hX (n + 1)]
  exact hmem2

/-- Bridge from `MP_3_P_90`: `MP_10` (center) requires nothing beyond the generic
`MP_10_of_MP_3` derivation, since the center of a ring is a subring. -/
@[dart_metaproperty]
theorem MP_10_P_90 : MP_10 P_90 := MP_10_of_MP_3 MP_3_P_90

/-- **Corners (`METAPROP_000007`/`METAPROP_000008`).**  DART-unrecorded (neither
`METAPROP_000007` nor `METAPROP_000008` has a record for `PROP_000090`).  The exact descending mirror of `MP_7_P_89`, and like it the *stronger* `MP_7`:
**no fullness is used**, an arbitrary corner `eRe` inherits DCC on left annihilators.

Same device as `MP_3_P_90` with the subring replaced by the corner (which is not a subring — its
identity is `e` — but the argument only needs multiplication and `0` to be inherited): attach to
a descending chain `f` of intrinsic left annihilators of `eRe` the genuine `R`-level
annihilators `h n := l_R(r_R(val '' f n))`, which descend too, and pull the index `P_90 R`
supplies back down with `Corner.image_subset_rightAnnihilator_image_leftAnnihilator` /
`Corner.preimage_leftAnnihilator`.

**Consistency with DART.** As for `P_89`, DART records `METAPROP_000001`/`METAPROP_000002` false
for `PROP_000090` with witness `RING_000169` (Kerr, J. Algebra **61** (1979) 590–592); since
`MP_1 ↔ MP_2 ∧ MP_8`, the Morita failure sits entirely on the matrix leg. -/
@[dart_metaproperty]
theorem MP_7_P_90 : MP_7 P_90 := by
  dsimp [MP_7, P_90, RingProperty.left]
  intro R _ e he hR f hann hmono
  choose X hX using hann
  set Y : ℕ → Set R := fun n ↦
    (rightAnnihilator ((Subtype.val : he.Corner → R) '' f n) : Set R) with hYdef
  set h : ℕ → Set R := fun n ↦ (leftAnnihilator (Y n) : Set R) with hhdef
  have hdesc : ∀ n, h (n + 1) ⊆ h n :=
    fun n ↦ leftAnnihilator_antitone (rightAnnihilator_antitone (Set.image_mono (hmono n)))
  obtain ⟨n, hn⟩ := hR h (fun n ↦ ⟨Y n, rfl⟩) hdesc
  refine ⟨n, fun a ha ↦ ?_⟩
  -- `a ∈ f n`; show `a ∈ f (n + 1)`.
  have step1 : (Subtype.val : he.Corner → R) '' f n ⊆ h n :=
    subset_leftAnnihilator_rightAnnihilator _
  have claim1 : (Subtype.val : he.Corner → R) '' (X (n + 1)) ⊆ Y (n + 1) := by
    rw [hYdef]
    change (Subtype.val : he.Corner → R) '' (X (n + 1)) ⊆
      (rightAnnihilator ((Subtype.val : he.Corner → R) '' f (n + 1)) : Set R)
    rw [hX (n + 1)]
    exact Corner.image_subset_rightAnnihilator_image_leftAnnihilator he (X (n + 1))
  have step3 : h (n + 1) ⊆
      (leftAnnihilator ((Subtype.val : he.Corner → R) '' (X (n + 1))) : Set R) :=
    leftAnnihilator_antitone claim1
  have hmem : a.val ∈
      (leftAnnihilator ((Subtype.val : he.Corner → R) '' (X (n + 1))) : Set R) :=
    step3 (hn (step1 ⟨a, ha, rfl⟩))
  have heq := Corner.preimage_leftAnnihilator he (X (n + 1))
  rw [hX (n + 1)]
  change a ∈ (leftAnnihilator (X (n + 1)) : Set he.Corner)
  rw [← heq]
  exact hmem

/-- `MP_8` (full-idempotent corners) for `P_90`, free from the stronger `MP_7_P_90`. -/
@[dart_metaproperty]
theorem MP_8_P_90 : MP_8 P_90 := MP_8_of_MP_7 MP_7_P_90

/-! ### Localizations (`MP_9`) -/

section Localizations

universe u

namespace P90

variable {R : Type u} [CommRing R]

/-- The annihilator of a subset of a *commutative* ring; left and right annihilators coincide, so
`lann` is an antitone Galois connection with itself. -/
def lann (X : Set R) : Set R := {a : R | ∀ x ∈ X, a * x = 0}

theorem lann_antitone {X Y : Set R} (h : X ⊆ Y) : lann Y ⊆ lann X :=
  fun _ ha x hx ↦ ha x (h hx)

theorem subset_lann_lann (X : Set R) : X ⊆ lann (lann X) := by
  intro x hx a ha
  rw [mul_comm]
  exact ha x hx

theorem lann_lann_lann (X : Set R) : lann (lann (lann X)) = lann X :=
  Set.Subset.antisymm (lann_antitone (subset_lann_lann X)) (subset_lann_lann (lann X))

/-- **In a commutative ring, ACC and DCC on annihilators are the same condition.**  The map
`X ↦ l(X)` is an antitone involution on the poset of annihilator subsets
(`lann_lann_lann`), so it turns an ascending chain into a descending one and back.  This is DART's
own remark inside `PROP_000089`/`PROP_000090` ("ACC on right annihilators = DCC on left
annihilators") specialized to the commutative case, where the two sides coincide. -/
theorem p89_iff_p90 : P_89.left R ↔ P_90.left R := by
  constructor
  · intro h f hann hdesc
    have hfix : ∀ n, lann (lann (f n)) = f n := by
      intro n
      obtain ⟨Xn, hXn⟩ := hann n
      rw [show f n = lann Xn from hXn, lann_lann_lann]
    obtain ⟨n, hn⟩ := h (fun n ↦ lann (f n)) (fun n ↦ ⟨f n, rfl⟩)
      (fun n ↦ lann_antitone (hdesc n))
    refine ⟨n, ?_⟩
    have := lann_antitone hn
    rwa [hfix n, hfix (n + 1)] at this
  · intro h f hann hasc
    have hfix : ∀ n, lann (lann (f n)) = f n := by
      intro n
      obtain ⟨Xn, hXn⟩ := hann n
      rw [show f n = lann Xn from hXn, lann_lann_lann]
    obtain ⟨n, hn⟩ := h (fun n ↦ lann (f n)) (fun n ↦ ⟨f n, rfl⟩)
      (fun n ↦ lann_antitone (hasc n))
    refine ⟨n, ?_⟩
    have := lann_antitone hn
    rwa [hfix n, hfix (n + 1)] at this

end P90

/-- **`MP_9` for `PROP_000090` (DCC on annihilators)** — DART-unrecorded (`METAPROP_000009` has no
record for `PROP_000090`).

**Free from `MP_9_P_89` by self-duality.**  For a *commutative* ring the left and right
annihilators of a subset coincide, so `X ↦ l(X)` is an antitone involution on the poset of
annihilator subsets and the ascending and descending chain conditions on that poset are literally
equivalent (`P90.p89_iff_p90`).  `MP_9` only ever evaluates a property on commutative rings, so
`MP_9 P_90` is `MP_9 P_89` conjugated by that involution on both sides.

(The two properties are *not* equivalent for noncommutative rings — that is why DART records them
separately — but nothing in this column can see the difference.)  Lam, *Lectures on Modules and
Rings*, GTM **189**, §6. -/
@[dart_metaproperty]
theorem MP_9_P_90 : MP_9 P_90 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  exact P90.p89_iff_p90.mp (MP_9_P_89 (R := R) S (P90.p89_iff_p90.mpr h))

end Localizations

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000090`).  Exact dual of the `P_89` argument (`P_89/Meta.lean`), using
`exists_stable_of_no_strict_descent` in place of its ascending twin: annihilators in a product are
products of annihilators (`PiIdeal.annSet_eq`, no finiteness), and finiteness of `ι` is used only
to take `Finset.univ.sup` of the coordinate stabilization indices.

The `MP_6` refutation is the decreasing chain `Ann {e_i : i < n}` in `∏_{n ∈ ℕ} 𝔽₂`. -/

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_90 : MP_5.{u} P_90 := by
  classical
  dsimp [MP_5, P_90, RingProperty.left]
  intro ι _ _ R _ hR f hann hanti
  cases nonempty_fintype ι
  choose X hX using hann
  set g : ∀ i : ι, ℕ → Set (R i) :=
    fun i n => {b : R i | ∀ y ∈ PiIdeal.projSet (X n) i, b * y = 0} with hg
  have hfg : ∀ n, f n = {a : ∀ i, R i | ∀ i, a i ∈ g i n} := by
    intro n; rw [hX n]; exact PiIdeal.annSet_eq (X n)
  have hzero : ∀ (i : ι) (n : ℕ), (0 : R i) ∈ g i n := fun i n y _ => zero_mul y
  have hganti : ∀ (i : ι) (n : ℕ), g i (n + 1) ⊆ g i n := by
    intro i n b hb
    have hmem : (Pi.single i b : ∀ j, R j) ∈ f (n + 1) := by
      rw [hfg (n + 1)]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hb
      · simpa [Pi.single_eq_of_ne hj] using hzero j (n + 1)
    have := hanti n hmem
    rw [hfg n] at this
    simpa using this i
  have hstab : ∀ i : ι, ∃ N, ∀ m, N ≤ m → g i m = g i N := by
    intro i
    exact exists_stable_of_no_strict_descent
      (P := fun J : Set (R i) => ∃ Y : Set (R i), J = {a : R i | ∀ x ∈ Y, a * x = 0})
      (hR i) (g i) (fun n => ⟨PiIdeal.projSet (X n) i, rfl⟩) (hganti i)
  choose N hN using hstab
  refine ⟨Finset.univ.sup N, fun a ha => ?_⟩
  rw [hfg] at ha ⊢
  intro i
  have h1 : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  have h2 := hN i (Finset.univ.sup N + 1) (le_trans h1 (Nat.le_succ _))
  have h3 := hN i (Finset.univ.sup N) h1
  rw [h2, ← h3]
  exact ha i

end DartLean
