module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiChainConditions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! `P_89` ("ACC annihilator") passes to subrings (`MP_3`), and `MP_10` (center) follows for free
via the generic `MP_10_of_MP_3` bridge.

**`MP_3` is a genuine argument, not a one-liner**: a subring `S ≤ R`'s own left annihilators
(computed by quantifying only over `S`) are not simply the trace on `S` of `R`'s left
annihilators — an ascending chain of `S`-annihilators need not be the restriction of *any*
ascending chain of `R`-annihilators. The fix is to attach to each term `f n` of the given
`S`-chain (with witness `X n`, so `f n = l_S(X n)`) the **`R`-level** left annihilator
`h n := l_R(r_R(S.subtype '' f n))`. Since `l_R` and `r_R` are both antitone, this double
application is monotone, so `h` inherits ascendingness from `f`, and — crucially — `h n` is
*always* a genuine `R`-annihilator (witnessed by `r_R(S.subtype '' f n)`), so `P_89 R` applies to
it directly. The Galois-connection unit `X ⊆ l(r(X))` (`subset_leftAnnihilator_rightAnnihilator`)
puts `S.subtype '' f (n+1)` inside `h (n+1)`, and `Subring.image_subset_rightAnnihilator_image_leftAnnihilator`
+ `Subring.preimage_leftAnnihilator` pull membership in `h n` back down to membership in `f n`,
closing the chain at the index `P_89 R` supplies for `h`. -/

@[dart_metaproperty]
theorem MP_3_P_89 : MP_3 P_89 := by
  dsimp [MP_3, P_89]
  intro R _ S hR f hann hmono
  choose X hX using hann
  set Y : ℕ → Set R := fun n ↦ (rightAnnihilator (S.subtype '' f n) : Set R) with hYdef
  set h : ℕ → Set R := fun n ↦ (leftAnnihilator (Y n) : Set R) with hhdef
  have hasc : ∀ n, h n ⊆ h (n + 1) :=
    fun n ↦ leftAnnihilator_antitone (rightAnnihilator_antitone (Set.image_mono (hmono n)))
  obtain ⟨n, hn⟩ := hR h (fun n ↦ ⟨Y n, rfl⟩) hasc
  refine ⟨n, fun a ha ↦ ?_⟩
  -- `a ∈ f (n + 1)`; show `a ∈ f n`.
  have step1 : S.subtype '' f (n + 1) ⊆ h (n + 1) := subset_leftAnnihilator_rightAnnihilator _
  have claim1 : S.subtype '' (X n) ⊆ Y n := by
    change S.subtype '' (X n) ⊆ (rightAnnihilator (S.subtype '' f n) : Set R)
    rw [hX n]
    exact Subring.image_subset_rightAnnihilator_image_leftAnnihilator S (X n)
  have step3 : h n ⊆ (leftAnnihilator (S.subtype '' (X n)) : Set R) :=
    leftAnnihilator_antitone claim1
  have hmem : S.subtype a ∈ (leftAnnihilator (S.subtype '' (X n)) : Set R) :=
    step3 (hn (step1 ⟨a, ha, rfl⟩))
  have hmem2 : a ∈ (leftAnnihilator (X n) : Set S) := by
    have heq := Subring.preimage_leftAnnihilator S (X n)
    rw [Set.ext_iff] at heq
    exact (heq a).mp hmem
  rw [hX n]
  exact hmem2

/-- Bridge from `MP_3_P_89`: `MP_10` (center) requires nothing beyond the generic
`MP_10_of_MP_3` derivation, since the center of a ring is a subring. -/
@[dart_metaproperty]
theorem MP_10_P_89 : MP_10 P_89 := MP_10_of_MP_3 MP_3_P_89

/-- **Corners (`METAPROP_000007`/`METAPROP_000008`).**  DART-unrecorded (neither
`METAPROP_000007` nor `METAPROP_000008` has a record for `PROP_000089`).

The result is the *stronger* `MP_7`: **no fullness is needed**, an arbitrary corner `eRe` of a
ring with ACC on left annihilators again has ACC on left annihilators.

The proof is the `MP_3_P_89` argument above with `Subring S` replaced by the corner `eRe`.  A
corner is not a subring (its identity is `e`, not `1`), but the double-annihilator device only
uses that multiplication and `0` are inherited from `R`: to an ascending chain `f` of
*intrinsic* left annihilators of `eRe` (with witnesses `X n`, `f n = l_{eRe}(X n)`) attach the
genuine `R`-level left annihilators `h n := l_R(r_R(val '' f n))`.  Antitone-antitone composition
makes `h` ascending, so `P_89 R` supplies an index `n` with `h (n + 1) ⊆ h n`, and the two corner
lemmas `Corner.image_subset_rightAnnihilator_image_leftAnnihilator` /
`Corner.preimage_leftAnnihilator` (`DartLean/Slop/Matrix/CornerMorita.lean`) push that back down to
`f (n + 1) ⊆ f n`.

**Consistency with DART.**  DART records `METAPROP_000001` (Morita) and `METAPROP_000002`
(matrix) **false** for `PROP_000089`, witnessed by `RING_000169` — Kerr's commutative ring with
ACC on annihilators whose `2 × 2` matrix ring has not (J. W. Kerr, *An example of a Goldie ring
whose matrix ring is not Goldie*, J. Algebra **61** (1979) 590–592).  Since `MP_1 ↔ MP_2 ∧ MP_8`,
the Morita failure is carried **entirely by the matrix leg**, leaving the corner leg free — the
same true-corner/false-matrix split already recorded for `P_7`, `P_92`, `P_98`, `P_105`, `P_83`.
Note the two legs point in opposite directions here: `R` is a corner of `Mₙ(R)`, so `MP_7`/`MP_8`
say "`Mₙ(R)` has ACC-ann ⟹ `R` does", which Kerr's example does not contradict. -/
@[dart_metaproperty]
theorem MP_7_P_89 : MP_7 P_89 := by
  dsimp [MP_7, P_89, RingProperty.left]
  intro R _ e he hR f hann hmono
  choose X hX using hann
  set Y : ℕ → Set R := fun n ↦
    (rightAnnihilator ((Subtype.val : he.Corner → R) '' f n) : Set R) with hYdef
  set h : ℕ → Set R := fun n ↦ (leftAnnihilator (Y n) : Set R) with hhdef
  have hasc : ∀ n, h n ⊆ h (n + 1) :=
    fun n ↦ leftAnnihilator_antitone (rightAnnihilator_antitone (Set.image_mono (hmono n)))
  obtain ⟨n, hn⟩ := hR h (fun n ↦ ⟨Y n, rfl⟩) hasc
  refine ⟨n, fun a ha ↦ ?_⟩
  -- `a ∈ f (n + 1)`; show `a ∈ f n`.
  have step1 : (Subtype.val : he.Corner → R) '' f (n + 1) ⊆ h (n + 1) :=
    subset_leftAnnihilator_rightAnnihilator _
  have claim1 : (Subtype.val : he.Corner → R) '' (X n) ⊆ Y n := by
    rw [hYdef]
    change (Subtype.val : he.Corner → R) '' (X n) ⊆
      (rightAnnihilator ((Subtype.val : he.Corner → R) '' f n) : Set R)
    rw [hX n]
    exact Corner.image_subset_rightAnnihilator_image_leftAnnihilator he (X n)
  have step3 : h n ⊆ (leftAnnihilator ((Subtype.val : he.Corner → R) '' (X n)) : Set R) :=
    leftAnnihilator_antitone claim1
  have hmem : a.val ∈ (leftAnnihilator ((Subtype.val : he.Corner → R) '' (X n)) : Set R) :=
    step3 (hn (step1 ⟨a, ha, rfl⟩))
  have heq := Corner.preimage_leftAnnihilator he (X n)
  rw [hX n]
  change a ∈ (leftAnnihilator (X n) : Set he.Corner)
  rw [← heq]
  exact hmem

/-- `MP_8` (full-idempotent corners) for `P_89`, free from the stronger `MP_7_P_89`. -/
@[dart_metaproperty]
theorem MP_8_P_89 : MP_8 P_89 := MP_8_of_MP_7 MP_7_P_89

/-! ### Localizations (`MP_9`) -/

section Localizations

universe u

namespace P89

variable {R : Type u} [CommRing R]

/-- `annSMul Z c = {a | ∀ z ∈ Z, a * (c * z) = 0}` — the left annihilator of the dilate `c · Z`.
It is used only through `annSMul_eq`, which exhibits it as an honest left annihilator so that
`P_89 R` applies to a chain built from it. -/
def annSMul (Z : Set R) (c : R) : Set R := {a : R | ∀ z ∈ Z, a * (c * z) = 0}

theorem annSMul_eq (Z : Set R) (c : R) :
    annSMul Z c = {a : R | ∀ x ∈ ((c * ·) '' Z), a * x = 0} := by
  ext a
  simp only [annSMul, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro h x ⟨z, hz, rfl⟩
    exact h z hz
  · intro h z hz
    exact h _ ⟨z, hz, rfl⟩

theorem annSMul_mono (Z : Set R) (c d : R) : annSMul Z c ⊆ annSMul Z (d * c) := by
  intro a ha z hz
  have h := ha z hz
  calc a * (d * c * z) = d * (a * (c * z)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem annSMul_mono' (Z : Set R) (c d : R) : annSMul Z c ⊆ annSMul Z (c * d) := by
  rw [mul_comm]
  exact annSMul_mono Z c d

/-- **ACC on annihilators in maximal-element form, for the directed family `c ↦ l(c·Z)`.**

This is the one place the `ℕ`-chain spelling of `P_89` has to be upgraded: the family
`{l(c·Z) : c ∈ S}` is upward directed (`l(c·Z) ⊆ l(cd·Z)`), and if it had no maximal member,
dependent choice would build a strictly ascending `ℕ`-chain of *genuine* left annihilators,
contradicting `P_89 R`.  Everything else in `MP_9_P_89` is elementary. -/
theorem exists_max (hR : P_89.left R) (S : Submonoid R) (Z : Set R) :
    ∃ c₀ ∈ S, ∀ c ∈ S, annSMul Z c ⊆ annSMul Z c₀ := by
  classical
  by_contra hcon
  have hstep : ∀ c : S, ∃ c' : S, ¬ (annSMul Z (c' : R) ⊆ annSMul Z (c : R)) := by
    intro c
    by_contra hc
    exact hcon ⟨(c : R), c.property, fun d hd ↦ not_not.mp fun h ↦ hc ⟨⟨d, hd⟩, h⟩⟩
  choose next hnext using hstep
  let seq : ℕ → S := fun n ↦ Nat.rec (1 : S) (fun _ c ↦ c * next c) n
  have hseq : ∀ n, seq (n + 1) = seq n * next (seq n) := fun _ ↦ rfl
  have hFmono : ∀ n, annSMul Z (((seq n).val : R)) ⊆ annSMul Z (((seq (n + 1)).val : R)) := by
    intro n
    rw [hseq n, Submonoid.coe_mul]
    exact annSMul_mono' Z _ _
  obtain ⟨n, hn⟩ := hR (fun n ↦ annSMul Z (((seq n).val : R)))
    (fun n ↦ ⟨(((seq n).val : R) * ·) '' Z, annSMul_eq Z _⟩) hFmono
  refine hnext (seq n) fun a ha ↦ hn ?_
  have hcast : (((seq (n + 1)).val : R)) = (((next (seq n)).val : R)) * (((seq n).val : R)) := by
    rw [hseq n, Submonoid.coe_mul, mul_comm]
  change a ∈ annSMul Z (((seq (n + 1)).val : R))
  rw [hcast]
  exact annSMul_mono' Z _ _ ha

end P89

/-- **`MP_9` for `PROP_000089` (ACC on annihilators)** — DART-unrecorded (`METAPROP_000009` has no
record for `PROP_000089`).

Write `f = algebraMap R T`, `T = Localization S`.  The chain to feed into `P_89 R` is the
**contraction** `A n := f⁻¹(g n)` of the given chain of `T`-annihilators, which is visibly
ascending; and it is strict wherever `g` is, because every `t ∈ g (n+1)` is `f a · f(s)⁻¹` with
`f a = t · f s ∈ g (n+1)`, so `t ∈ g n` as soon as `a ∈ A n` — this is where `g n` being an ideal
is used.

The only real work is that **`A n` is itself an annihilator of `R`**, and that is where ACC
enters a second time.  Put `I n := {r | ∀ t ∈ g n, f r · t = 0}` (the contraction of `l_T(g n)`);
then

  `A n = {r | ∀ i ∈ I n, f (r·i) = 0} = {r | ∃ c ∈ S, r · (c · I n) = 0}`,

a *saturation* of `l_R(I n)`, and saturations are not annihilators in general.  Two applications
of `P89.exists_max` — the maximal-element form of `P_89 R` — make the denominator uniform: one at
`Z = {r}` turns the per-element witnesses `c_i` into a single `c_r`, and one at `Z = I n` turns
the per-`r` witnesses `c_r` into a single `c₀`, giving `A n = l_R(c₀ · I n)` on the nose.

Lam, *Lectures on Modules and Rings*, GTM **189**, §6; Goodearl–Warfield, *An Introduction to
Noncommutative Noetherian Rings*, Ch. 5. -/
@[dart_metaproperty]
theorem MP_9_P_89 : MP_9 P_89 := by
  classical
  dsimp [MP_9, P_89, RingProperty.left]
  intro R _ S _ hR g hgann hgmono
  choose Y hY using hgann
  have hgsmul : ∀ (n : ℕ) (u t : Localization S), t ∈ g n → u * t ∈ g n := by
    intro n u t ht
    rw [hY n] at ht ⊢
    intro y hy
    rw [mul_assoc, ht y hy, mul_zero]
  set I : ℕ → Set R :=
    fun n ↦ {r : R | ∀ t ∈ g n, algebraMap R (Localization S) r * t = 0} with hIdef
  have hclaim : ∀ (n : ℕ) (r : R),
      algebraMap R (Localization S) r ∈ g n ↔
        ∀ i ∈ I n, algebraMap R (Localization S) (r * i) = 0 := by
    intro n r
    constructor
    · intro hr i hi
      rw [map_mul, mul_comm]
      exact hi _ hr
    · intro h
      rw [hY n]
      intro y hy
      obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq S y
      have hyann : ∀ t ∈ g n, t * IsLocalization.mk' (Localization S) b s = 0 := by
        intro t ht
        rw [hY n] at ht
        exact ht _ hy
      have hspec := IsLocalization.mk'_spec (Localization S) b s
      have hbI : b ∈ I n := by
        intro t ht
        calc algebraMap R (Localization S) b * t
            = (t * IsLocalization.mk' (Localization S) b s) *
                algebraMap R (Localization S) (s : R) := by rw [← hspec]; ring
          _ = 0 := by rw [hyann t ht, zero_mul]
      have hzero : algebraMap R (Localization S) (r * b) = 0 := h b hbI
      rw [map_mul] at hzero
      have h2 : algebraMap R (Localization S) r * IsLocalization.mk' (Localization S) b s
          * algebraMap R (Localization S) (s : R) = 0 := by
        rw [mul_assoc, hspec]; exact hzero
      have hunit : IsUnit (algebraMap R (Localization S) (s : R)) :=
        IsLocalization.map_units _ s
      exact hunit.mul_left_eq_zero.mp h2
  have hAann : ∀ n, ∃ X : Set R,
      (algebraMap R (Localization S)) ⁻¹' (g n) = {a : R | ∀ x ∈ X, a * x = 0} := by
    intro n
    obtain ⟨c₀, hc₀S, hc₀⟩ := P89.exists_max hR S (I n)
    refine ⟨(((c₀ : R) * ·) '' (I n)), ?_⟩
    rw [← P89.annSMul_eq]
    ext r
    simp only [Set.mem_preimage]
    constructor
    · intro hr
      obtain ⟨cr, hcrS, hcr⟩ := P89.exists_max hR S ({r} : Set R)
      have hstep : r ∈ P89.annSMul (I n) cr := by
        intro i hi
        have h1 : algebraMap R (Localization S) (r * i) = 0 := (hclaim n r).mp hr i hi
        obtain ⟨c, hc⟩ :=
          (IsLocalization.map_eq_zero_iff (M := S) (S := Localization S) _).mp h1
        have hi_c : i ∈ P89.annSMul ({r} : Set R) (c : R) := by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          calc i * ((c : R) * z) = (c : R) * (z * i) := by ring
            _ = 0 := hc
        have hi_cr : i ∈ P89.annSMul ({r} : Set R) cr := hcr (c : R) c.property hi_c
        have h2 := hi_cr r rfl
        calc r * (cr * i) = i * (cr * r) := by ring
          _ = 0 := h2
      exact hc₀ cr hcrS hstep
    · intro hr
      refine (hclaim n r).mpr ?_
      intro i hi
      have h0 : r * ((c₀ : R) * i) = 0 := hr i hi
      have h1 := congrArg (algebraMap R (Localization S)) h0
      rw [map_zero, map_mul, map_mul] at h1
      have hunit : IsUnit (algebraMap R (Localization S) c₀) :=
        IsLocalization.map_units _ ⟨c₀, hc₀S⟩
      rw [map_mul]
      refine hunit.mul_right_eq_zero.mp ?_
      linear_combination h1
  obtain ⟨n, hn⟩ := hR (fun n ↦ (algebraMap R (Localization S)) ⁻¹' (g n)) hAann
    (fun n ↦ Set.preimage_mono (hgmono n))
  refine ⟨n, fun t ht ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S t
  have hspec := IsLocalization.mk'_spec (Localization S) a s
  have hfa : algebraMap R (Localization S) a ∈ g (n + 1) := by
    have h1 := hgsmul (n + 1) (algebraMap R (Localization S) (s : R)) _ ht
    rwa [mul_comm, hspec] at h1
  have haA : algebraMap R (Localization S) a ∈ g n := hn hfa
  obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization S) s
  have heq : ((w⁻¹ : (Localization S)ˣ) : Localization S) * algebraMap R (Localization S) a
      = IsLocalization.mk' (Localization S) a s := by
    rw [← hspec, ← hw, mul_comm (IsLocalization.mk' (Localization S) a s) ((w : Localization S)),
      ← mul_assoc, Units.inv_mul, one_mul]
  rw [← heq]
  exact hgsmul n _ _ haA

end Localizations

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000089`).

Annihilators in a product are *always* products of annihilators — `a` kills `X` iff each `a i`
kills the `i`-th projection of `X` (`PiIdeal.annSet_eq`), with no finiteness needed.  So a chain of
annihilators in `∏ R i` is literally the tuple of its coordinate chains.  What needs `ι` finite is
only the last step: turning the finitely many coordinate stabilization indices into one index, via
`Finset.univ.sup`.

Two wrinkles, both handled by `DartLean/Slop/Products/PiChainConditions.lean`:

* `P_89` states ACC in the weak form *"some `n` has `f (n+1) ⊆ f n`"*, which does **not** combine
  across coordinates as it stands (different coordinates can be good at different `n`, and a
  coordinate may resume growing later).  `exists_stable_of_no_strict_ascent` first upgrades it to
  genuine eventual constancy.
* Monotonicity descends to the coordinates through `Pi.single`: if `b ∈ g i n` then
  `Pi.single i b ∈ f n ⊆ f (n+1)`, whose `i`-th coordinate is `b`.

For an infinite index type the conclusion fails: every field has ACC on annihilators (its only
annihilators are `0` and the whole ring), but in `B = ∏_{n ∈ ℕ} 𝔽₂` the annihilators of the
coordinate-idempotent families `{e_i : i ≥ n}` form a strictly increasing chain
(`booleanWitnessAnn`) — the same chain that refutes `MP_11` (`not_MP_11_P_89`). -/

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_89 : MP_5.{u} P_89 := by
  classical
  dsimp [MP_5, P_89, RingProperty.left]
  intro ι _ _ R _ hR f hann hmono
  cases nonempty_fintype ι
  choose X hX using hann
  set g : ∀ i : ι, ℕ → Set (R i) :=
    fun i n => {b : R i | ∀ y ∈ PiIdeal.projSet (X n) i, b * y = 0} with hg
  have hfg : ∀ n, f n = {a : ∀ i, R i | ∀ i, a i ∈ g i n} := by
    intro n; rw [hX n]; exact PiIdeal.annSet_eq (X n)
  have hzero : ∀ (i : ι) (n : ℕ), (0 : R i) ∈ g i n := fun i n y _ => zero_mul y
  have hgmono : ∀ (i : ι) (n : ℕ), g i n ⊆ g i (n + 1) := by
    intro i n b hb
    have hmem : (Pi.single i b : ∀ j, R j) ∈ f n := by
      rw [hfg n]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hb
      · simpa [Pi.single_eq_of_ne hj] using hzero j n
    have := hmono n hmem
    rw [hfg (n + 1)] at this
    simpa using this i
  have hstab : ∀ i : ι, ∃ N, ∀ m, N ≤ m → g i m = g i N := by
    intro i
    exact exists_stable_of_no_strict_ascent
      (P := fun J : Set (R i) => ∃ Y : Set (R i), J = {a : R i | ∀ x ∈ Y, a * x = 0})
      (hR i) (g i) (fun n => ⟨PiIdeal.projSet (X n) i, rfl⟩) (hgmono i)
  choose N hN using hstab
  refine ⟨Finset.univ.sup N, fun a ha => ?_⟩
  rw [hfg] at ha ⊢
  intro i
  have h1 : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  have h2 := hN i (Finset.univ.sup N + 1) (le_trans h1 (Nat.le_succ _))
  have h3 := hN i (Finset.univ.sup N) h1
  rw [h3, ← h2]
  exact ha i

end DartLean
