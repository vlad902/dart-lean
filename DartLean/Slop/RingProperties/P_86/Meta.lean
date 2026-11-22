module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_85.Meta
public import DartLean.Slop.RingProperties.P_89.Meta

@[expose] public section

namespace DartLean

/-!
# Metaproperties of `P_86` (Goldie)

DART records `METAPROP_000001` (Morita), `_2` (matrix rings), `_4` (quotients), `_6` (arbitrary
products) and `_16` all **false** for `PROP_000086`, and records nothing for `METAPROP_000007`
(arbitrary corners) or `METAPROP_000008` (full-idempotent corners).

This file supplies `MP_8`: **a full-idempotent corner `eRe` of a left Goldie ring is left
Goldie**.

`P_86` is the conjunction of
* `P_85` (finite left uniform dimension: no `ℕ`-indexed independent family of nonzero left
  ideals), and
* ACC on left annihilators, in the `WellFoundedGT`-on-the-annihilator-subposet form.

Both halves transfer, by different mechanisms.

**Uniform dimension** is exactly `P_85`, and `MP_8_P_85`
(`DartLean/Slop/RingProperties/P_85/Meta.lean`) already proves it: `Corner.spanIdeal` (`K ↦ R·K`)
carries an independent family of nonzero left ideals of `eRe` to one of `R`
(`Corner.disjoint_spanIdeal_of_disjoint`).  This is the **only** step of `P_86` that uses
fullness, and it is what keeps the result at `MP_8` rather than `MP_7` — indeed `MP_7 P_85` is
*refuted* (see the `P_85/Meta.lean` header: `[[E, E], [0, k⟨x,y⟩]]`
has uniform dimension 2 while `e₂₂Re₂₂ ≅ k⟨x,y⟩` does not), so no `MP_7 P_86` is claimed here.

**ACC on annihilators** is the corner form of the `MP_3` device: the map
`I ↦ l_R(r_R(val '' I))` is a *strictly monotone* map from the poset of intrinsic left
annihilators of `eRe` into the poset of left annihilators of `R`
(`Corner.image_subset_rightAnnihilator_image_leftAnnihilator` /
`Corner.preimage_leftAnnihilator`, `DartLean/Slop/Matrix/CornerMorita.lean`), so a strictly ascending
chain downstairs lifts to one upstairs and `RelEmbedding.isWellFounded` finishes.  **No fullness.**

Classical background: Goldie's conditions are Morita invariant *for semiprime rings*, but not in
general — Kerr's ring `RING_000169` (J. W. Kerr, *An example of a Goldie ring whose matrix ring is
not Goldie*, J. Algebra **61** (1979) 590–592) is DART's own witness for `METAPROP_000002` being
false here.  Since `MP_1 ↔ MP_2 ∧ MP_8`, the Morita failure DART records is carried **entirely by
the matrix leg**; the corner leg is free, the same true-corner/false-matrix split already seen for
`P_7`, `P_92`, `P_98`, `P_105`, `P_83`, `P_89`, `P_90`.  (Nothing here contradicts Kerr: `R` is a
corner of `Mₙ(R)`, so the corner statement reads "`Mₙ(R)` Goldie ⟹ `R` Goldie".)
-/

universe u

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The **annihilator subposet transfer** for a corner: send a left annihilator `I` of `eRe` to
the honest left annihilator `l_R(r_R(val '' I))` of `R`.  It is monotone (two antitone steps) and
its "trace on `eRe`" is `I` again, whence strict monotonicity. -/
def Corner.annLift (I : {I : Ideal he.Corner // ∃ X : Set he.Corner, I = leftAnnihilator X}) :
    {J : Ideal R // ∃ Y : Set R, J = leftAnnihilator Y} :=
  ⟨leftAnnihilator
      ((rightAnnihilator ((Subtype.val : he.Corner → R) '' (I.val : Set he.Corner))) : Set R),
    ⟨_, rfl⟩⟩

theorem Corner.annLift_le_iff
    (I I' : {I : Ideal he.Corner // ∃ X : Set he.Corner, I = leftAnnihilator X}) :
    Corner.annLift he I ≤ Corner.annLift he I' ↔ I ≤ I' := by
  constructor
  · intro hle a ha
    obtain ⟨X', hX'⟩ := I'.property
    -- `val a` lies in the lifted annihilator of `I`, hence in that of `I'`.
    have h1 : a.val ∈ (Corner.annLift he I).val :=
      subset_leftAnnihilator_rightAnnihilator _ ⟨a, ha, rfl⟩
    have h2 : a.val ∈ (Corner.annLift he I').val := hle h1
    -- `val '' X'` right-annihilates `val '' I'`.
    have h3 : (Subtype.val : he.Corner → R) '' X' ⊆
        (rightAnnihilator ((Subtype.val : he.Corner → R) '' (I'.val : Set he.Corner)) : Set R) := by
      have himg : ((I'.val : Set he.Corner)) = (leftAnnihilator X' : Set he.Corner) := by
        rw [hX']
      rw [himg]
      exact Corner.image_subset_rightAnnihilator_image_leftAnnihilator he X'
    have h4 : a.val ∈ (leftAnnihilator ((Subtype.val : he.Corner → R) '' X') : Set R) :=
      leftAnnihilator_antitone h3 h2
    have heq := Corner.preimage_leftAnnihilator he X'
    have h5 : a ∈ (leftAnnihilator X' : Set he.Corner) := by rw [← heq]; exact h4
    rw [hX']
    exact h5
  · intro hle
    exact leftAnnihilator_antitone
      (rightAnnihilator_antitone (Set.image_mono (fun _ hx => hle hx)))

/-- **`MP_8` for `P_86` (Goldie).**  DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_86 : MP_8 P_86 := by
  dsimp [MP_8, P_86, RingProperty.left]
  intro R _ e he hfull h
  obtain ⟨h85, hacc⟩ := h
  constructor
  · -- Finite uniform dimension: this is `P_85`, already done.
    exact MP_8_P_85 he hfull h85
  · -- ACC on left annihilators.
    have hmono : ∀ I I', Corner.annLift he I ≤ Corner.annLift he I' ↔ I ≤ I' :=
      fun I I' => Corner.annLift_le_iff he I I'
    let Θ : {I : Ideal he.Corner // ∃ X : Set he.Corner, I = leftAnnihilator X} ↪o
        {J : Ideal R // ∃ Y : Set R, J = leftAnnihilator Y} :=
      OrderEmbedding.ofMapLEIff (Corner.annLift he) hmono
    have embed :
        (fun (x y : {I : Ideal he.Corner // ∃ X : Set he.Corner, I = leftAnnihilator X}) =>
          y < x) ↪r
        (fun (x y : {J : Ideal R // ∃ Y : Set R, J = leftAnnihilator Y}) => y < x) :=
      ⟨Θ.toEmbedding, fun {a b} => Θ.lt_iff_lt⟩
    exact RelEmbedding.wellFounded' embed

/-! ### Localizations (`MP_9`) — **TRUE**, proved below (`MP_9_P_86`)

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000086`).

`P_86 = P_85 ∧ (ACC on left annihilators)` definitionally, and the two conjuncts are handled
separately.

* **ACC on annihilators**: `MP_9_P_89` (`P_89/Meta.lean`, closed) in the `ℕ`-chain
  spelling, converted to the `WellFoundedGT` spelling used here by `P86.wellFoundedGT_of_chain` /
  `P86.chain_of_wellFoundedGT` (a strictly ascending chain is exactly a descending sequence for
  `>`, `RelEmbedding.wellFounded_iff_no_descending_seq`).

* **Finite uniform dimension**: `MP_9 P_85` on its own is **false** (`not_MP_9_P_85`), so the
  ACC conjunct has to be used, and this is where the earlier "shape of a witness" analysis was
  wrong.  The obstruction it identified — a witness would need `T := S⁻¹R` of infinite uniform
  dimension with ACC-ann, forcing `T ≈ k ⋉ V` and the structure map onto — is real, but the
  conclusion "left open" is not: **no such `T` exists**, because

  > ACC on annihilators makes the kernel of `R → T` a *single* annihilator.

  Precisely, `{l(s) : s ∈ S}` is upward directed (`l(s) ≤ l(s·s')`, commutativity), so ACC gives
  `s₀ ∈ S` with `l(s) ≤ l(s₀)` for all `s ∈ S`, and then
  `ker (R → T) = {r | ∃ s ∈ S, s·r = 0} = l(s₀)` exactly (`P86.map_eq_zero_iff'`).  Multiplication
  by `s₀` therefore *repairs* the failure of contraction to be independence-preserving: for
  independent nonzero ideals `J₁, J₂, … ⊴ T`, the ideals `I_k := s₀ · (J_k ∩ R)` are again nonzero
  (a contracted generator outside `ker` survives multiplication by `s₀`) and again independent
  (`∑ s₀·a_k = 0` maps to `∑ a_k/1 = 0` after dividing by the *unit* `s₀/1`, so each `a_k/1 = 0`,
  i.e. `s₀·a_k = 0`).  So `u.dim T ≤ u.dim R`, and `P_85.left R → P_85.left T` **under the ACC
  hypothesis**, with no further hypothesis on `S`.

  Note this is exactly what the `P_85` counterexample evades: there `ker (R → T) ≠ 0` and the
  chain `l(σ), l(σ²), …` is strictly ascending, so no such `s₀` exists.

Lam, *Lectures on Modules and Rings*, GTM **189**, §11; Goodearl–Warfield, *An Introduction to
Noncommutative Noetherian Rings*, Ch. 5–6. -/

namespace P86

/-- A preorder in which every ascending `ℕ`-chain stops increasing at some step satisfies the ACC
(`WellFoundedGT`): a descending sequence for `>` *is* a strictly ascending chain. -/
theorem wellFoundedGT_of_chain {α : Type*} [Preorder α]
    (H : ∀ f : ℕ → α, (∀ n, f n ≤ f (n + 1)) → ∃ n, f (n + 1) ≤ f n) : WellFoundedGT α := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  have hstrict : ∀ n, f n < f (n + 1) := fun n => f.map_rel_iff.mpr (Nat.lt_succ_self n)
  obtain ⟨n, hn⟩ := H (fun n => f n) fun n => (hstrict n).le
  exact absurd (hstrict n) (not_lt_of_ge hn)

/-- The converse of `wellFoundedGT_of_chain`. -/
theorem chain_of_wellFoundedGT {α : Type*} [PartialOrder α] [WellFoundedGT α]
    (f : ℕ → α) (hf : ∀ n, f n ≤ f (n + 1)) : ∃ n, f (n + 1) ≤ f n := by
  obtain ⟨n, hn⟩ :=
    WellFoundedGT.monotone_chain_condition (⟨f, monotone_nat_of_le_succ hf⟩ : ℕ →o α)
  exact ⟨n, le_of_eq (hn (n + 1) (Nat.le_succ n)).symm⟩

variable {R : Type u} [CommRing R]

/-- **ACC on annihilators makes the localization kernel a single annihilator.**  The family
`{l(s) : s ∈ S}` is upward directed, so it has a maximal member `l(s₀)`, which then contains every
`l(s)`. -/
theorem exists_max_ann (hacc : WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})
    (S : Submonoid R) :
    ∃ s₀ ∈ S, ∀ s ∈ S, leftAnnihilator ({s} : Set R) ≤ leftAnnihilator ({s₀} : Set R) := by
  classical
  set G : S → {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    fun s => ⟨leftAnnihilator ({(s : R)} : Set R), {(s : R)}, rfl⟩ with hG
  obtain ⟨m, hmem, hmax⟩ := hacc.has_min (Set.range G) ⟨G 1, ⟨1, rfl⟩⟩
  obtain ⟨s₀, rfl⟩ := hmem
  refine ⟨(s₀ : R), s₀.property, fun s hs => ?_⟩
  set s' : S := ⟨s, hs⟩
  have hmul : ∀ c d : R, leftAnnihilator ({c} : Set R) ≤ leftAnnihilator ({c * d} : Set R) := by
    intro c d a ha
    rw [mem_leftAnnihilator_singleton] at ha ⊢
    rw [← mul_assoc, ha, zero_mul]
  have h1 : (G s₀).val ≤ (G (s₀ * s')).val := by
    simpa [hG] using hmul (s₀ : R) (s : R)
  have h2 : (G s').val ≤ (G (s₀ * s')).val := by
    have := hmul (s : R) (s₀ : R)
    have heq : (s : R) * (s₀ : R) = ((s₀ * s' : S) : R) := by
      push_cast
      ring
    rw [heq] at this
    simpa [hG] using this
  have hle : G (s₀ * s') ≤ G s₀ := by
    by_contra hcon
    exact hmax _ ⟨s₀ * s', rfl⟩ (lt_of_le_of_ne h1 fun h => hcon (le_of_eq h.symm))
  exact h2.trans hle

end P86

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000086`).  **A localization of a commutative Goldie ring is Goldie.**

See the section note above: the annihilator conjunct is `MP_9_P_89`, and the uniform-dimension
conjunct — which is *false* on its own (`MP_9 P_85` is refuted) — becomes true once the ACC is
available, because the ACC collapses `ker (R → S⁻¹R)` to a single annihilator `l(s₀)` and
multiplication by `s₀` turns contraction into an independence-preserving map. -/
@[dart_metaproperty]
theorem MP_9_P_86 : MP_9 P_86 := by
  classical
  dsimp only [MP_9, RingProperty.left]
  intro R _ S _ h
  obtain ⟨h85, hacc⟩ := h
  -- The annihilator conjunct, via `MP_9_P_89` and the two chain/ACC conversions.
  have hR89 : P_89.left R := by
    intro f hann hmono
    choose X hX using hann
    have hmono' : ∀ n, (⟨leftAnnihilator (X n), X n, rfl⟩ :
        {I : Ideal R // ∃ Y : Set R, I = leftAnnihilator Y}) ≤ ⟨leftAnnihilator (X (n + 1)),
        X (n + 1), rfl⟩ := by
      intro n a ha
      have : a ∈ f n := by rw [hX n]; exact ha
      have h2 := hmono n this
      rw [hX (n + 1)] at h2
      exact h2
    obtain ⟨n, hn⟩ := P86.chain_of_wellFoundedGT
      (fun n => (⟨leftAnnihilator (X n), X n, rfl⟩ :
        {I : Ideal R // ∃ Y : Set R, I = leftAnnihilator Y})) hmono'
    refine ⟨n, fun a ha => ?_⟩
    rw [hX (n + 1)] at ha
    have := hn ha
    rw [hX n]
    exact this
  have hT89 : P_89.left (Localization S) := MP_9_P_89 (R := R) S hR89
  have haccT : WellFoundedGT
      {I : Ideal (Localization S) // ∃ X : Set (Localization S), I = leftAnnihilator X} := by
    refine P86.wellFoundedGT_of_chain fun f hf => ?_
    obtain ⟨n, hn⟩ := hT89 (fun n => ((f n).val : Set (Localization S)))
      (fun n => by
        obtain ⟨X, hX⟩ := (f n).property
        exact ⟨X, by rw [hX]; exact coe_leftAnnihilator X⟩)
      (fun n a ha => hf n ha)
    exact ⟨n, hn⟩
  refine ⟨?_, haccT⟩
  -- The uniform-dimension conjunct.
  obtain ⟨s₀, hs₀S, hs₀⟩ := P86.exists_max_ann hacc S
  have hker : ∀ r : R, algebraMap R (Localization S) r = 0 ↔ s₀ * r = 0 := by
    intro r
    constructor
    · intro h0
      obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (M := S) (S := Localization S) _).mp h0
      have hr : r ∈ leftAnnihilator ({(c : R)} : Set R) := by
        rw [mem_leftAnnihilator_singleton, mul_comm]
        exact hc
      have := hs₀ (c : R) c.property hr
      rw [mem_leftAnnihilator_singleton, mul_comm] at this
      exact this
    · intro h0
      exact (IsLocalization.map_eq_zero_iff (M := S) (S := Localization S) _).mpr
        ⟨⟨s₀, hs₀S⟩, h0⟩
  have hunit : IsUnit (algebraMap R (Localization S) s₀) :=
    IsLocalization.map_units (Localization S) ⟨s₀, hs₀S⟩
  rintro ⟨f, hne, hind⟩
  set g : ℕ → Submodule R R := fun n =>
    Submodule.map (LinearMap.mulLeft R s₀)
      (Ideal.comap (algebraMap R (Localization S)) (f n)) with hg
  -- Each `g n` maps into `f n`.
  have hgmap : ∀ (n : ℕ), ∀ y ∈ g n, algebraMap R (Localization S) y ∈ f n := by
    intro n y hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [LinearMap.mulLeft_apply, map_mul]
    simpa using Submodule.smul_mem (f n) (algebraMap R (Localization S) s₀)
      (Ideal.mem_comap.mp ha)
  refine h85 ⟨g, ?_, ?_⟩
  · -- nonzero
    intro n hbot
    refine hne n (le_bot_iff.mp fun y hy => ?_)
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S y
    have hsu : IsUnit (algebraMap R (Localization S) (s : R)) :=
      IsLocalization.map_units (Localization S) s
    have ha : a ∈ Ideal.comap (algebraMap R (Localization S)) (f n) := by
      rw [Ideal.mem_comap, ← IsLocalization.mk'_spec (Localization S) a s]
      simpa [mul_comm] using
        Submodule.smul_mem (f n) (algebraMap R (Localization S) (s : R)) hy
    have hmem : s₀ * a ∈ g n := ⟨a, ha, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : algebraMap R (Localization S) a = 0 := (hker a).mpr hmem
    have hz : IsLocalization.mk' (Localization S) a s *
        algebraMap R (Localization S) (s : R) = 0 := by
      rw [IsLocalization.mk'_spec, h0]
    rw [Submodule.mem_bot]
    exact hsu.mul_left_eq_zero.mp hz
  · -- independent
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxsup
    have hxf : algebraMap R (Localization S) x ∈ f i := hgmap i x hxi
    have hxsup' : algebraMap R (Localization S) x ∈ ⨆ (j) (_ : j ≠ i), f j := by
      have hle : (⨆ (j) (_ : j ≠ i), g j) ≤
          Submodule.comap (Algebra.linearMap R (Localization S))
            (Submodule.restrictScalars R (⨆ (j) (_ : j ≠ i), f j)) := by
        refine iSup_le fun j => iSup_le fun hj y hy => ?_
        simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Algebra.linearMap_apply]
        exact (le_iSup₂ (f := fun j (_ : j ≠ i) => f j) j hj) (hgmap j y hy)
      have h2 := hle hxsup
      simpa only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        Algebra.linearMap_apply] using h2
    have hzero : algebraMap R (Localization S) x = 0 :=
      Submodule.disjoint_def.mp (hind i) _ hxf hxsup'
    obtain ⟨a, ha, rfl⟩ := hxi
    rw [LinearMap.mulLeft_apply] at hzero ⊢
    rw [map_mul] at hzero
    have h0 : algebraMap R (Localization S) a = 0 := hunit.mul_right_eq_zero.mp hzero
    exact (hker a).mp h0

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000086`).

Both conjuncts split the same way and for the same structural reason, so `P_86` inherits the split
from its parts with no new ideas:

* the finite-uniform-dimension half is `MP_5_P_85` / `not_P_85_booleanWitness` (`P_85/Meta.lean`);
* the ACC-on-annihilators half is `PiIdeal.wellFoundedGT_of_proj` applied to the predicate
  "is a left annihilator", which is projection-stable because left annihilators in a product are
  products of left annihilators: `l(X) = ∏ᵢ l(Xᵢ)` where `Xᵢ` is the `i`-th coordinate projection
  of `X` (`PiIdeal.proj_leftAnnihilator`, no finiteness needed).

The refutation only needs the first conjunct: a field is Goldie (uniform dimension `1`, and its
annihilator lattice is `{0, R}`), while `∏_{n ∈ ℕ} 𝔽₂` already fails the uniform-dimension half.
So the ACC-annihilator conjunct never has to be examined for `MP_6`, although the
annihilator half is the half that looks hard. -/

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_86 : MP_5.{u} P_86 := by
  dsimp [MP_5, P_86, RingProperty.left]
  intro ι _ _ R _ hR
  refine ⟨MP_5_P_85 R (fun i => (hR i).1), ?_⟩
  refine PiIdeal.wellFoundedGT_of_proj
    (C := fun i (J : Ideal (R i)) => ∃ Y : Set (R i), J = leftAnnihilator Y)
    (fun I hI i => ?_) (fun i => (hR i).2)
  obtain ⟨X, rfl⟩ := hI
  exact ⟨PiIdeal.projSet X i, PiIdeal.proj_leftAnnihilator X i⟩

end DartLean
