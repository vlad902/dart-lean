module

public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Rings.R_15.P_44
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim
public import DartLean.Slop.Endomorphism.AlmostDisjointProjections
public import DartLean.Slop.Rings.R_15.P_17

@[expose] public section

namespace DartLean

section

namespace R_15

open EndFullyPrime

/-- The underlying space of `RING_000015`. -/
abbrev V15 : Type := ℕ →₀ ℚ

/-- `RING_000015` spelled out as an endomorphism ring. -/
abbrev E15 : Type := Module.End ℚ V15

theorem rank_V15 : Module.rank ℚ V15 = Cardinal.aleph0 := by
  rw [rank_finsupp_self]; simp

/-- The finite-rank ideal of `End_ℚ(ℚ^{(ℕ)})` — DART's "the other proper ideal". -/
noncomputable def F15 : TwoSidedIdeal E15 := finiteRankIdeal ℚ V15

theorem mem_F15 {f : E15} : f ∈ F15 ↔ (LinearMap.range f).FG := mem_finiteRankIdeal

/-- `V15` is not finitely generated (its dimension is `ℵ₀`). -/
theorem not_fg_top : ¬ (⊤ : Submodule ℚ V15).FG := by
  intro h
  have hfin : Module.Finite ℚ V15 := Module.finite_def.mpr h
  have := Module.rank_lt_aleph0_iff.mpr hfin
  rw [rank_V15] at this
  exact lt_irrefl _ this

theorem F15_ne_top : F15 ≠ ⊤ := by
  intro h
  have h1 : (1 : E15) ∈ F15 := by rw [h]; trivial
  rw [mem_F15] at h1
  exact not_fg_top (by rwa [show LinearMap.range (1 : E15) = ⊤ from LinearMap.range_id] at h1)

/-- A nonzero rank-one endomorphism: `v ↦ v 0 • δ₀`. -/
noncomputable def e15 : E15 :=
  LinearMap.smulRight (Finsupp.lapply (0 : ℕ) : V15 →ₗ[ℚ] ℚ) (Finsupp.single (0 : ℕ) (1 : ℚ))

theorem e15_ne_zero : e15 ≠ 0 := by
  intro h
  have := congrArg (fun f : E15 => f (Finsupp.single (0 : ℕ) (1 : ℚ))) h
  simp [e15, LinearMap.smulRight_apply, Finsupp.lapply_apply] at this

theorem e15_mem_F15 : e15 ∈ F15 := by
  rw [mem_F15]
  refine Submodule.FG.of_le (Submodule.fg_span_singleton (Finsupp.single (0 : ℕ) (1 : ℚ))) ?_
  rintro _ ⟨v, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem F15_ne_bot : F15 ≠ ⊥ := fun h =>
  e15_ne_zero ((TwoSidedIdeal.mem_bot E15).mp (h ▸ e15_mem_F15))

/-- **The two-sided ideals of `End_ℚ(ℚ^{(ℕ)})` are `0`, the finite-rank ideal, and the whole
ring.**  `≤ F15` because an element of infinite rank generates the unit ideal
(`exists_mul_mul_eq_one_of_not_fg_range`); `F15 ≤` because a two-sided ideal containing one
nonzero map contains every finite-rank map (`finiteRankIdeal_le_of_exists_ne_zero`). -/
theorem eq_bot_or_eq_F15 {I : TwoSidedIdeal E15} (hI : I ≠ ⊤) : I = ⊥ ∨ I = F15 := by
  by_cases h0 : ∀ f ∈ I, f = 0
  · refine Or.inl (le_antisymm (fun a ha => ?_) bot_le)
    exact (TwoSidedIdeal.mem_bot E15).mpr (h0 a ha)
  · push Not at h0
    obtain ⟨f, hfI, hf0⟩ := h0
    refine Or.inr (le_antisymm (fun a ha => ?_) (fun a ha => ?_))
    · rw [mem_F15]
      by_contra hfg
      obtain ⟨g, h, hgh⟩ := exists_mul_mul_eq_one_of_not_fg_range rank_V15 a hfg
      exact hI (TwoSidedIdeal.eq_top I (hgh ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ ha)))
    · exact finiteRankIdeal_le_of_exists_ne_zero hfI hf0 (mem_F15.mp ha)

/-- Every proper two-sided ideal is prime — DART's `PROP_000017` for this ring (`P_17_R_15`). -/
theorem isPrimeIdeal_of_ne_top {I : TwoSidedIdeal E15} (hI : I ≠ ⊤) : IsPrimeIdeal I :=
  ⟨hI, (prime_quotient_iff I).mp (P_17_R_15 I hI)⟩

end R_15

end

section

open Cardinal

open EndFullyPrime

/-- `Module.End ℚ (ℕ →₀ ℚ)` is in bijection (as sets, via `Basis.constr`) with the full function
space `ℕ → (ℕ →₀ ℚ)` (endomorphisms are freely determined by where the basis `{e_n}` is sent, with
no finite-support constraint), which has cardinality `ℵ₀ ^ ℵ₀ = 𝔠`. -/
@[dart_ring_fact]
theorem R_15_card_eq : Cardinal.mk R_15 = 𝔠 := by
  have hbasis : (ℕ → (ℕ →₀ ℚ)) ≃ₗ[ℚ] Module.End ℚ (ℕ →₀ ℚ) :=
    Finsupp.basisSingleOne.constr ℚ
  have hcard : Cardinal.mk R_15 = Cardinal.mk (ℕ → (ℕ →₀ ℚ)) := by
    dsimp [R_15]
    exact (Cardinal.mk_congr hbasis.toEquiv).symm
  have hM : Cardinal.mk (ℕ →₀ ℚ) = ℵ₀ := by
    have hi : Infinite (ℕ →₀ ℚ) :=
      Infinite.of_injective (fun n : ℕ => Finsupp.single 0 (n : ℚ))
        ((Finsupp.single_injective (0 : ℕ)).comp Nat.cast_injective)
    exact Cardinal.mk_eq_aleph0 _
  rw [hcard, ← Cardinal.power_def, hM, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

open R_15 in
/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000015`, the full linear ring
`End_ℚ(ℚ^{(ℕ)})` of a countable-dimensional space: **`1`** on both sides, recorded by DART as raw
input.

The poset of prime two-sided ideals is exactly `{0, F}` with `0 < F`, `F` the ideal of
finite-rank endomorphisms:

* every *proper* two-sided ideal is prime (`P_17_R_15`, DART's `PROP_000017`);
* the proper two-sided ideals are exactly `0` and `F` (`eq_bot_or_eq_F15`), because an
  endomorphism of infinite rank has `g f h = 1` and a nonzero ideal swallows every finite-rank
  map — both already in `DartLean/Slop/Endomorphism/EndFiniteRank.lean` and `DartLean/Slop/Endomorphism/EndFullyPrime.lean`.

So the chain `0 ⊊ F` gives `≥ 1` and "every prime is `0` or `F`" gives `≤ 1`.

`R_15` is noncommutative, so the statement uses `ringClassicalKrullDim` — the `Order.krullDim` of
the poset of prime **two-sided** ideals, which is DART's "supremum of lengths of chains of prime
ideals" and agrees with Mathlib's commutative-only `ringKrullDim` on commutative rings
(`ringClassicalKrullDim_eq_ringKrullDim`). -/
@[dart_ring_fact]
theorem R_15_krullDim_eq : ringClassicalKrullDim R_15 = 1 := by
  change ringClassicalKrullDim E15 = 1
  have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal E15) := isPrimeIdeal_of_ne_top (bot_ne_top : (⊥ : TwoSidedIdeal E15) ≠ ⊤)
  have htop : IsPrimeIdeal F15 := isPrimeIdeal_of_ne_top F15_ne_top
  have hltI : (⊥ : TwoSidedIdeal E15) < F15 := lt_of_le_of_ne bot_le (Ne.symm F15_ne_bot)
  have hlt : (⟨⊥, hbot⟩ : {P : TwoSidedIdeal E15 // IsPrimeIdeal P}) < ⟨F15, htop⟩ :=
    Subtype.mk_lt_mk.mpr hltI
  refine le_antisymm ?_ ?_
  · rw [ringClassicalKrullDim, Order.krullDim_le_one_iff]
    rintro ⟨P, hP⟩
    rcases eq_bot_or_eq_F15 hP.1 with rfl | rfl
    · exact Or.inl fun Q _ => (bot_le : (⊥ : TwoSidedIdeal E15) ≤ Q.val)
    · refine Or.inr fun Q hQ => ?_
      have hle : F15 ≤ Q.val := hQ
      rcases eq_bot_or_eq_F15 Q.property.1 with hb | hf
      · rw [hb] at hle
        exact absurd (le_antisymm hle bot_le) F15_ne_bot
      · exact (hf.le : Q.val ≤ F15)
  · refine le_trans ?_ (Order.height_le_krullDim
      (⟨F15, htop⟩ : {P : TwoSidedIdeal E15 // IsPrimeIdeal P}))
    have h1 : (1 : ℕ∞) ≤ Order.height (⟨F15, htop⟩ : {P : TwoSidedIdeal E15 // IsPrimeIdeal P}) :=
      le_trans le_add_self (Order.height_add_one_le hlt)
    exact_mod_cast h1

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_15_krullDim_op_eq : ringClassicalKrullDim R_15ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]; exact R_15_krullDim_eq

/-- DART's `DIM_000002` (composition length) for `RING_000015` (the full linear ring of a
countable-dimensional vector space): `∞`.  `R_15` fails invariant basis number (`not_P_44_R_15`),
whereas an Artinian ring is semilocal, hence of stable range 1, hence stably finite, hence has
IBN. -/
@[dart_ring_fact]
theorem R_15_length_eq : Module.length R_15 R_15 = ⊤ := by
  have : Nontrivial R_15 := by unfold R_15; infer_instance
  exact length_self_eq_top_of_not_P_44 not_P_44_R_15

/-- DART's `DIM_000002` (composition length) for `RING_000015`, **right** value: `∞`.
`P_44` (invariant basis number) is symmetric, so the same refutation covers `R_15ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_15_length_op_eq : Module.length R_15ᵐᵒᵖ R_15ᵐᵒᵖ = ⊤ := by
  have : Nontrivial R_15 := by unfold R_15; infer_instance
  exact length_op_eq_top_of_not_P_44 not_P_44_R_15

end

section

/-! ## `RING_000015` (`End_ℚ(ℚ^(ℕ))`): global dimension `≥ 2` on both sides

ZFC lower bound: the coordinate projections `proj S` (`S ⊆ ℕ`) form a `Set ℕ`-indexed Boolean
family of idempotents with `proj {i} ≠ 0`, so by Osofsky's ultrafilter ideal
(`two_le_globalDimension_of_booleanIdempotents`) neither side is hereditary.  The exact value is
`n + 1` when `2^ℵ₀ = ℵₙ` (B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer.
Math. Soc. 151 (1970) 641–649, abstract; Theorem A with Prop. 5, plus the upper bound of
B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968) 315–322), so it
is independent of ZFC. -/

namespace R_15

open AlmostDisjointProj

/-- The coordinate projection onto `S`, as an element of `R_15`. -/
noncomputable def e (S : Set ℕ) : R_15 := proj S

theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := (proj_mul S T).symm

theorem e_empty : e ∅ = 0 := by
  refine LinearMap.ext fun f => Finsupp.ext fun i => ?_
  change proj ∅ f i = 0
  simp [proj_apply]

theorem e_single_ne_zero (i : ℕ) : e {i} ≠ 0 := by
  intro h
  have := congrArg (fun g : Module.End ℚ (ℕ →₀ ℚ) => g (Finsupp.single i 1) i) h
  simp [e, proj_apply] at this

end R_15

/-- **`2 ≤ l.gl.dim R_15`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_15 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_15 :=
  two_le_globalDimension_of_booleanIdempotents R_15.e R_15.e_inter
    R_15.e_empty R_15.e_single_ne_zero

/-- **`2 ≤ r.gl.dim R_15`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_15_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_15ᵐᵒᵖ :=
  two_le_globalDimension_op_of_booleanIdempotents R_15.e R_15.e_inter
    R_15.e_empty R_15.e_single_ne_zero

end

end DartLean
