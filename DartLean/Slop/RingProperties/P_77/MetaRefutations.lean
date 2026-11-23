module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.Rings.R_100153.SkewTruncatedCenter
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import DartLean.Slop.RingProperties.P_23.Meta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_77` -/

namespace DartLean

/-- `MP_10` (centre) fails for `P_77` (serial). DART-unrecorded. Witness: the local uniserial ring
`W = ℂ[π; conj]/(π³)` (`DartLean/Slop/Rings/R_100153/SkewTruncatedCenter.lean`); `W` is serial by
`T_71`, its centre is local (`MP_10_P_23`), and a local serial ring is uniserial (`T_71` again),
which the
centre `ℝ ⊕ ℂπ²` is not. -/
@[dart_metaproperty]
theorem not_MP_10_P_77.{u} : ¬ MP_10.{u} P_77 := fun h => by
  obtain ⟨hloc, hser⟩ := T_71.mp (R_100153.P_76_ulift_W.{u})
  have hZ : P_23 (Subring.center (ULift.{u} R_100153.W)) := MP_10_P_23 hloc
  have : IsLocalRing (Subring.center (ULift.{u} R_100153.W)) := hZ
  exact R_100153.not_P_76_center_ulift (T_71.mpr ⟨hZ, h hser⟩)

section

universe u

/-! ### Arbitrary products (`MP_6`) — **REFUTED**

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000077`).

Every field is serial (take the one-piece decomposition `⊤`), but `B = ∏_{n ∈ ℕ} 𝔽₂` is not.  The
reason is exactly the finiteness that `MP_5_P_77` exploits, run backwards: in *any* decomposition
`⨆ F i = ⊤`, the unit `1` already lies in a **finite** subsum, so `1 = ∑_{i ∈ s} a i` with
`a i ∈ F i` and `s` finite.  Reading this off in coordinate `n` of `B` shows every `n ∈ ℕ` has some
`i ∈ s` with `(a i)ₙ = 1`, hence `ε_n = ε_n · a i ∈ F i` for the coordinate idempotent `ε_n`.  Since
`ℕ` is infinite and `s` is finite, two distinct coordinates `n ≠ m` land in the same `F i`; but
`span {ε_n}` and `span {ε_m}` are incomparable (`booleanWitnessIdem_span_not_le`), contradicting
the requirement that the ideals below `F i` form a chain.

Independence of the family is never used — only `⨆ F i = ⊤` and the uniseriality of the pieces. -/

/-- A field is serial: the one-piece decomposition `⊤` works, since a field's ideal lattice is
`{⊥, ⊤}`. -/
theorem P_77_f2Witness : (P_77).left F2Witness.{u} := by
  refine ⟨PUnit.{u + 1}, fun _ => ⊤, ?_, ?_, ?_⟩
  · intro i
    have : (⨆ j, ⨆ (_ : j ≠ i), (⊤ : Ideal F2Witness.{u})) = ⊥ := by
      refine le_antisymm (iSup_le fun j => iSup_le fun hj => absurd (Subsingleton.elim j i) hj) bot_le
    rw [this]
    exact disjoint_bot_right
  · exact iSup_const
  · intro _ J K _ _
    rcases J.eq_bot_or_top with rfl | rfl
    · exact Or.inl bot_le
    · exact Or.inr le_top

/-- **`∏_{n ∈ ℕ} 𝔽₂` is not serial.** -/
theorem not_P_77_booleanWitness : ¬ (P_77).left BooleanWitness.{u} := by
  classical
  rintro ⟨ι', F, -, hsup, hchain⟩
  set e : BooleanWitness.{u} ≃+* (ℕ → ZMod 2) := ULift.ringEquiv with he
  have h1 : (1 : BooleanWitness.{u}) ∈ ⨆ i, F i := by rw [hsup]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at h1
  obtain ⟨a, hamem, hasum⟩ := h1
  have hsum : ∑ i ∈ a.support, a i = (1 : BooleanWitness.{u}) := hasum
  have hcoord : ∀ n : ℕ, ∃ i ∈ a.support, e (a i) n = 1 := by
    intro n
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hz : ∀ i ∈ a.support, e (a i) n = 0 := by
      intro i hi
      have hne := hcon i hi
      revert hne
      generalize e (a i) n = z
      revert z
      decide
    have h0 : (∑ i ∈ a.support, e (a i) n) = 0 := Finset.sum_eq_zero hz
    have hone : (∑ i ∈ a.support, e (a i) n) = 1 := by
      have hh := congrArg (fun x : BooleanWitness.{u} => e x n) hsum
      simpa [map_sum, Finset.sum_apply] using hh
    rw [h0] at hone
    exact absurd hone (by decide)
  choose c hcmem hc using hcoord
  have key : ∀ (b : BooleanWitness.{u}) (k : ℕ), e b k = 1 →
      booleanWitnessIdem.{u} k = booleanWitnessIdem.{u} k * b := by
    intro b k hb
    refine ULift.ext (funext fun j => ?_)
    change (Pi.single k (1 : ZMod 2) : ℕ → ZMod 2) j
      = (Pi.single k (1 : ZMod 2) : ℕ → ZMod 2) j * b.down j
    rcases eq_or_ne j k with rfl | hj
    · have : b.down j = 1 := hb
      simp [this]
    · simp [hj]
  have hin : ∀ k : ℕ, booleanWitnessIdem.{u} k ∈ F (c k) := by
    intro k
    rw [key (a (c k)) k (hc k)]
    exact (F (c k)).mul_mem_left _ (hamem (c k))
  obtain ⟨n, m, hnm, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨c k, hcmem k⟩ : {i // i ∈ a.support}))
  have hcnm : c n = c m := congrArg Subtype.val heq
  have hJ : Ideal.span {booleanWitnessIdem.{u} n} ≤ F (c n) :=
    Ideal.span_le.mpr (by simpa using hin n)
  have hK : Ideal.span {booleanWitnessIdem.{u} m} ≤ F (c n) :=
    Ideal.span_le.mpr (by simpa [hcnm] using hin m)
  rcases hchain (c n) _ _ hJ hK with hle | hle
  · exact booleanWitnessIdem_span_not_le hnm hle
  · exact booleanWitnessIdem_span_not_le (Ne.symm hnm) hle

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_77 : ¬ MP_6.{u} P_77 :=
  not_MP_6_of_booleanWitness P_77_f2Witness not_P_77_booleanWitness

/-- **Power series rings — REFUTED.**  DART-unrecorded (`METAPROP_000014` has
no record for `PROP_000077`).

Same witness as `not_MP_14_P_76`: the DVR `PSDvrWitness = (ULift ℚ)⟦t⟧`, which is uniserial hence
serial (`P_77_left_of_P_76_left`).  For a **local** ring serial collapses to uniserial: two proper
ideals of a local ring cannot sum to `⊤`, so in any independent family of ideals with supremum `⊤`
one member is already `⊤` (`exists_eq_top_of_iSupIndep_of_isLocalRing`) — i.e. the regular module
is indecomposable.  Since `S⟦X⟧` is local whenever `S` is (`isLocalRing_powerSeries`), a serial
`k⟦t, X⟧` would have to be uniserial, contradicting the incomparable pair `(C t)`, `(X)`
(`not_P_77_powerSeries`, `DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`). -/
@[dart_metaproperty]
theorem not_MP_14_P_77 : ¬ MP_14.{u} P_77 := fun h =>
  not_P_77_psDvrPowerSeries (h (R := PSDvrWitness.{u}) P_77_psDvrWitness)

end

/-- **`MP_11` (locality) fails for `P_77`** (serial), DART-unrecorded.  Every stalk of
`BooleanWitness = ∏_ℕ 𝔽₂` is a field, which is serial (`⊤` is uniserial).  But in `BooleanWitness`
a uniserial ideal contains no element with two nonzero coordinates `m ≠ n` (else it contains the
incomparable `(e_m)`, `(e_n)`), so a sum of uniserial ideals consists of finitely supported
sequences and cannot contain `1`.  Engine: `not_MP_11_of_boolean_witness`. -/
@[dart_metaproperty]
theorem not_MP_11_P_77 : ¬ MP_11.{u} P_77 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      refine ⟨PUnit, fun _ => ⊤, ?_, iSup_const, fun _ J L _ _ => ?_⟩
      · intro i
        simp
      · rcases Ideal.eq_bot_or_top J with rfl | rfl
        · exact Or.inl bot_le
        · rcases Ideal.eq_bot_or_top L with rfl | rfl
          · exact Or.inr bot_le
          · exact Or.inl le_rfl)
    (fun ⟨ι, f, _, hsup, hchain⟩ => by
      have hfin : ∀ i, ∀ x ∈ f i, ∃ s : Finset ℕ, ∀ n ∉ s, x.down n = 0 := by
        intro i x hx
        by_cases h : ∃ m, x.down m ≠ 0
        · obtain ⟨m, hm⟩ := h
          refine ⟨{m}, fun n hn => by_contra fun hn0 => ?_⟩
          have hmn : m ≠ n := fun h => hn (by simp [h])
          have hem : booleanWitnessIdem m ∈ f i :=
            booleanWitness_mul_idem_of_ne_zero x hm ▸ Ideal.mul_mem_right _ _ hx
          have hen : booleanWitnessIdem n ∈ f i :=
            booleanWitness_mul_idem_of_ne_zero x hn0 ▸ Ideal.mul_mem_right _ _ hx
          rcases hchain i _ _ ((Ideal.span_singleton_le_iff_mem _).mpr hem)
              ((Ideal.span_singleton_le_iff_mem _).mpr hen) with h | h
          · exact booleanWitnessIdem_span_not_le hmn h
          · exact booleanWitnessIdem_span_not_le hmn.symm h
        · push Not at h
          exact ⟨∅, fun n _ => h n⟩
      have h1 : (1 : BooleanWitness.{u}) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
      obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ n ∉ s, (1 : BooleanWitness.{u}).down n = 0 := by
        refine Submodule.iSup_induction f
          (motive := fun x => ∃ s : Finset ℕ, ∀ n ∉ s, x.down n = 0) h1 hfin
          ⟨∅, fun _ _ => rfl⟩ ?_
        rintro x y ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, fun n hn => ?_⟩
        rw [Finset.mem_union, not_or] at hn
        change x.down n + y.down n = 0
        rw [hs n hn.1, ht n hn.2, add_zero]
      obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
      exact one_ne_zero (hs n hn))

end DartLean
