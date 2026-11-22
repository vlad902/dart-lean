module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_62.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

/-! # `R_62`: ring-property facts

Proofs of `P_m` facts about `R_62` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000062`.** -/
@[dart_ring_property]
theorem P_1_R_62 (prm : R_62.Param) : P_1 (R_62 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- **`PROP_000023` (local) holds for `RING_000062`**: the trivial extension `T(ℚ, V) = ℚ ⊕ V`
is a trivial square-zero extension of the field `ℚ`, hence local
(`instIsLocalRing_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_23_R_62 (prm : R_62.Param.{u}) : P_23 (R_62 prm) := by
  dsimp [P_23, R_62]
  exact instIsLocalRing_trivSqZeroExt (k := ℚ) (M := prm.V)

end

section

open TrivSqZeroExt

/-! ### `¬ P_63` (not Artinian) for `RING_000062`: the trivial extension `T(ℚ, V)`

DART's own reason: *"Every subspace of `V` gives rise to an ideal, and there is an infinitely
descending chain of these."*  Rather than build that chain by hand, this uses the composition
length: `kerIdeal ℚ V` (the ideal `0 ⊕ V`), viewed as an `R_62`-module, acts on `V` exactly through
`fst : R_62 → ℚ` (`kerToV`, a `fst`-semilinear bijection), so its `R_62`-length equals the
`ℚ`-length of `V`, which is `∞` because `V` is infinite-dimensional (`Module.length_eq_rank`).
Additivity of length along `kerIdeal ↪ R_62 ↠ ℚ` then gives `Module.length R_62 R_62 = ∞`, and
Hopkins–Levitzki (`length_self_eq_top_iff`, `T_100028`) turns that directly into `¬ IsArtinianRing
R_62`, i.e. `¬ P_63`. This *is* DART's chain, packaged through length rather than exhibited by
hand: `Module.length R M = ⊤` unwinds to exactly "no strict upper bound on the length of a chain
of submodules of `M`", which for `kerIdeal` is the descending chain of subspaces of `V`. -/

namespace R_62

variable (prm : R_62.Param.{u})

/-- `kerIdeal`, as a `TrivSqZeroExt ℚ V`-module, acts exactly through `fst : TrivSqZeroExt ℚ V →
ℚ` on `V`: this is the `fst`-semilinear bijection witnessing that fact. -/
noncomputable def kerToV :
    (kerIdeal ℚ prm.V) →ₛₗ[(fstHom ℚ ℚ prm.V : TrivSqZeroExt ℚ prm.V →+* ℚ)] prm.V where
  toFun x := (x : TrivSqZeroExt ℚ prm.V).snd
  map_add' x y := by simp
  map_smul' r x := by
    have hx0 : (x : TrivSqZeroExt ℚ prm.V).fst = 0 := by
      have hmem := (mem_kerIdeal_iff_inr ℚ prm.V (x : TrivSqZeroExt ℚ prm.V)).mp x.property
      rw [hmem, fst_inr]
    change ((r • x : kerIdeal ℚ prm.V) : TrivSqZeroExt ℚ prm.V).snd = _
    have hsmul : ((r • x : kerIdeal ℚ prm.V) : TrivSqZeroExt ℚ prm.V)
        = r * (x : TrivSqZeroExt ℚ prm.V) := rfl
    simp [hsmul, snd_mul, hx0]

theorem kerToV_bijective : Function.Bijective (kerToV prm) := by
  constructor
  · intro x y hxy
    have hx0 : (x : TrivSqZeroExt ℚ prm.V) = inr (x : TrivSqZeroExt ℚ prm.V).snd :=
      (mem_kerIdeal_iff_inr ℚ prm.V (x : TrivSqZeroExt ℚ prm.V)).mp x.property
    have hy0 : (y : TrivSqZeroExt ℚ prm.V) = inr (y : TrivSqZeroExt ℚ prm.V).snd :=
      (mem_kerIdeal_iff_inr ℚ prm.V (y : TrivSqZeroExt ℚ prm.V)).mp y.property
    have hsnd : (x : TrivSqZeroExt ℚ prm.V).snd = (y : TrivSqZeroExt ℚ prm.V).snd := hxy
    exact Subtype.ext (hx0.trans (hsnd ▸ hy0.symm))
  · intro v
    refine ⟨⟨inr v, ?_⟩, snd_inr (R := ℚ) v⟩
    rw [mem_kerIdeal_iff_inr, snd_inr]

theorem fstHom_surjective : Function.Surjective (fstHom ℚ ℚ prm.V) := by
  intro r
  obtain ⟨x, hx⟩ := fst_surjective (R := ℚ) (M := prm.V) r
  exact ⟨x, by rw [fstHom_apply]; exact hx⟩

/-- `V` is infinite-dimensional over `ℚ`, so its `ℚ`-length is `∞`. -/
theorem length_V_eq : Module.length ℚ prm.V = ⊤ := by
  rw [Module.length_eq_rank, Cardinal.toENat_eq_top]
  by_contra hc
  rw [not_le] at hc
  exact prm.not_finiteDimensional (Module.rank_lt_aleph0_iff.mp hc)

theorem length_kerIdeal_eq :
    Module.length (TrivSqZeroExt ℚ prm.V) (kerIdeal ℚ prm.V) = ⊤ := by
  have hRHS : RingHomSurjective (fstHom ℚ ℚ prm.V : TrivSqZeroExt ℚ prm.V →+* ℚ) :=
    ⟨fstHom_surjective prm⟩
  rw [length_eq_of_semilinear (kerToV prm) (kerToV_bijective prm)]
  exact length_V_eq prm

theorem length_eq : Module.length (TrivSqZeroExt ℚ prm.V) (TrivSqZeroExt ℚ prm.V) = ⊤ := by
  rw [length_eq_add_submodule (kerIdeal ℚ prm.V), length_kerIdeal_eq prm]
  simp

end R_62

/-- **`PROP_000063` (Artinian) fails on the left for `RING_000062`**: every subspace of `V` gives
an ideal of `R_62`, and the infinite-dimensionality of `V` produces an infinite descending chain
of these (packaged here through `Module.length = ⊤` and Hopkins–Levitzki). -/
@[dart_ring_property]
theorem not_P_63_left_R_62 (prm : R_62.Param.{u}) : ¬ P_63.left (R_62 prm) := by
  dsimp [P_63, RingProperty.left]
  unfold R_62
  change ¬ IsArtinianRing (TrivSqZeroExt ℚ prm.V)
  exact (length_self_eq_top_iff _).mp (R_62.length_eq prm)

/-- `PROP_000063` (Artinian) fails on the right for `RING_000062`: `R_62` is commutative, so the
right side is free from the left. -/
@[dart_ring_property]
theorem not_P_63_right_R_62 (prm : R_62.Param.{u}) : ¬ P_63.right (R_62 prm) := fun hright =>
  not_P_63_left_R_62 prm (P_63.well_defined (RingEquiv.toOpposite (R_62 prm)).symm hright)

end

section

namespace R_62

variable (prm : R_62.Param.{u})

theorem fst_mul' (a x : R_62 prm) : (a * x).fst = a.fst * x.fst :=
  TrivSqZeroExt.fst_mul (R := ℚ) (M := prm.V) a x

theorem snd_mul' (a x : R_62 prm) : (a * x).snd = a.fst • x.snd + x.fst • a.snd := by
  refine (TrivSqZeroExt.snd_mul (R := ℚ) (M := prm.V) a x).trans ?_
  rw [op_smul_eq_smul]

/-- Every annihilator in `T(ℚ, V)` is `R`, `0 ⊕ V`, or `0`. -/
theorem ann_cases (X : Set (R_62 prm)) :
    {a : R_62 prm | ∀ x ∈ X, a * x = 0} = Set.univ ∨
      {a : R_62 prm | ∀ x ∈ X, a * x = 0} = {a | a.fst = 0} ∨
      {a : R_62 prm | ∀ x ∈ X, a * x = 0} = {0} := by
  by_cases h1 : ∃ x ∈ X, x.fst ≠ 0
  · right; right
    obtain ⟨x, hx, hxf⟩ := h1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro ha
      have h := ha x hx
      have hf : a.fst = 0 := by
        have := congrArg TrivSqZeroExt.fst h
        rw [fst_mul'] at this
        simpa [hxf] using this
      have hs : a.snd = 0 := by
        have := congrArg TrivSqZeroExt.snd h
        rw [snd_mul', hf] at this
        simpa [hxf] using this
      exact TrivSqZeroExt.ext hf hs
    · rintro rfl x _; exact zero_mul x
  · push Not at h1
    by_cases h2 : ∃ x ∈ X, x ≠ 0
    · right; left
      obtain ⟨x, hx, hx0⟩ := h2
      have hxs : x.snd ≠ 0 := fun hs => hx0 (TrivSqZeroExt.ext (h1 x hx) hs)
      ext a
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro ha
        have := congrArg TrivSqZeroExt.snd (ha x hx)
        rw [snd_mul', h1 x hx] at this
        simpa [hxs] using this
      · intro ha x' hx'
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [fst_mul', ha]; simp
        · rw [snd_mul', ha, h1 x' hx']; simp
    · left
      push Not at h2
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro x hx
      rw [h2 x hx, mul_zero]

end R_62

/-- `RING_000062` has ACC on (left) annihilators (`PROP_000089`): it is commutative with only
three annihilators `R ⊇ 0 ⊕ V ⊇ 0`, so no strictly ascending chain has length `> 3`. -/
@[dart_ring_property]
theorem P_89_left_R_62 (prm : R_62.Param) : P_89.left (R_62 prm) := by
  intro f hann hmono
  let S : Set (Set (R_62 prm)) :=
    {Set.univ, {a | a.fst = 0}, {0}}
  have hS : S.Finite := by simp [S]
  have hmem : ∀ n, f n ∈ S := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    rw [hX]
    rcases R_62.ann_cases prm X with h | h | h <;> simp [S, h]
  have : Finite S := hS.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨f n, hmem n⟩ : S))
  have heq' : f i = f j := congrArg Subtype.val heq
  have hmono' : Monotone f := monotone_nat_of_le_succ hmono
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, (hmono' (Nat.succ_le_of_lt h)).trans heq'.symm.le⟩
  · exact ⟨j, (hmono' (Nat.succ_le_of_lt h)).trans heq'.le⟩

end

end DartLean
