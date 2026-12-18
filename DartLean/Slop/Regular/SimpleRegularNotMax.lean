module

public import DartLean.Slop.Regular.SimpleRegularRank
public import DartLean.Slop.Regular.CornerPackingAnyChar
public import DartLean.Slop.Regular.CentralRankPacking
public import DartLean.Slop.Regular.SeparatedRankCuts
public import DartLean.Slop.Regular.SmallCoefficientSubring
public import DartLean.Slop.Regular.RankSeparatedColumns
public import DartLean.Slop.Socle.MaxRingCyclicBlocks
public import DartLean.Slop.LinearAlgebra.EventuallyIndependentRows
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Simple non-Artinian regular self-injective directly finite rings are not Max

This file proves that a simple, non-Artinian, directly finite (Dedekind-finite),
von Neumann regular, left self-injective ring `R` is neither a left Max ring (`not_P_148_left`)
nor a right Max ring (`not_P_148_right`).

## Proof outline

Let `N := SimpleRegularRank.rankFunction hsim hreg hinj hdf` be the unique faithful normalized
rank function on `R` (Goodearl, Thm. 16.14 & Cor. 16.15), which classifies idempotent embeddings
and isomorphisms and realizes all real sub-ranks `α ∈ [0, N(e)]` (`SimpleRegularRank`).

1. **Subdivision, block legs, and corner bundles (§1)**:
   From `SimpleRegularRank.exists_idempotent_of_rank_eq` and `iso_iff_rank_eq` /
   `embeds_iff_rank_le`, any idempotent `e` accommodates `m` disjoint isomorphic copies of `h`
   whenever `m * N(h) ≤ N(e)` (`exists_block_legs`), and any idempotent `q` in a corner `h R h`
   of normalized rank `≥ 1 / s` admits `s` maps jointly recovering `h` (`exists_corner_bundle`,
   and symmetrically in `Rᵐᵒᵖ`, `exists_corner_bundle_op`).

2. **Small-cardinal case `#R < 2 ^ 𝔠` (§2)**:
   A dyadic orthogonal sequence `e n` of rank `2^{-(n+1)}` with paired blocks
   `H n = e (2 n) + e (2 n + 1)` forms a `MaxRingIND.BlockFrame R (Subring.center R)` of widths
   `2^{n+1}`. Binary prefix rows (`exists_binary_coefficient_rows`) yield exact extraction on
   every finite set of labels, refuting both `P_148.left R` (directly via `BlockFrame`) and
   `P_148.right R` (via the opposite finite-support ideal and left self-injective interpolation
   on `R`).

3. **Polynomial schedule and rapid-error quotients (§3)**:
   An orthogonal sequence `e n` of rank `1 / ((n + 1)(n + 2))` grouped into sixth-power blocks
   `h n = ∑_{j ∈ [n⁶, (n+1)⁶)} e j` gives `n⁴ * N(h n) ≤ N(e n)` for `n ≥ 378`. Passing to the
   left ideal `T_left = {z | N(z * e n) rapid}` (for `¬ P_148.left R`, gluing via
   `MaxRingIND.exists_mul_blocks`) or the right ideal `T_right = {op z | N(e n * z) rapid}`
   (for `¬ P_148.right R`, gluing via `SelfInjOrth.exists_interpolate`) reduces both sides to
   constructing blockwise columns and extractors with rapidly decaying normalized rank defect.

4. **Large-cardinal case `𝔠 < #R` (§4–§5)**:
   Using the logarithmic scale `r n = 1 / (Nat.log 2 (n + 2) + 1)` in
   `PseudoRankFunction.exists_nested_rank_packings` and transferring packings into the corners
   `h n` via `CornerPacking.exists_corner_packing_any_char` (uniform across characteristic `0` and
   prime characteristic `p > 0`), the corner separation is at least `1 / (16 n) = 4 / (64 n)`
   for all `n ≥ 4096`. `RankSeparatedColumns.exists_column_leftInverse` and
   `tendsto_pow_mul_rankDefect_bound` then construct the rapid-error blocks uniformly over any
   ring `S` satisfying the block/corner axioms, instantiated at `S = R` (for `not_P_148_right`)
   and `S = Rᵐᵒᵖ` (for `not_P_148_left`).
-/

namespace DartLean.SimpleRegularNotMax

open Cardinal Filter Topology
open scoped BigOperators

universe u

/-! ## Section 1: Subdivision, block legs, and corner bundles -/

section SubdivisionAndBundles

variable {R : Type u} [Ring R]

private theorem exists_disjoint_subidempotents
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {e : R} (he : IsIdempotentElem e) (m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hle : (m : ℝ) * α ≤ SimpleRegularRank.rankFunction hsim hreg hinj hdf e) :
    ∃ q : Fin m → R,
      (∀ i, IsIdempotentElem (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ i, e * q i = q i ∧ q i * e = q i) ∧
      (∀ i, SimpleRegularRank.rankFunction hsim hreg hinj hdf (q i) = α) := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  induction m generalizing e with
  | zero =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ m ih =>
    have hα_le : α ≤ N e := by
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    obtain ⟨f, hf, hef, hfe, hNf⟩ :=
      SimpleRegularRank.exists_idempotent_of_rank_eq hsim hreg hinj hdf hnotArt he hα hα_le
    have hrem : IsIdempotentElem (e - f) := IsIdempotentElem.sub hf he hfe hef
    have hNrem : N (e - f) = N e - α := by
      rw [N.sub_of_le hf he hfe hef, hNf]
    have hle' : (m : ℝ) * α ≤ N (e - f) := by
      rw [hNrem]
      rw [Nat.cast_succ, add_mul, one_mul] at hle
      linarith
    obtain ⟨q', hq', ho', hrem_q', hNq'⟩ := ih hrem hle'
    have hfe_rem : f * (e - f) = 0 := by rw [mul_sub, hfe, hf.eq, sub_self]
    have hrem_f : (e - f) * f = 0 := by rw [sub_mul, hef, hf.eq, sub_self]
    have he_rem : e * (e - f) = e - f := by rw [mul_sub, he.eq, hef]
    have hrem_e : (e - f) * e = e - f := by rw [sub_mul, he.eq, hfe]
    refine ⟨Fin.cons f q', fun i => Fin.cases hf hq' i, ?_, ?_, fun i => Fin.cases hNf hNq' i⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← (hrem_q' j).1, ← mul_assoc, hfe_rem, zero_mul]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← (hrem_q' i).2, mul_assoc, hrem_f, mul_zero]
        | succ j =>
          simp only [Fin.cons_succ]
          exact ho' i j fun h => hij (by rw [h])
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨hef, hfe⟩
      | succ i =>
        simp only [Fin.cons_succ]
        exact ⟨by rw [← (hrem_q' i).1, ← mul_assoc, he_rem],
          by rw [← (hrem_q' i).2, mul_assoc, hrem_e]⟩

private theorem exists_idempotent_subdivision
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {u : R} (hu : IsIdempotentElem u) {m : ℕ} (hm : 0 < m) :
    ∃ f : Fin m → R,
      (∀ i, IsIdempotentElem (f i)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ i, u * f i = f i ∧ f i * u = f i) ∧
      (∑ i, f i = u) ∧
      (∀ i, SimpleRegularRank.rankFunction hsim hreg hinj hdf (f i) =
        SimpleRegularRank.rankFunction hsim hreg hinj hdf u / (m : ℝ)) := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : (m : ℝ) * (N u / (m : ℝ)) ≤ N u := by
    rw [mul_div_cancel₀ _ hmR.ne']
  obtain ⟨f, hf, ho, huf, hNf⟩ :=
    exists_disjoint_subidempotents hsim hnotArt hreg hinj hdf hu m (div_nonneg (N.nonneg u) hmR.le)
      hle
  obtain ⟨hsum_idem, hsum_rank⟩ :=
    N.rank_sum_orthogonal Finset.univ f (fun i _ => hf i) (fun i _ j _ hij => ho i j hij)
  have hsum_eq : ∑ i, f i = u := by
    have hl : u * (∑ i, f i) = ∑ i, f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (huf i).1
    have hr : (∑ i, f i) * u = ∑ i, f i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (huf i).2
    have hz : N (u - ∑ i, f i) = 0 := by
      have hNf' : ∀ i, N (f i) = N u / (m : ℝ) := hNf
      rw [N.sub_of_le hsum_idem hu hr hl, hsum_rank]
      simp only [hNf', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        mul_div_cancel₀ _ hmR.ne', sub_self]
    exact (sub_eq_zero.mp (SimpleRegularRank.rankFunction_isRankFunction hsim hreg hinj hdf _ hz)).symm
  exact ⟨f, hf, ho, huf, hsum_eq, hNf⟩

private theorem exists_block_legs
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {e h : R} (he : IsIdempotentElem e) (hh : IsIdempotentElem h) (m : ℕ)
    (hle : (m : ℝ) * SimpleRegularRank.rankFunction hsim hreg hinj hdf h ≤
      SimpleRegularRank.rankFunction hsim hreg hinj hdf e) :
    ∃ a b : Fin m → R,
      (∀ i, e * a i = a i ∧ a i * h = a i ∧ h * b i = b i ∧ b i * e = b i) ∧
      ∀ i j, b i * a j = if i = j then h else 0 := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  obtain ⟨q, hq, hqo, hqe, hNq⟩ :=
    exists_disjoint_subidempotents hsim hnotArt hreg hinj hdf he m (N.nonneg h) hle
  have hiso (i : Fin m) : ∃ a b : R,
      q i * a = a ∧ a * h = a ∧ h * b = b ∧ b * q i = b ∧ a * b = q i ∧ b * a = h :=
    (SimpleRegularRank.iso_iff_rank_eq hsim hreg hinj hdf (hq i) hh).mpr (hNq i)
  choose a b hqa hah hhb hbq _ hba using hiso
  refine ⟨a, b, fun i => ⟨?_, hah i, hhb i, ?_⟩, fun i j => ?_⟩
  · rw [← hqa i, ← mul_assoc, (hqe i).1]
  · rw [← hbq i, mul_assoc, (hqe i).2]
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, hba i]
    · rw [ite_eq_right hij, ← hbq i, ← hqa j, mul_assoc, ← mul_assoc (q i), hqo i j hij,
        zero_mul, mul_zero]

private theorem exists_corner_bundle_raw
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {h q : R} (hh : IsIdempotentElem h) (hq : IsIdempotentElem q)
    (hhq : h * q = q) (hqh : q * h = q)
    {s : ℕ} (hs : 0 < s)
    (hsize : SimpleRegularRank.rankFunction hsim hreg hinj hdf h / (s : ℝ) ≤
      SimpleRegularRank.rankFunction hsim hreg hinj hdf q) :
    ∃ a b : Fin s → R,
      (∀ i, h * a i = a i ∧ a i * h = a i ∧ a i * q = a i) ∧
      (∀ i, h * b i = b i ∧ b i * h = b i ∧ q * b i = b i) ∧
      ∑ i, a i * b i = h := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  obtain ⟨f, hf, -, hhf, hsum, hNf⟩ :=
    exists_idempotent_subdivision hsim hnotArt hreg hinj hdf hh hs
  have hemb (i : Fin s) : SimpleRegularRank.Embeds (f i) q :=
    (SimpleRegularRank.embeds_iff_rank_le hsim hreg hinj hdf (hf i) hq).mpr
      (by rw [hNf i]; exact hsize)
  choose a b hfa haq hqb hbf hab using hemb
  refine ⟨a, b, fun i => ⟨?_, ?_, haq i⟩, fun i => ⟨?_, ?_, hqb i⟩, ?_⟩
  · rw [← hfa i, ← mul_assoc, (hhf i).1]
  · rw [← haq i, mul_assoc, hqh]
  · rw [← hqb i, ← mul_assoc, hhq]
  · rw [← hbf i, mul_assoc, (hhf i).2]
  · simp_rw [hab]; exact hsum

private theorem exists_corner_bundle
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {h : R} (hh : IsIdempotentElem h)
    (hN : 0 < SimpleRegularRank.rankFunction hsim hreg hinj hdf h)
    {q : hh.Corner} (hq : IsIdempotentElem q) {s : ℕ} (hs : 0 < s)
    (hsize : 1 / (s : ℝ) ≤
      ((SimpleRegularRank.rankFunction hsim hreg hinj hdf).corner hh hN) q) :
    ∃ w d : Fin s → hh.Corner, (∀ i, q * w i = w i) ∧ ∑ i, d i * w i = 1 := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hq' : IsIdempotentElem q.val := congrArg Subtype.val hq.eq
  have hsize' : N h / (s : ℝ) ≤ N q.val := by
    rw [PseudoRankFunction.corner_apply, le_div_iff₀ hN, one_div_mul_eq_div] at hsize
    exact hsize
  obtain ⟨a, b, ha, hb, hsum⟩ :=
    exists_corner_bundle_raw hsim hnotArt hreg hinj hdf hh hq'
      (Corner.mul_val hh q) (Corner.val_mul hh q) hs hsize'
  let d (i : Fin s) : hh.Corner := ⟨a i, (Subsemigroup.mem_corner_iff hh).mpr ⟨(ha i).1, (ha i).2.1⟩⟩
  let w (i : Fin s) : hh.Corner := ⟨b i, (Subsemigroup.mem_corner_iff hh).mpr ⟨(hb i).1, (hb i).2.1⟩⟩
  refine ⟨w, d, fun i => Subtype.ext (hb i).2.2, Subtype.ext ?_⟩
  have hsumval (F : Fin s → hh.Corner) : (∑ i, F i).val = ∑ i, (F i).val :=
    map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : hh.Corner →+ R) F _
  rw [hsumval]
  exact hsum

private theorem isIdempotentElem_op {h : R} (hh : IsIdempotentElem h) :
    IsIdempotentElem (MulOpposite.op h) := by
  change MulOpposite.op h * MulOpposite.op h = MulOpposite.op h
  rw [← MulOpposite.op_mul, hh.eq]

private theorem exists_corner_bundle_op
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R)
    {h : R} (hh : IsIdempotentElem h)
    (hN : 0 < (SimpleRegularRank.rankFunction hsim hreg hinj hdf).op (MulOpposite.op h))
    {q : (isIdempotentElem_op hh).Corner} (hq : IsIdempotentElem q) {s : ℕ} (hs : 0 < s)
    (hsize : 1 / (s : ℝ) ≤
      ((SimpleRegularRank.rankFunction hsim hreg hinj hdf).op.corner (isIdempotentElem_op hh) hN) q) :
    ∃ w d : Fin s → (isIdempotentElem_op hh).Corner,
      (∀ i, q * w i = w i) ∧ ∑ i, d i * w i = 1 := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  have hq' : IsIdempotentElem q.val.unop := by
    have := congrArg (fun z : (isIdempotentElem_op hh).Corner => z.val.unop) hq.eq
    simpa [IsIdempotentElem] using this
  have hhq : h * q.val.unop = q.val.unop := by
    have := congrArg MulOpposite.unop (Corner.val_mul (isIdempotentElem_op hh) q)
    simpa using this
  have hqh : q.val.unop * h = q.val.unop := by
    have := congrArg MulOpposite.unop (Corner.mul_val (isIdempotentElem_op hh) q)
    simpa using this
  have hsize' : N h / (s : ℝ) ≤ N q.val.unop := by
    rw [PseudoRankFunction.corner_apply, le_div_iff₀ hN, one_div_mul_eq_div] at hsize
    exact hsize
  obtain ⟨a, b, ha, hb, hsum⟩ :=
    exists_corner_bundle_raw hsim hnotArt hreg hinj hdf hh hq' hhq hqh hs hsize'
  let w (i : Fin s) : (isIdempotentElem_op hh).Corner :=
    ⟨MulOpposite.op (a i), (Subsemigroup.mem_corner_iff (isIdempotentElem_op hh)).mpr
      ⟨MulOpposite.unop_injective (by simpa using (ha i).2.1),
       MulOpposite.unop_injective (by simpa using (ha i).1)⟩⟩
  let d (i : Fin s) : (isIdempotentElem_op hh).Corner :=
    ⟨MulOpposite.op (b i), (Subsemigroup.mem_corner_iff (isIdempotentElem_op hh)).mpr
      ⟨MulOpposite.unop_injective (by simpa using (hb i).2.1),
       MulOpposite.unop_injective (by simpa using (hb i).1)⟩⟩
  refine ⟨w, d, fun i => Subtype.ext (MulOpposite.unop_injective ?_),
    Subtype.ext (MulOpposite.unop_injective ?_)⟩
  · change (q.val * MulOpposite.op (a i)).unop = a i
    rw [MulOpposite.unop_mul, MulOpposite.unop_op]
    exact (ha i).2.2
  · have hsumval (F : Fin s → (isIdempotentElem_op hh).Corner) :
        (∑ i, F i).val.unop = ∑ i, (F i).val.unop := by
      let φ : (isIdempotentElem_op hh).Corner →+ R :=
        ⟨⟨fun z => z.val.unop, rfl⟩, fun _ _ => rfl⟩
      exact map_sum φ F _
    rw [hsumval]
    change ∑ i, (MulOpposite.op (b i) * MulOpposite.op (a i)).unop = h
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    exact hsum

end SubdivisionAndBundles

/-! ## Section 2: Small-cardinal refutations (`#R < 2 ^ 𝔠`) -/

section SmallCardinal

variable {R : Type u} [Ring R]

private theorem sum_dyadic_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem dyadic_pair_rank_bound (n : ℕ) :
    ((2 ^ (n + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (2 * (n + 1) + 1) + (1 / 2 : ℝ) ^ (2 * (n + 1) + 2)) ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
  have h1 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (2 * (n + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [two_mul, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
    norm_num
  have h2 : (1 / 2 : ℝ) ^ (2 * (n + 1) + 1) + (1 / 2 : ℝ) ^ (2 * (n + 1) + 2) =
      (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (n + 1)) := by
    rw [pow_succ, pow_succ, pow_succ]
    ring
  rw [Nat.cast_pow, Nat.cast_ofNat, h2]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  calc
    (2 : ℝ) ^ (n + 1) * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (n + 1)))
        = (3 / 4 : ℝ) * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (2 * (n + 1))) := by ring
    _ = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by rw [h1]
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by linarith

private theorem exists_dyadic_data
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) :
    ∃ (e H p : ℕ → R) (a d : (n : ℕ) → Fin (2 ^ (n + 1)) → R),
      OrthogonalIdempotents e ∧
      OrthogonalIdempotents H ∧
      (∀ n, e n ≠ 0) ∧
      (∀ z : R, (∀ n, e n * z = 0) → z = 0) ∧
      (∀ z : R, (∀ n, H n * z = 0) → z = 0) ∧
      (∀ n, H n = e (2 * n) + e (2 * n + 1)) ∧
      (∀ n, e n * H (n / 2) = e n ∧ H (n / 2) * e n = e n) ∧
      (∀ N, 1 - p N = ∑ j ∈ Finset.range (2 * (N + 1)), e j) ∧
      (∀ N, H 0 * p N = 0) ∧
      (∀ n N, H (n + 1) * p N = if N ≤ n then H (n + 1) else 0) ∧
      (∀ n i, e n * a n i = a n i ∧ a n i * H (n + 1) = a n i ∧
        H (n + 1) * d n i = d n i ∧ d n i * e n = d n i) ∧
      (∀ n i j, d n i * a n j = if i = j then H (n + 1) else 0) := by
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  obtain ⟨e, he_orth, he_rank⟩ :=
    SimpleRegularRank.exists_orthogonal_seq hsim hreg hinj hdf hnotArt
      (fun n => (1 / 2 : ℝ) ^ (n + 1)) (fun _ => by positivity) (fun n => by
        rw [sum_dyadic_pow]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity])
  let H (n : ℕ) : R := e (2 * n) + e (2 * n + 1)
  have hH_orth : OrthogonalIdempotents H := by
    refine ⟨fun n => (he_orth.idem _).add (he_orth.idem _) ?_, fun {i j} hij => ?_⟩
    · rw [he_orth.ortho (by omega), he_orth.ortho (by omega), add_zero]
    · dsimp only [H]
      rw [add_mul, mul_add, mul_add,
        he_orth.ortho (by omega), he_orth.ortho (by omega),
        he_orth.ortho (by omega), he_orth.ortho (by omega)]
      simp
  have he_rank' : ∀ n, N (e n) = (1 / 2 : ℝ) ^ (n + 1) := he_rank
  have hH_rank (n : ℕ) :
      N (H n) = (1 / 2 : ℝ) ^ (2 * n + 1) + (1 / 2 : ℝ) ^ (2 * n + 2) := by
    dsimp only [H]
    rw [N.add_of_orthogonal (he_orth.idem _) (he_orth.idem _)
      (he_orth.ortho (by omega)) (he_orth.ortho (by omega)), he_rank', he_rank']
  have he_tend : Tendsto (fun n => ∑ i ∈ Finset.range n, N (e i)) atTop (𝓝 1) := by
    simp_rw [he_rank', sum_dyadic_pow]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num))
  have hH_sum_rank (n : ℕ) :
      ∑ i ∈ Finset.range n, N (H i) = ∑ j ∈ Finset.range (2 * n), N (e j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hH_rank, he_rank', he_rank']
      ring
  have hH_tend : Tendsto (fun n => ∑ i ∈ Finset.range n, N (H i)) atTop (𝓝 1) := by
    simp_rw [hH_sum_rank]
    exact he_tend.comp (Filter.tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id)
  have he_ne (n : ℕ) : e n ≠ 0 := fun h0 => by
    have h := congrArg N h0
    rw [he_rank, N.map_zero] at h
    exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)).ne' h
  have hlegs (n : ℕ) :=
    exists_block_legs hsim hnotArt hreg hinj hdf (he_orth.idem n) (hH_orth.idem (n + 1))
      (2 ^ (n + 1)) (by rw [hH_rank, he_rank]; exact dyadic_pair_rank_bound n)
  choose a d hsupport hda using hlegs
  let p (K : ℕ) : R := 1 - ∑ j ∈ Finset.range (2 * (K + 1)), e j
  have he_mul_sum (k M : ℕ) :
      e k * (∑ j ∈ Finset.range M, e j) = if k < M then e k else 0 := by
    rw [Finset.mul_sum]
    by_cases hk : k < M
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · exact (he_orth.idem k).eq
      · intro j _ hjk; exact he_orth.ortho hjk.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun j hj => he_orth.ortho (by
        have := Finset.mem_range.mp hj; omega)
  refine ⟨e, H, p, a, d, he_orth, hH_orth, he_ne,
    fun _ hz => SimpleRegularRank.eq_zero_of_orthogonal_mul_left hsim hreg hinj hdf he_orth
      he_tend hz,
    fun _ hz => SimpleRegularRank.eq_zero_of_orthogonal_mul_left hsim hreg hinj hdf hH_orth
      hH_tend hz,
    fun _ => rfl, ?_, fun K => by dsimp [p]; abel, ?_, ?_, hsupport, hda⟩
  · intro n
    dsimp only [H]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk, mul_add, add_mul, (he_orth.idem _).eq, he_orth.ortho (by omega),
        he_orth.ortho (by omega), add_zero]
      exact ⟨rfl, rfl⟩
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk, mul_add, add_mul, (he_orth.idem _).eq, he_orth.ortho (by omega),
        he_orth.ortho (by omega), zero_add]
      exact ⟨rfl, rfl⟩
  · intro K
    dsimp only [H, p]
    rw [mul_sub, mul_one, add_mul, he_mul_sum, he_mul_sum,
      ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
  · intro n K
    dsimp only [H, p]
    rw [mul_sub, mul_one, add_mul, he_mul_sum, he_mul_sum]
    by_cases hKn : K ≤ n
    · rw [ite_eq_left hKn, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero]
    · rw [ite_eq_right hKn, ite_eq_left (by omega), ite_eq_left (by omega), sub_self]

private theorem lift_lt_two_power_bool {R : Type u} (hcard : #R < 2 ^ 𝔠) :
    Cardinal.lift.{0} #R < 2 ^ Cardinal.lift.{u} #(ℕ → Bool) := by
  have h1 : Cardinal.lift.{0} #R = #R := Cardinal.lift_uzero _
  have h2 : Cardinal.lift.{u} #(ℕ → Bool) = 𝔠 := by
    simp [Cardinal.two_power_aleph0]
  rw [h1, h2]
  exact hcard

/-- Small-cardinal refutation of left Max (`#R < 2 ^ 𝔠`). -/
private theorem not_P_148_left_of_card_lt
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) (hcard : #R < 2 ^ 𝔠) :
    ¬ P_148.left R := by
  classical
  let _ : IsSimpleRing R := hsim
  let _ : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
  obtain ⟨e, H, p, a, d, he_orth, hH_orth, he_ne, he_uniq, hH_uniq, hH_eq, he_cov, hp_eq,
    hH0, hHtail, hsupp, hda⟩ := exists_dyadic_data hsim hnotArt hreg hinj hdf
  let B : MaxRingIND.BlockFrame R (Subring.center R) :=
    { e := e
      H := H
      w := fun n => 2 ^ (n + 1)
      p := p
      σ := (Subring.center R).subtype
      a := a
      d := d
      eOrth := he_orth
      HOrth := hH_orth
      eNonzero := he_ne
      eUnique := he_uniq
      HUnique := hH_uniq
      eCovered := fun n => ⟨n / 2, (he_cov n).1⟩
      Hmem := fun n => by
        rw [hH_eq n]
        exact add_mem (SelfInjOrth.self_mem_orthSpan _) (SelfInjOrth.self_mem_orthSpan _)
      tailMem := fun K => by
        rw [hp_eq K]
        exact Submodule.sum_mem _ fun j _ => SelfInjOrth.self_mem_orthSpan j
      H₀tail := hH0
      Htail := hHtail
      aLeft := fun n i => (hsupp n i).1
      aRight := fun n i => (hsupp n i).2.1
      dLeft := fun n i => (hsupp n i).2.2.1
      dRight := fun n i => (hsupp n i).2.2.2
      da := hda
      aComm := fun n i c => (Subring.mem_center_iff.mp c.property (a n i)).symm
      dComm := fun n i c => (Subring.mem_center_iff.mp c.property (d n i)).symm
      HComm := fun n c => (Subring.mem_center_iff.mp c.property (H n)).symm }
  obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := Subring.center R)
  exact B.not_P_148_left_of_lt_power hinj (lift_lt_two_power_bool hcard) c hc

/-- Small-cardinal refutation of right Max (`#R < 2 ^ 𝔠`), using only left self-injectivity of `R`. -/
private theorem not_P_148_right_of_card_lt
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) (hcard : #R < 2 ^ 𝔠) :
    ¬ P_148.right R := by
  classical
  let _ : IsSimpleRing R := hsim
  let _ : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
  obtain ⟨e, H, p, a, d, he_orth, hH_orth, he_ne, he_uniq, hH_uniq, hH_eq, he_cov, hp_eq,
    hH0, hHtail, hsupp, hda⟩ := exists_dyadic_data hsim hnotArt hreg hinj hdf
  obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := Subring.center R)
  let σ : Subring.center R →+* R := (Subring.center R).subtype
  have hcomm (z : Subring.center R) (r : R) : σ z * r = r * σ z :=
    (Subring.mem_center_iff.mp z.property r).symm
  let eOp : ℕ → Rᵐᵒᵖ := fun n => MulOpposite.op (e n)
  have heOp_orth : OrthogonalIdempotents eOp :=
    ⟨fun n => isIdempotentElem_op (he_orth.idem n), fun {i j} hij =>
      MulOpposite.unop_injective (by simpa [eOp] using he_orth.ortho hij.symm)⟩
  let T : Ideal Rᵐᵒᵖ := SelfInjOrth.orthSpan eOp
  have hT_one : (1 : Rᵐᵒᵖ) ∉ T := by
    intro h1
    have hfin := SelfInjOrth.finite_support_mul heOp_orth h1
    have hall : {n : ℕ | 1 * eOp n ≠ 0} = Set.univ := Set.eq_univ_of_forall fun n => by
      change 1 * eOp n ≠ 0
      rw [one_mul]
      intro h0
      exact he_ne n (congrArg MulOpposite.unop h0)
    rw [hall] at hfin
    exact Set.infinite_univ hfin
  have hmem_of_e_mul (k : ℕ) (r : R) : MulOpposite.op (e k * r) ∈ T := by
    have : MulOpposite.op (e k * r) = MulOpposite.op r * eOp k := rfl
    rw [this]
    exact Ideal.mul_mem_left T _ (SelfInjOrth.self_mem_orthSpan k)
  let col (x : ℕ → Bool) (n : ℕ) : R := ∑ i, a n i * σ (c x n i)
  have hcol_left (x : ℕ → Bool) (n : ℕ) : e n * col x n = col x n := by
    simp only [col, Finset.mul_sum, ← mul_assoc, fun i => (hsupp n i).1]
  have hcol_right (x : ℕ → Bool) (n : ℕ) : col x n * H (n + 1) = col x n := by
    simp only [col, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc, hcomm, ← mul_assoc, (hsupp n i).2.1]
  have hv_ex (x : ℕ → Bool) : ∃ v : R, ∀ n, e n * v = col x n := by
    simpa only [hcol_left x] using SelfInjOrth.exists_interpolate hinj he_orth (col x)
  choose v hv using hv_ex
  have hv_H0 (x : ℕ → Bool) : v x * H 0 = 0 := by
    apply he_uniq
    intro n
    rw [← mul_assoc, hv x n, ← hcol_right x n, mul_assoc, hH_orth.ortho (Nat.succ_ne_zero n),
      mul_zero]
  have hv_Hsucc (x : ℕ → Bool) (m : ℕ) : v x * H (m + 1) = col x m := by
    apply sub_eq_zero.mp
    apply he_uniq
    intro n
    rw [mul_sub, ← mul_assoc, hv x n]
    by_cases hnm : n = m
    · subst hnm; rw [hcol_right, hcol_left, sub_self]
    · rw [← hcol_right x n, mul_assoc, hH_orth.ortho (Nat.succ_injective.ne hnm), mul_zero,
        ← hcol_left x m, ← mul_assoc, he_orth.ortho hnm, zero_mul, sub_self]
  have hcard_op : Cardinal.lift.{0} #Rᵐᵒᵖ < 2 ^ Cardinal.lift.{u} #(ℕ → Bool) := by
    have heq : #Rᵐᵒᵖ = #R := Cardinal.mk_congr (MulOpposite.opEquiv : R ≃ Rᵐᵒᵖ).symm
    rw [heq]
    exact lift_lt_two_power_bool hcard
  change ¬ P_148.left Rᵐᵒᵖ
  refine MaxRingIND.not_P_148_left_of_exact_extraction_of_lt_power hcard_op T hT_one
    (fun x => MulOpposite.op (v x)) ?_ ?_
  · intro x
    refine MaxRingIND.orthSpan_mul_mem fun j => ?_
    change MulOpposite.op (v x * e j) ∈ T
    rw [← (he_cov j).2, ← mul_assoc]
    cases hdiv : j / 2 with
    | zero =>
      rw [hv_H0 x, zero_mul]
      exact T.zero_mem
    | succ m =>
      rw [hv_Hsucc x m, ← hcol_left x m, mul_assoc]
      exact hmem_of_e_mul m _
  · intro s l hl
    obtain ⟨K, hK⟩ := hc s l hl
    let coeff (n : ℕ) : Fin (2 ^ (n + 1)) → Subring.center R :=
      if hn : K ≤ n then (hK n hn).choose else 0
    let row (j : ℕ) : R := j.casesOn 0 (fun n => ∑ i, σ (coeff n i) * d n i)
    have hrow_left (j : ℕ) : H j * row j = row j := by
      cases j with
      | zero => simp [row]
      | succ n =>
        simp only [row, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← mul_assoc, ← hcomm, mul_assoc, (hsupp n i).2.2.1]
    have hrow_right (n : ℕ) : row (n + 1) * e n = row (n + 1) := by
      simp only [row, Finset.sum_mul, mul_assoc, fun i => (hsupp n i).2.2.2]
    obtain ⟨y, hy⟩ := SelfInjOrth.exists_interpolate hinj hH_orth row
    simp only [hrow_left] at hy
    have hy_e (m : ℕ) : y * e m = row (m + 1) := by
      apply sub_eq_zero.mp
      apply hH_uniq
      intro k
      rw [mul_sub, ← mul_assoc, hy k]
      cases k with
      | zero =>
        rw [show row 0 = 0 from rfl, zero_mul, ← hrow_left (m + 1), ← mul_assoc,
          hH_orth.ortho (Nat.succ_ne_zero m).symm, zero_mul, sub_self]
      | succ r =>
        by_cases hrm : r = m
        · subst hrm; rw [hrow_right, hrow_left, sub_self]
        · rw [← hrow_right r, mul_assoc, he_orth.ortho hrm, mul_zero, ← hrow_left (m + 1),
            ← mul_assoc, hH_orth.ortho (Nat.succ_injective.ne hrm), zero_mul, sub_self]
    refine ⟨MulOpposite.op y, MaxRingIND.orthSpan_mul_mem fun m => ?_, fun x hx => ?_⟩
    · change MulOpposite.op (y * e m) ∈ T
      rw [hy_e m, ← hrow_left (m + 1), hH_eq (m + 1), add_mul]
      exact T.add_mem (hmem_of_e_mul _ _) (hmem_of_e_mul _ _)
    · have hprod : y * v x = if x = l then p K else 0 := by
        apply sub_eq_zero.mp
        apply hH_uniq
        intro j
        rw [mul_sub, ← mul_assoc, hy j]
        cases j with
        | zero => simp [row, mul_ite, hH0]
        | succ n =>
          rw [← hrow_right n, mul_assoc, hv x n]
          have hmul : row (n + 1) * col x n =
              σ (∑ i, c x n i * coeff n i) * H (n + 1) := by
            simp only [row, col, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · rw [show σ (coeff n i) * d n i * (a n i * σ (c x n i)) =
                  σ (coeff n i) * (d n i * a n i) * σ (c x n i) by noncomm_ring,
                hda n i i, ite_eq_left rfl, mul_assoc, ← hcomm (c x n i) (H (n + 1)),
                ← mul_assoc, ← map_mul, mul_comm (coeff n i)]
            · intro k _ hki
              rw [show σ (coeff n i) * d n i * (a n k * σ (c x n k)) =
                  σ (coeff n i) * (d n i * a n k) * σ (c x n k) by noncomm_ring,
                hda n i k, ite_eq_right hki.symm, mul_zero, zero_mul]
            · simp
          rw [hmul]
          by_cases hn : K ≤ n
          · have hcoeff := (hK n hn).choose_spec x hx
            rw [show (∑ i, c x n i * coeff n i) = if x = l then 1 else 0 from by
              simpa [coeff, hn] using hcoeff]
            simp [mul_ite, hHtail n K, hn, apply_ite σ]
          · simp [coeff, hn, hHtail n K, mul_ite]
      have hop_eq : MulOpposite.op (v x) * MulOpposite.op y - (if x = l then 1 else 0) =
          MulOpposite.op (y * v x - (if x = l then 1 else 0)) := by
        by_cases hxl : x = l <;> simp [hxl]
      rw [hop_eq, hprod]
      by_cases hxl : x = l
      · simp only [hxl, ite_true]
        have hneg : MulOpposite.op (p K - 1) = -MulOpposite.op (1 - p K) := by
          rw [← MulOpposite.op_neg, neg_sub]
        rw [hneg]
        refine T.neg_mem ?_
        rw [hp_eq K]
        have hsum_op : MulOpposite.op (∑ j ∈ Finset.range (2 * (K + 1)), e j) =
            ∑ j ∈ Finset.range (2 * (K + 1)), eOp j :=
          map_sum (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) _ _
        rw [hsum_op]
        exact Submodule.sum_mem _ fun j _ => SelfInjOrth.self_mem_orthSpan j
      · simp [hxl]

end SmallCardinal

/-! ## Section 3: Polynomial schedule and rapid-error quotients -/

section PolynomialSchedule

/-- A sequence is rapid if it vanishes after multiplication by any fixed power. -/
def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ p * f n) atTop (𝓝 0)

private theorem rapid_zero : Rapid (fun _ => 0) := fun _ => by
  simpa only [mul_zero] using tendsto_const_nhds

private theorem rapid_of_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) (hg : Rapid g) : Rapid f := fun p => by
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hf n)) ?_ (hg p)
  filter_upwards [hfg] with n hn
  exact mul_le_mul_of_nonneg_left hn (by positivity)

private theorem rapid_add {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) :
    Rapid (fun n => f n + g n) := fun p => by
  simpa only [← mul_add, add_zero] using (hf p).add (hg p)

private theorem sum_inv_succ_mul (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

private theorem group_mono : StrictMono (fun n : ℕ => n ^ 6) :=
  fun _ _ hab => Nat.pow_lt_pow_left hab (by decide)

private def groupIndex (j : ℕ) : ℕ := Nat.findGreatest (fun n => n ^ 6 ≤ j) j

private theorem groupIndex_le (j : ℕ) : groupIndex j ^ 6 ≤ j :=
  Nat.findGreatest_spec (P := fun n => n ^ 6 ≤ j) (Nat.zero_le j) (by simp)

private theorem groupIndex_lt (j : ℕ) : j < (groupIndex j + 1) ^ 6 := by
  by_contra! h
  by_cases hj : groupIndex j + 1 ≤ j
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (groupIndex j)) hj h
  · exact hj ((Nat.le_pow (by decide : 0 < 6)).trans h)

private theorem groupIndex_tendsto : Tendsto groupIndex atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop ((k + 1) ^ 6)] with j hj
  by_contra! hk
  exact ((groupIndex_lt j).trans_le (group_mono.monotone (by omega))).not_ge hj

private theorem e_recip_le (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [hn']

private theorem rapid_groupIndex {f : ℕ → ℝ} (hf : Rapid f) (hf₀ : ∀ n, 0 ≤ f n) :
    Rapid (fun j => f (groupIndex j)) := fun p => by
  have ht := ((hf (6 * p)).comp groupIndex_tendsto).const_mul ((64 : ℝ) ^ p)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (by positivity) (hf₀ _)) ?_ ht
  filter_upwards [groupIndex_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with j hj
  let n := groupIndex j
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hj
  have hj' : (j : ℝ) ≤ ((n : ℝ) + 1) ^ 6 := by exact_mod_cast (groupIndex_lt j).le
  have hj'' : (j : ℝ) ≤ 64 * (n : ℝ) ^ 6 := hj'.trans (by
    calc
      ((n : ℝ) + 1) ^ 6 ≤ (2 * (n : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 64 * (n : ℝ) ^ 6 := by ring)
  change (j : ℝ) ^ p * f n ≤ (64 : ℝ) ^ p * ((n : ℝ) ^ (6 * p) * f n)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj'' p) (hf₀ n)
  refine he.trans_eq ?_
  rw [mul_pow, pow_mul]
  ring

private theorem width_rank_arith (n : ℕ) (hn : 378 ≤ n) :
    (n : ℝ) ^ 4 * (1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1)) ≤
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hn' : 378 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hgrow (k : ℕ) : x ^ k ≤ x ^ (k + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hx
  have h1 := hgrow 0; have h2 := hgrow 1; have h3 := hgrow 2
  have h4 := hgrow 3; have h5 := hgrow 4
  norm_num at h1 h2 h3 h4 h5
  have hdiff : (x + 1) ^ 6 - x ^ 6 ≤ 63 * x ^ 5 := by nlinarith only [h1, h2, h3, h4, h5]
  have hden : x ^ 12 ≤ (x ^ 6 + 1) * ((x + 1) ^ 6 + 1) := by
    rw [show (12 : ℕ) = 6 + 6 by decide, pow_add]
    exact mul_le_mul (by linarith)
      (by linarith [pow_le_pow_left₀ (by positivity : 0 ≤ x) (by linarith : x ≤ x + 1) 6])
      (by positivity) (by positivity)
  have hupper : 1 / (x ^ 6 + 1) - 1 / ((x + 1) ^ 6 + 1) ≤ 63 / x ^ 7 := by
    have ha : (0 : ℝ) < x ^ 6 + 1 := by positivity
    have hb : (0 : ℝ) < (x + 1) ^ 6 + 1 := by positivity
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, add_sub_add_right_eq_sub]
    calc
      _ ≤ (63 * x ^ 5) / ((x ^ 6 + 1) * ((x + 1) ^ 6 + 1)) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ (63 * x ^ 5) / x ^ 12 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 63 / x ^ 7 := by field_simp
  calc
    x ^ 4 * (1 / (x ^ 6 + 1) - 1 / ((x + 1) ^ 6 + 1))
        ≤ x ^ 4 * (63 / x ^ 7) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = 63 / x ^ 3 := by field_simp
    _ ≤ 1 / ((x + 1) * (x + 2)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hquad : (x + 1) * (x + 2) ≤ 6 * x ^ 2 := by nlinarith only [h1, h2]
      have hcube : 378 * x ^ 2 ≤ x ^ 3 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ x ^ 2)]
      nlinarith only [hquad, hcube]

/-- An orthogonal sequence of polynomial ranks `1 / ((n + 1)(n + 2))` together with its
sixth-power block sums. -/
structure PolySchedule {R : Type u} [Ring R] (N : PseudoRankFunction R) where
  e : ℕ → R
  e_orth : OrthogonalIdempotents e
  e_rank : ∀ n, N (e n) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

namespace PolySchedule

variable {R : Type u} [Ring R] {N : PseudoRankFunction R} (C : PolySchedule N)

/-- The `n`-th sixth-power block `∑_{j ∈ [n⁶, (n+1)⁶)} e j`. -/
noncomputable def h (n : ℕ) : R := ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), C.e j

theorem e_rank_pos (n : ℕ) : 0 < N (C.e n) := by
  rw [C.e_rank]; positivity

theorem sum_e_rank (n : ℕ) :
    ∑ i ∈ Finset.range n, N (C.e i) = 1 - 1 / ((n : ℝ) + 1) := by
  simp_rw [C.e_rank]
  exact sum_inv_succ_mul n

theorem e_rank_tendsto :
    Tendsto (fun n => ∑ i ∈ Finset.range n, N (C.e i)) atTop (𝓝 1) := by
  simp_rw [C.sum_e_rank]
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp [Nat.cast_add]
  simpa only [one_div, sub_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h1)

theorem h_orth : OrthogonalIdempotents C.h := by
  refine ⟨fun n => (N.rank_sum_orthogonal _ C.e (fun i _ => C.e_orth.idem i)
      (fun _ _ _ _ hij => C.e_orth.ortho hij)).1, fun {i j} hij => ?_⟩
  dsimp only [h]
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun b hb => C.e_orth.ortho fun hab => ?_
  subst hab
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h1 := (Finset.mem_Ico.mp ha).2
    have h2 := (Finset.mem_Ico.mp hb).1
    have h3 : (i + 1) ^ 6 ≤ j ^ 6 := group_mono.monotone hlt
    omega
  · have h1 := (Finset.mem_Ico.mp hb).2
    have h2 := (Finset.mem_Ico.mp ha).1
    have h3 : (j + 1) ^ 6 ≤ i ^ 6 := group_mono.monotone hlt
    omega

theorem h_rank_eq_sum_e (n : ℕ) :
    N (C.h n) = ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), N (C.e j) :=
  (N.rank_sum_orthogonal _ C.e (fun i _ => C.e_orth.idem i)
    (fun _ _ _ _ hij => C.e_orth.ortho hij)).2

theorem h_rank (n : ℕ) :
    N (C.h n) = 1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1) := by
  rw [C.h_rank_eq_sum_e,
    Finset.sum_Ico_eq_sub _ (group_mono.monotone (Nat.le_succ n)),
    C.sum_e_rank, C.sum_e_rank]
  push_cast
  ring

theorem h_rank_pos (n : ℕ) : 0 < N (C.h n) := by
  rw [C.h_rank, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (pow_lt_pow_left₀ (by linarith : (n : ℝ) < (n : ℝ) + 1)
      (by positivity) (by decide : 6 ≠ 0)) 1)

theorem sum_h_rank (n : ℕ) :
    ∑ i ∈ Finset.range n, N (C.h i) = ∑ j ∈ Finset.range (n ^ 6), N (C.e j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, C.h_rank_eq_sum_e,
      Finset.sum_range_add_sum_Ico _ (group_mono.monotone (Nat.le_succ n))]

theorem h_rank_tendsto :
    Tendsto (fun n => ∑ i ∈ Finset.range n, N (C.h i)) atTop (𝓝 1) := by
  simp_rw [C.sum_h_rank]
  exact C.e_rank_tendsto.comp group_mono.tendsto_atTop

theorem e_mul_h {j n : ℕ} (hj : n ^ 6 ≤ j) (hj' : j < (n + 1) ^ 6) :
    C.e j * C.h n = C.e j := by
  dsimp only [h]
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · exact (C.e_orth.idem j).eq
  · intro k _ hkj; exact C.e_orth.ortho hkj.symm
  · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj, hj'⟩) hnot

theorem h_mul_e {j n : ℕ} (hj : n ^ 6 ≤ j) (hj' : j < (n + 1) ^ 6) :
    C.h n * C.e j = C.e j := by
  dsimp only [h]
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · exact (C.e_orth.idem j).eq
  · intro k _ hkj; exact C.e_orth.ortho hkj
  · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj, hj'⟩) hnot

theorem rapid_div_e_rank {f : ℕ → ℝ} (hf : Rapid f) (hf₀ : ∀ n, 0 ≤ f n) :
    Rapid (fun n => f n / N (C.e n)) := fun p => by
  have ht := (hf (p + 2)).const_mul 6
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (div_nonneg (hf₀ n) (C.e_rank_pos n).le)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [C.e_rank, div_div_eq_mul_div, div_one]
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (e_recip_le n hn) (hf₀ n)) (by positivity : 0 ≤ (n : ℝ) ^ p)
  refine hle.trans_eq ?_
  rw [pow_add]
  ring

/-- Right-side rapid ideal (a left ideal of `Rᵐᵒᵖ`). -/
def rapidRightIdeal : Ideal Rᵐᵒᵖ where
  carrier := {z | Rapid (fun n => N (C.e n * z.unop))}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, MulOpposite.unop_zero, mul_zero, N.map_zero] using rapid_zero
  add_mem' {x y} hx hy := by
    change Rapid (fun n => N (C.e n * (x.unop + y.unop)))
    exact rapid_of_le (fun _ => N.nonneg _)
      (Eventually.of_forall fun n => by rw [mul_add]; exact N.add_le _ _) (rapid_add hx hy)
  smul_mem' a x hx := by
    change Rapid (fun n => N (C.e n * (x.unop * a.unop)))
    exact rapid_of_le (fun _ => N.nonneg _)
      (Eventually.of_forall fun n => by rw [← mul_assoc]; exact N.mul_le_left _ _) hx

/-- Left-side rapid ideal (a left ideal of `R`). -/
def rapidLeftIdeal : Ideal R where
  carrier := {z | Rapid (fun n => N (z * C.e n))}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, zero_mul, N.map_zero] using rapid_zero
  add_mem' {x y} hx hy := by
    change Rapid (fun n => N ((x + y) * C.e n))
    exact rapid_of_le (fun _ => N.nonneg _)
      (Eventually.of_forall fun n => by rw [add_mul]; exact N.add_le _ _) (rapid_add hx hy)
  smul_mem' a x hx := by
    change Rapid (fun n => N ((a * x) * C.e n))
    exact rapid_of_le (fun _ => N.nonneg _)
      (Eventually.of_forall fun n => by rw [mul_assoc]; exact N.mul_le_right _ _) hx

theorem one_notMem_rapidRightIdeal : (1 : Rᵐᵒᵖ) ∉ C.rapidRightIdeal := by
  intro h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * N (C.e n)) atTop (𝓝 0) := by
    simpa only [MulOpposite.unop_one, mul_one] using h 2
  obtain ⟨n, hn₁, hn₂⟩ := (show ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (n : ℝ) ^ 2 * N (C.e n) < 1 / 6 from
    (eventually_ge_atTop 1).and ((tendsto_order.1 ht).2 _ (by norm_num))).exists
  have hle : (1 : ℝ) / 6 ≤ (n : ℝ) ^ 2 * N (C.e n) := by
    rw [C.e_rank, mul_one_div]
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    rw [one_mul, mul_comm ((n : ℝ) ^ 2)]
    exact e_recip_le n hn₁
  exact hn₂.not_ge hle

theorem one_notMem_rapidLeftIdeal : (1 : R) ∉ C.rapidLeftIdeal := by
  intro h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * N (C.e n)) atTop (𝓝 0) := by
    simpa only [one_mul] using h 2
  obtain ⟨n, hn₁, hn₂⟩ := (show ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (n : ℝ) ^ 2 * N (C.e n) < 1 / 6 from
    (eventually_ge_atTop 1).and ((tendsto_order.1 ht).2 _ (by norm_num))).exists
  have hle : (1 : ℝ) / 6 ≤ (n : ℝ) ^ 2 * N (C.e n) := by
    rw [C.e_rank, mul_one_div]
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    rw [one_mul, mul_comm ((n : ℝ) ^ 2)]
    exact e_recip_le n hn₁
  exact hn₂.not_ge hle

theorem rapid_sum_Ico_of_rapid (C : PolySchedule N) {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n)
    (hg : Rapid g) :
    Rapid (fun n => ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), g j) := by
  have hrel := C.rapid_div_e_rank hg hg₀
  intro p
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg₀ _)),
    fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 (hrel p)).2 _ (half_pos hb))
  filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
  have hkn : k ≤ n := (le_max_right _ _).trans hn
  calc
    (n : ℝ) ^ p * ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), g j
        ≤ (b / 2) * ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), N (C.e j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hnj := (Nat.le_pow (by decide : 0 < 6)).trans (Finset.mem_Ico.1 hj).1
      have hbound := le_of_lt (hk j (hkn.trans hnj))
      rw [← mul_div_assoc, div_le_iff₀ (C.e_rank_pos j)] at hbound
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnj) _) (hg₀ j)).trans hbound
    _ = (b / 2) * N (C.h n) := by rw [C.h_rank_eq_sum_e]
    _ ≤ b / 2 := mul_le_of_le_one_right (half_pos hb).le (N.le_one _)
    _ < b := half_lt_self hb

/-- Rapid right-block extraction refutes `P_148.right R`. -/
theorem not_P_148_right_of_rapid_blocks [DecidableEq R] (hinj : Module.Injective R R)
    (V : R → ℕ → R) (hVl : ∀ x n, C.e n * V x n = V x n)
    (hVr : ∀ x n, V x n * C.h n = V x n)
    (hY : ∀ (s : Finset R) (l : R), l ∈ s → ∃ Y : ℕ → R,
      (∀ n, C.h n * Y n = Y n) ∧ (∀ n, Y n * C.e n = Y n) ∧
      ∀ x ∈ s, Rapid (fun n => N (Y n * V x n - (if x = l then C.h n else 0)) / N (C.h n))) :
    ¬ P_148.right R := by
  classical
  have hv (x : R) : ∃ v : R, ∀ n, C.e n * v = V x n := by
    simpa only [hVl] using SelfInjOrth.exists_interpolate hinj C.e_orth (V x)
  choose v hv using hv
  change ¬ P_148.left Rᵐᵒᵖ
  have hcard : #Rᵐᵒᵖ ≤ #R :=
    (mk_congr (MulOpposite.opEquiv : R ≃ Rᵐᵒᵖ).symm).le
  refine MaxRingIND.not_P_148_left_of_exact_extraction
    (ι := R) (by simpa only [lift_id] using hcard) C.rapidRightIdeal
    C.one_notMem_rapidRightIdeal (fun x => MulOpposite.op (v x)) ?_ ?_
  · intro x z hz
    change Rapid (fun n => N (C.e n * (v x * z.unop)))
    refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun n => ?_)
      (C.rapid_sum_Ico_of_rapid (fun _ => N.nonneg _) hz)
    calc
      N (C.e n * (v x * z.unop)) = N ((V x n * C.h n) * z.unop) := by
        rw [← mul_assoc, hv x n, hVr x n]
      _ ≤ N (C.h n * z.unop) := by rw [mul_assoc]; exact N.mul_le_right _ _
      _ ≤ ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), N (C.e j * z.unop) := by
        dsimp only [h]; rw [Finset.sum_mul]; exact N.rank_sum_le _ _
  · intro s l hl
    obtain ⟨Y, hYl, hYr, hD⟩ := hY s l hl
    obtain ⟨y, hy⟩ := SelfInjOrth.exists_interpolate hinj C.h_orth Y
    simp only [hYl] at hy
    refine ⟨MulOpposite.op y, ?_, ?_⟩
    · intro z hz
      change Rapid (fun j => N (C.e j * (y * z.unop)))
      refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun j => ?_)
        (rapid_groupIndex hz (fun _ => N.nonneg _))
      let n := groupIndex j
      have h1 : C.e j * (y * z.unop) = C.e j * (Y n * (C.e n * z.unop)) := by
        calc
          C.e j * (y * z.unop) = (C.e j * C.h n) * (y * z.unop) := by
            rw [C.e_mul_h (groupIndex_le j) (groupIndex_lt j)]
          _ = C.e j * ((C.h n * y) * z.unop) := by noncomm_ring
          _ = C.e j * ((Y n * C.e n) * z.unop) := by rw [hy n, hYr n]
          _ = C.e j * (Y n * (C.e n * z.unop)) := by noncomm_ring
      rw [h1]
      exact (N.mul_le_right _ _).trans (N.mul_le_right _ _)
    · intro x hx
      let g (n : ℕ) := N (Y n * V x n - (if x = l then C.h n else 0))
      have hD' : Rapid g :=
        rapid_of_le (fun _ => N.nonneg _)
          (Eventually.of_forall fun n => le_div_self (N.nonneg _) (C.h_rank_pos n) (N.le_one _))
          (hD x hx)
      have hproj (n : ℕ) :
          C.h n * (y * v x - (if x = l then 1 else 0)) =
            Y n * V x n - (if x = l then C.h n else 0) := by
        have hp : C.h n * (y * v x) = Y n * V x n := by
          calc
            C.h n * (y * v x) = (C.h n * y) * v x := by rw [← mul_assoc]
            _ = (Y n * C.e n) * v x := by rw [hy n, hYr n]
            _ = Y n * V x n := by rw [mul_assoc, hv x n]
        rw [mul_sub, hp]
        simp only [mul_ite, mul_one, mul_zero]
      have hterm : Rapid (fun j => N (C.e j * (y * v x - (if x = l then 1 else 0)))) := by
        refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun j => ?_)
          (rapid_groupIndex hD' (fun _ => N.nonneg _))
        let n := groupIndex j
        calc
          N (C.e j * (y * v x - (if x = l then 1 else 0)))
              = N (C.e j * (C.h n * (y * v x - (if x = l then 1 else 0)))) := by
                rw [← mul_assoc, C.e_mul_h (groupIndex_le j) (groupIndex_lt j)]
          _ ≤ N (C.h n * (y * v x - (if x = l then 1 else 0))) := N.mul_le_right _ _
          _ = g n := congrArg N (hproj n)
      change Rapid (fun j => N (C.e j *
        MulOpposite.unop (MulOpposite.op (v x) * MulOpposite.op y - (if x = l then 1 else 0))))
      simpa only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
        apply_ite MulOpposite.unop, MulOpposite.unop_zero, MulOpposite.unop_one] using hterm

/-- Rapid left-block extraction refutes `P_148.left R`, using only left self-injectivity of `R`. -/
theorem not_P_148_left_of_rapid_blocks [DecidableEq R] (hinj : Module.Injective R R)
    (he_uniq : ∀ z : R, (∀ n, C.e n * z = 0) → z = 0)
    (hh_uniq : ∀ z : R, (∀ n, C.h n * z = 0) → z = 0)
    (V : R → ℕ → R) (hVl : ∀ x n, C.h n * V x n = V x n)
    (hVr : ∀ x n, V x n * C.e n = V x n)
    (hY : ∀ (s : Finset R) (l : R), l ∈ s → ∃ Y : ℕ → R,
      (∀ n, C.e n * Y n = Y n) ∧ (∀ n, Y n * C.h n = Y n) ∧
      ∀ x ∈ s, Rapid (fun n => N (V x n * Y n - (if x = l then C.h n else 0)) / N (C.h n))) :
    ¬ P_148.left R := by
  classical
  have hv (x : R) : ∃ v : R, (∀ n, C.h n * v = V x n) ∧ (∀ n, v * C.e n = V x n) := by
    refine MaxRingIND.exists_mul_blocks hinj C.h_orth hh_uniq (V x) (hVl x) id (hVr x)
      fun k n hkn => ?_
    rw [← hVr x k, mul_assoc, C.e_orth.ortho (show k ≠ n from hkn), mul_zero]
  choose v _ hvc using hv
  refine MaxRingIND.not_P_148_left_of_exact_extraction (ι := R) le_rfl C.rapidLeftIdeal
    C.one_notMem_rapidLeftIdeal v ?_ ?_
  · intro x z hz
    change Rapid (fun n => N ((z * v x) * C.e n))
    refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun n => ?_)
      (C.rapid_sum_Ico_of_rapid (fun _ => N.nonneg _) hz)
    calc
      N ((z * v x) * C.e n) = N (z * (C.h n * V x n)) := by
        rw [mul_assoc, hvc x n, hVl x n]
      _ ≤ N (z * C.h n) := by rw [← mul_assoc]; exact N.mul_le_left _ _
      _ ≤ ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), N (z * C.e j) := by
        dsimp only [h]; rw [Finset.mul_sum]; exact N.rank_sum_le _ _
  · intro s l hl
    obtain ⟨Y, hYl, hYr, hD⟩ := hY s l hl
    obtain ⟨y, _, hyc⟩ := MaxRingIND.exists_mul_blocks hinj C.e_orth he_uniq Y hYl id hYr
      fun k n hkn => by rw [← hYr k, mul_assoc, C.h_orth.ortho (show k ≠ n from hkn), mul_zero]
    have hyc' (n : ℕ) : y * C.h n = Y n := hyc n
    refine ⟨y, ?_, ?_⟩
    · intro z hz
      change Rapid (fun j => N ((z * y) * C.e j))
      refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun j => ?_)
        (rapid_groupIndex hz (fun _ => N.nonneg _))
      let n := groupIndex j
      have h1 : (z * y) * C.e j = (z * C.e n) * (Y n * C.e j) := by
        calc
          (z * y) * C.e j = (z * y) * (C.h n * C.e j) := by
            rw [C.h_mul_e (groupIndex_le j) (groupIndex_lt j)]
          _ = z * (y * C.h n) * C.e j := by noncomm_ring
          _ = z * (C.e n * Y n) * C.e j := by rw [hyc' n, hYl n]
          _ = (z * C.e n) * (Y n * C.e j) := by noncomm_ring
      rw [h1]
      exact N.mul_le_left _ _
    · intro x hx
      let g (n : ℕ) := N (V x n * Y n - (if x = l then C.h n else 0))
      have hD' : Rapid g :=
        rapid_of_le (fun _ => N.nonneg _)
          (Eventually.of_forall fun n => le_div_self (N.nonneg _) (C.h_rank_pos n) (N.le_one _))
          (hD x hx)
      have hproj (n : ℕ) :
          (v x * y - (if x = l then 1 else 0)) * C.h n =
            V x n * Y n - (if x = l then C.h n else 0) := by
        have hp : (v x * y) * C.h n = V x n * Y n := by
          calc
            (v x * y) * C.h n = v x * (y * C.h n) := by rw [mul_assoc]
            _ = v x * (C.e n * Y n) := by rw [hyc' n, hYl n]
            _ = (v x * C.e n) * Y n := by rw [← mul_assoc]
            _ = V x n * Y n := by rw [hvc x n]
        rw [sub_mul, hp]
        simp only [ite_mul, one_mul, zero_mul]
      change Rapid (fun j => N ((v x * y - (if x = l then 1 else 0)) * C.e j))
      refine rapid_of_le (fun _ => N.nonneg _) (Eventually.of_forall fun j => ?_)
        (rapid_groupIndex hD' (fun _ => N.nonneg _))
      let n := groupIndex j
      calc
        N ((v x * y - (if x = l then 1 else 0)) * C.e j)
            = N (((v x * y - (if x = l then 1 else 0)) * C.h n) * C.e j) := by
              rw [mul_assoc, C.h_mul_e (groupIndex_le j) (groupIndex_lt j)]
        _ ≤ N ((v x * y - (if x = l then 1 else 0)) * C.h n) := N.mul_le_left _ _
        _ = g n := congrArg N (hproj n)

end PolySchedule

end PolynomialSchedule

/-! ## Section 4: Characteristic-uniform rapid blocks at large cardinalities -/

section LargeCardinalBlocks

private def bundleWidth (n : ℕ) : ℕ := 64 * n
private noncomputable def cutBound (n : ℕ) : ℝ := 1 / (bundleWidth n : ℝ)
private noncomputable def contraction (n : ℕ) : ℝ := cutBound n / (bundleWidth n : ℝ)
private noncomputable def defectAllowance (n : ℕ) : ℝ := (bundleWidth n : ℝ) * Real.exp (-(n : ℝ))

private noncomputable def logPackingScale (n : ℕ) : ℝ :=
  1 / ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)

private theorem logPackingScale_pos (n : ℕ) : 0 < logPackingScale n := by
  unfold logPackingScale; positivity

private theorem logPackingScale_anti : Antitone logPackingScale := fun i j hij => by
  unfold logPackingScale
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hij 2)) 1

private theorem logPackingScale_tendsto : Tendsto logPackingScale atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨K, hK⟩ := exists_nat_ge b
    refine ⟨2 ^ K, fun n hn => hK.trans ?_⟩
    have hle : K ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))
    exact_mod_cast hle.trans (Nat.le_succ _)
  exact (tendsto_inv_atTop_zero.comp hlog).congr fun n => by
    simp [logPackingScale, one_div]

private theorem log_quad_le (n : ℕ) (hn : 4096 ≤ n) :
    (Nat.log 2 (n + 2) + 1) * (8 * Nat.log 2 (n + 2) + 19) ≤ n := by
  have hpow : ∀ L : ℕ, 12 ≤ L → (L + 1) * (8 * L + 19) + 2 ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih =>
      rw [pow_succ]
      nlinarith
  have hL : 12 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 12 ≤ n + 2)
  have hle : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h1 := (hpow _ hL).trans hle
  omega

private theorem h_rank_lower (n : ℕ) (hn : 1 ≤ n) :
    1 / (22 * (n : ℝ) ^ 7) ≤
      1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1) := by
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hdiff : 6 * x ^ 5 ≤ (x + 1) ^ 6 - x ^ 6 := by
    have h1 : (x + 1) ^ 6 - x ^ 6 - 6 * x ^ 5 =
        15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1 := by ring
    have h2 : 0 ≤ 15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1 := by positivity
    linarith
  have hden : (x ^ 6 + 1) * ((x + 1) ^ 6 + 1) ≤ 130 * x ^ 12 := by
    have h1 : 1 ≤ x ^ 6 := one_le_pow₀ hx
    have h2 : (x + 1) ^ 6 ≤ (2 * x) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h3 : x ^ 6 + 1 ≤ 2 * x ^ 6 := by linarith
    have h4 : (x + 1) ^ 6 + 1 ≤ 65 * x ^ 6 := by
      have : (2 * x) ^ 6 = 64 * x ^ 6 := by ring
      linarith
    calc
      (x ^ 6 + 1) * ((x + 1) ^ 6 + 1) ≤ (2 * x ^ 6) * (65 * x ^ 6) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = 130 * x ^ 12 := by ring
  have ha : (0 : ℝ) < x ^ 6 + 1 := by positivity
  have hb : (0 : ℝ) < (x + 1) ^ 6 + 1 := by positivity
  change 1 / (22 * x ^ 7) ≤ 1 / (x ^ 6 + 1) - 1 / ((x + 1) ^ 6 + 1)
  rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, add_sub_add_right_eq_sub]
  calc
    1 / (22 * x ^ 7) ≤ (6 * x ^ 5) / (130 * x ^ 12) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ x ^ 12 by positivity]
    _ ≤ (6 * x ^ 5) / ((x ^ 6 + 1) * ((x + 1) ^ 6 + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ ((x + 1) ^ 6 - x ^ 6) / ((x ^ 6 + 1) * ((x + 1) ^ 6 + 1)) :=
      div_le_div_of_nonneg_right hdiff (by positivity)

private theorem exists_height_bundles_generic
    {S : Type u} [Ring S] (hsimS : IsSimpleRing S) (hregS : IsVonNeumannRegular S)
    (M : PseudoRankFunction S) {h : S} (hh : IsIdempotentElem h)
    {n : ℕ} (hn : 4096 ≤ n)
    (hh_rank : M h = 1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1))
    (hmatUnits : ∀ {m : ℕ}, 0 < m → 1 / (m : ℝ) ≤ M h →
      ∃ (g : S) (a b : Fin m → S),
        IsIdempotentElem g ∧ h * g = g ∧ g * h = g ∧ M g = 1 / (m : ℝ) ∧
        (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧ (∑ i, a i * b i = 1))
    (hbundle : ∀ (hpos : 0 < M h) (q : hh.Corner), IsIdempotentElem q →
      ∀ {s : ℕ}, 0 < s → 1 / (s : ℝ) ≤ (M.corner hh hpos) q →
        ∃ w d : Fin s → hh.Corner, (∀ i, q * w i = w i) ∧ ∑ i, d i * w i = 1)
    (E : Set S) (hEcard : ℵ₀ < #E)
    (hE : E.Pairwise (fun x y => logPackingScale n ≤ M (x - y))) :
    let B := hh.Corner
    let ι := (#E).ord.ToType
    ∃ U : ι → ℕ → Fin (bundleWidth n) → B, ∀ a i, ∃ A : Subring B,
      (∀ b k j, b < a ∨ (b = a ∧ k < i) → U b k j ∈ A) ∧
      (∀ X : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, X i j ∈ A) →
        ∃ V : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, V i j ∈ A) ∧ X * V * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin (bundleWidth n) → B, (∀ j, b j ∈ A) →
        ∃ j, contraction n * (M f.val - defectAllowance n * M h) ≤
          M (((U a i j - b j) * f).val) := by
  let B := hh.Corner
  let u := M h
  have hn1 : 1 ≤ n := by omega
  have hu_lower : 1 / (22 * (n : ℝ) ^ 7) ≤ u := by
    dsimp [u]; rw [hh_rank]; exact h_rank_lower n hn1
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hu_lower
  let ρ := M.corner hh hu
  let m := ⌈1 / u⌉₊
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : 1 / (m : ℝ) ≤ u := by
    refine (div_le_iff₀ hmR).mpr ?_
    have := (div_le_iff₀ hu).mp (Nat.le_ceil (1 / u))
    rwa [mul_comm] at this
  have hm2 : (m : ℝ) * u ≤ 2 := by
    have hu1 : u ≤ 1 := M.le_one h
    have hlt : (m : ℝ) < 1 / u + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hlt hu
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hmul
    linarith
  have hm_ub : m ≤ 22 * n ^ 7 := by
    refine Nat.ceil_le.mpr ?_
    have hinv : 1 / u ≤ 22 * (n : ℝ) ^ 7 := by
      rw [div_le_iff₀ hu]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 22 * (n : ℝ) ^ 7)).mp hu_lower
      linarith
    exact_mod_cast hinv
  obtain ⟨g, a, b, hg, hhg, hgh, hMg, hag, hgb, hunit⟩ := hmatUnits hm0 hm1
  obtain ⟨k, Q, hk1, hk_le, hQc, hQsep⟩ :=
    CornerPacking.exists_corner_packing_any_char hsimS hregS M hh hg hhg hgh hu hm0 hMg a b hag hgb
      hunit E (logPackingScale_pos n) hE hEcard.le
  let L := Nat.log 2 (n + 2)
  have hquad : (L + 1) * (8 * L + 19) ≤ n := log_quad_le n hn
  have hL1_le_n : L + 1 ≤ n := by
    have : 1 ≤ 8 * L + 19 := by omega
    exact le_trans (Nat.le_mul_of_pos_right _ this) hquad
  have hceil_eq : ⌈4 * (m : ℝ) / logPackingScale n⌉₊ = 4 * m * (L + 1) := by
    have hval : 4 * (m : ℝ) / logPackingScale n = ((4 * m * (L + 1) : ℕ) : ℝ) := by
      unfold logPackingScale
      dsimp [L]
      push_cast
      rw [div_div_eq_mul_div, div_one]
    rw [hval, Nat.ceil_natCast]
  have hk_ub : k ≤ 8 * L + 19 := by
    rw [hceil_eq] at hk_le
    have hlt_pow : 4 * m * (L + 1) + 2 < 2 ^ (8 * L + 15) := by
      have hn_lt : n < 2 ^ (L + 1) :=
        lt_trans (by omega : n < n + 2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2))
      have hpow8 : n ^ 8 < (2 ^ (L + 1)) ^ 8 := Nat.pow_lt_pow_left hn_lt (by decide)
      have hpow_eq : 2 ^ 7 * (2 ^ (L + 1)) ^ 8 = 2 ^ (8 * L + 15) := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      have h1 : 4 * m * (L + 1) ≤ 88 * n ^ 8 := by
        calc
          4 * m * (L + 1) ≤ 4 * (22 * n ^ 7) * n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_ub) hL1_le_n
          _ = 88 * n ^ 8 := by ring
      have h2 : 88 * n ^ 8 + 2 ≤ 2 ^ 7 * n ^ 8 := by
        have hn8 : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n (by omega)
        have : 2 ^ 7 = 128 := by decide
        omega
      calc
        4 * m * (L + 1) + 2 ≤ 88 * n ^ 8 + 2 := Nat.add_le_add_right h1 2
        _ ≤ 2 ^ 7 * n ^ 8 := h2
        _ < 2 ^ 7 * (2 ^ (L + 1)) ^ 8 := Nat.mul_lt_mul_of_pos_left hpow8 (by positivity)
        _ = 2 ^ (8 * L + 15) := hpow_eq
    have hlog_lt : Nat.log 2 (4 * m * (L + 1) + 2) < 8 * L + 15 :=
      Nat.log_lt_of_lt_pow (by omega) hlt_pow
    omega
  have hsep_scale : 4 * cutBound n ≤
      logPackingScale n / (8 * (k : ℝ)) * (1 / ((m : ℝ) * u)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hL1_pos : (0 : ℝ) < (L + 1 : ℕ) := by positivity
    have hmu_pos : (0 : ℝ) < (m : ℝ) * u := mul_pos hmR hu
    have hlhs : 4 * cutBound n = 1 / (16 * (n : ℝ)) := by
      unfold cutBound bundleWidth; push_cast; ring
    have hrhs : logPackingScale n / (8 * (k : ℝ)) * (1 / ((m : ℝ) * u)) =
        1 / (8 * ((L + 1 : ℕ) : ℝ) * (k : ℝ) * ((m : ℝ) * u)) := by
      unfold logPackingScale
      dsimp [L]
      field_simp
    rw [hlhs, hrhs]
    apply one_div_le_one_div_of_le (by positivity)
    have hkR : (k : ℝ) ≤ ((8 * L + 19 : ℕ) : ℝ) := by exact_mod_cast hk_ub
    have hquadR : ((L + 1 : ℕ) : ℝ) * ((8 * L + 19 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hquad
    calc
      8 * ((L + 1 : ℕ) : ℝ) * (k : ℝ) * ((m : ℝ) * u)
          ≤ 8 * ((L + 1 : ℕ) : ℝ) * ((8 * L + 19 : ℕ) : ℝ) * 2 := by
        refine mul_le_mul ?_ hm2 hmu_pos.le (by positivity)
        exact mul_le_mul_of_nonneg_left hkR (by positivity)
      _ = 16 * (((L + 1 : ℕ) : ℝ) * ((8 * L + 19 : ℕ) : ℝ)) := by ring
      _ ≤ 16 * (n : ℝ) := mul_le_mul_of_nonneg_left hquadR (by positivity)
  let P (S₀ : Set B) (U : Fin (bundleWidth n) → B) : Prop :=
    ∃ A : Subring B, S₀ ⊆ A ∧
      (∀ X : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, X i j ∈ A) →
        ∃ V : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, V i j ∈ A) ∧ X * V * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin (bundleWidth n) → B, (∀ j, b j ∈ A) →
        ∃ j, contraction n * (M f.val - defectAllowance n * u) ≤ M (((U j - b j) * f).val)
  have hex (S₀ : Set B) (hS₀ : max #S₀ ℵ₀ < #E) : ∃ U, P S₀ U := by
    have hc : 0 ≤ cutBound n := by unfold cutBound bundleWidth; positivity
    have hpos : 0 < bundleWidth n := by unfold bundleWidth; omega
    have hsep : Q.Pairwise (fun x y => 4 * cutBound n ≤ ρ (x - y)) :=
      fun x hx y hy hxy => hsep_scale.trans (hQsep hx hy hxy)
    obtain ⟨A, U, hSA, _, hmat, hU⟩ := ρ.exists_separated_bundle
      (Corner.isVonNeumannRegular hh hregS)
      S₀ Q (hQc.symm ▸ hS₀) hpos hc (Real.exp_pos (-(n : ℝ))) le_rfl hsep
      (fun q hq hr => hbundle hu q hq hpos hr)
    refine ⟨U, A, hSA, hmat _, fun f hf b hb => ?_⟩
    obtain ⟨j, hj⟩ := hU f hf b hb
    refine ⟨j, ?_⟩
    change contraction n * (M f.val / u - defectAllowance n) ≤
      M (((U j - b j) * f).val) / u at hj
    have hmul := (le_div_iff₀ hu).mp hj
    have heq : contraction n * (M f.val - defectAllowance n * u) =
        contraction n * (M f.val / u - defectAllowance n) * u := by field_simp
    rwa [heq]
  obtain ⟨U, hU⟩ := exists_column_bundles hEcard P hex
  refine ⟨U, fun a i => ?_⟩
  obtain ⟨A, hSA, hmat, hsep⟩ := hU a i
  exact ⟨A, fun b k j h => hSA ⟨b, k, j, h, rfl⟩, hmat, hsep⟩

/-- Generic construction of rapid-error blocks at cardinality `> 𝔠`, working uniformly for both
`R` (right Max) and `Rᵐᵒᵖ` (left Max). -/
private theorem exists_rapid_max_blocks_generic
    {S : Type u} [Ring S] [DecidableEq S]
    (hsimS : IsSimpleRing S) (hregS : IsVonNeumannRegular S)
    (M : PseudoRankFunction S) (hfaithS : M.IsRankFunction)
    (e h : ℕ → S) (hh_orth : OrthogonalIdempotents h)
    (hh_rank : ∀ n, M (h n) = 1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1))
    (hlegs : ∀ n, 378 ≤ n →
      ∃ L : MatrixBlockLegs (hh_orth.idem n) (Fin (n ^ 4)),
        (∀ i, e n * L.left i = L.left i) ∧ (∀ i, L.right i * e n = L.right i))
    (hmatUnits : ∀ n {m : ℕ}, 0 < m → 1 / (m : ℝ) ≤ M (h n) →
      ∃ (g : S) (a b : Fin m → S),
        IsIdempotentElem g ∧ h n * g = g ∧ g * h n = g ∧ M g = 1 / (m : ℝ) ∧
        (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧ (∑ i, a i * b i = 1))
    (hbundle : ∀ n (hpos : 0 < M (h n)) (q : (hh_orth.idem n).Corner), IsIdempotentElem q →
      ∀ {s : ℕ}, 0 < s → 1 / (s : ℝ) ≤ (M.corner (hh_orth.idem n) hpos) q →
        ∃ w d : Fin s → (hh_orth.idem n).Corner, (∀ i, q * w i = w i) ∧ ∑ i, d i * w i = 1)
    (hlarge : 𝔠 < #S) :
    ∃ V : S → ℕ → S,
      (∀ x n, e n * V x n = V x n) ∧ (∀ x n, V x n * h n = V x n) ∧
      ∀ (s : Finset S) l, l ∈ s → ∃ Y : ℕ → S,
        (∀ n, h n * Y n = Y n) ∧ (∀ n, Y n * e n = Y n) ∧
        ∀ x ∈ s, Rapid (fun n => M (Y n * V x n - (if x = l then h n else 0)) / M (h n)) := by
  classical
  obtain ⟨E, hEmono, hEsep, lab, _, hlab, hsmall⟩ := M.exists_nested_rank_packings
    hfaithS logPackingScale logPackingScale_pos logPackingScale_anti logPackingScale_tendsto
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ℵ₀ < #(E n₀) := by
    by_contra! hle
    exact hlarge.not_ge (hsmall hle)
  have hh_pos (n : ℕ) : 0 < M (h n) := by
    rw [hh_rank n, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (pow_lt_pow_left₀ (by linarith : (n : ℝ) < (n : ℝ) + 1)
        (by positivity) (by decide : 6 ≠ 0)) 1)
  let good (n : ℕ) := 4096 ≤ n ∧ ℵ₀ < #(E n)
  have hevgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [eventually_ge_atTop (max 4096 n₀)] with n hn
    exact ⟨(le_max_left _ _).trans hn,
      hn₀.trans_le (mk_le_mk_of_subset (hEmono ((le_max_right _ _).trans hn)))⟩
  have hnpos (n : ℕ) (hn : good n) : 0 < n := (by decide : 0 < 4096).trans_le hn.1
  have hwpos (n : ℕ) (hn : good n) : 0 < bundleWidth n := Nat.mul_pos (by decide) (hnpos n hn)
  have hleg (n : ℕ) (hn : good n) := hlegs n ((by decide : 378 ≤ 4096).trans hn.1)
  choose L hLleft hLright using hleg
  have hUex (n : ℕ) (hn : good n) :=
    exists_height_bundles_generic hsimS hregS M (hh_orth.idem n) hn.1 (hh_rank n)
      (hmatUnits n) (hbundle n) (E n) hn.2 (hEsep n)
  choose U hU using hUex
  let code (n : ℕ) : E n ≃ (#(E n)).ord.ToType := (Cardinal.eq.mp (mk_ord_toType _).symm).some
  let label (n : ℕ) (x : S) := code n (lab n x)
  let col (n : ℕ) (hn : good n) (b : (#(E n)).ord.ToType) (i : Fin (n ^ 4)) :=
    bundleColumn (hwpos n hn) (n ^ 4 / bundleWidth n) (U n hn b) i.val
  let V (x : S) (n : ℕ) : S :=
    if hn : good n then (L n hn).column (col n hn (label n x)) else 0
  refine ⟨V, ?_, ?_, fun s l hl => ?_⟩
  · intro x n
    by_cases hn : good n
    · simpa only [V, dite_eq_left hn] using ((L n hn).column_support _ _ (hLleft n hn)).1
    · simp [V, hn]
  · intro x n
    by_cases hn : good n
    · simpa only [V, dite_eq_left hn] using ((L n hn).column_support _ _ (hLleft n hn)).2
    · simp [V, hn]
  let r := s.card
  have hr : 0 < r := Finset.card_pos.mpr ⟨l, hl⟩
  have hevinj : ∀ᶠ n in atTop, Set.InjOn (label n) (s : Set S) := by
    exact (Filter.eventually_all_finite s.finite_toSet (l := atTop) (p := fun x n =>
      ∀ y ∈ (s : Set S), label n x = label n y → x = y)).mpr (by
        intro x _
        refine (Filter.eventually_all_finite s.finite_toSet (l := atTop)).mpr ?_
        intro y _
        by_cases hxy : x = y
        · exact Filter.Eventually.of_forall fun _ _ => hxy
        · filter_upwards [hlab x y hxy] with n hn he
          exact (hn ((code n).injective he)).elim)
  let usable (n : ℕ) := good n ∧ Set.InjOn (label n) (s : Set S) ∧ r ≤ n ^ 4
  have hevusable : ∀ᶠ n in atTop, usable n := by
    filter_upwards [hevgood, hevinj, eventually_ge_atTop r] with n hn hi hrn
    exact ⟨hn, hi, hrn.trans (Nat.le_self_pow (by decide) _)⟩
  let bound (n : ℕ) : ℝ := (r : ℝ) * defectAllowance n +
    (r : ℝ) ^ 2 * Real.exp (-(contraction n * ((n ^ 4 / bundleWidth n / r : ℕ) : ℝ)))
  have extract (n : ℕ) (hn : usable n) :
      ∃ y : S, h n * y = y ∧ y * e n = y ∧
        ∀ x ∈ s, M (y * V x n - (if x = l then h n else 0)) / M (h n) ≤ bound n := by
    let T := s.image (label n)
    have hT : T.card = r := Finset.card_image_of_injOn hn.2.1
    let a := T.orderIsoOfFin hT
    have ht : (n ^ 4 / bundleWidth n) * bundleWidth n ≤ n ^ 4 := Nat.div_mul_le_self _ _
    have hγ : 0 ≤ contraction n := by unfold contraction cutBound bundleWidth; positivity
    have hγ₁ : contraction n ≤ 1 := by
      have hs : (1 : ℝ) ≤ bundleWidth n := by exact_mod_cast hwpos n hn.1
      have hspos : (0 : ℝ) < bundleWidth n := lt_of_lt_of_le zero_lt_one hs
      unfold contraction cutBound
      rw [div_le_iff₀ hspos, one_mul]
      exact (one_div_le_one_div_of_le zero_lt_one hs).trans (by simpa using hs)
    have hε : 0 ≤ defectAllowance n := by unfold defectAllowance; positivity
    obtain ⟨Z, hZ⟩ := exists_column_leftInverse M (L n hn.1) hregS
      (hh_pos n) (hwpos n hn.1) hr hn.2.2 ht (U n hn.1)
      (fun j => (a j).val) (fun _ _ hlt => a.strictMono hlt)
      (contraction n) (defectAllowance n) hγ hγ₁ hε (hU n hn.1)
    let idx (x : S) (hx : x ∈ s) : Fin r :=
      a.symm ⟨label n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hlab' (x : S) (hx : x ∈ s) : (a (idx x hx)).val = label n x :=
      congrArg Subtype.val (a.apply_symm_apply _)
    let y := (L n hn.1).row (Z (idx l hl))
    have hys := (L n hn.1).row_support (Z (idx l hl)) _ (hLright n hn.1)
    refine ⟨y, hys.1, hys.2, fun x hx => ?_⟩
    have hZx := hZ (idx l hl) (idx x hx)
    rw [hlab' x hx] at hZx
    have hdiag : idx l hl = idx x hx ↔ x = l := by
      constructor
      · intro he
        exact (hn.2.1 hl hx (by rw [← hlab' l hl, ← hlab' x hx, he])).symm
      · rintro rfl; rfl
    have hprod : y * V x n =
        (∑ i, Z (idx l hl) i * col n hn.1 (label n x) i).val := by
      simp only [V, dite_eq_left hn.1]
      exact (L n hn.1).row_mul_column _ _
    rw [hprod]
    have hsub (x y : (hh_orth.idem n).Corner) : (x - y).val = x.val - y.val := rfl
    have hone : (1 : (hh_orth.idem n).Corner).val = h n := rfl
    have hzero : (0 : (hh_orth.idem n).Corner).val = 0 := rfl
    by_cases hxl : x = l
    · simpa only [hdiag, hxl, ite_true, col, bound, hsub, hone] using hZx
    · simpa only [hdiag, hxl, ite_false, col, bound, hsub, hzero] using hZx
  let Y (n : ℕ) := if hn : usable n then (extract n hn).choose else 0
  refine ⟨Y, ?_, ?_, fun x hx p => ?_⟩
  · intro n
    by_cases hn : usable n
    · simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.1
    · simp [Y, hn]
  · intro n
    by_cases hn : usable n
    · simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.2.1
    · simp [Y, hn]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ p * bound n) atTop (𝓝 0) := by
    simpa only [bound, contraction, defectAllowance, cutBound, bundleWidth, Nat.cast_mul,
      Nat.cast_ofNat] using tendsto_pow_mul_rankDefect_bound p r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (div_nonneg (M.nonneg _) (hh_pos n).le)) ?_
  filter_upwards [hevusable] with n hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.2.2 x hx

end LargeCardinalBlocks

/-! ## Section 5: Main theorems (left and right) -/

section MainTheorems

variable {R : Type u} [Ring R]

private theorem exists_polySchedule
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) :
    Nonempty (PolySchedule (SimpleRegularRank.rankFunction hsim hreg hinj hdf)) := by
  obtain ⟨e, he_orth, he_rank⟩ :=
    SimpleRegularRank.exists_orthogonal_seq hsim hreg hinj hdf hnotArt
      (fun n => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (fun _ => by positivity) (fun n => by
        rw [sum_inv_succ_mul]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity])
  exact ⟨⟨e, he_orth, he_rank⟩⟩

/-- A simple, non-Artinian, von Neumann regular, left self-injective, Dedekind-finite ring is
not a right Max ring. -/
public theorem not_P_148_right
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) : ¬ P_148.right R := by
  classical
  by_cases hc : #R ≤ 𝔠
  · exact not_P_148_right_of_card_lt hsim hnotArt hreg hinj hdf (hc.trans_lt (Cardinal.cantor _))
  have hlarge : 𝔠 < #R := lt_of_not_ge hc
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  have hfaith := SimpleRegularRank.rankFunction_isRankFunction hsim hreg hinj hdf
  obtain ⟨C⟩ := exists_polySchedule hsim hnotArt hreg hinj hdf
  have hlegs (n : ℕ) (hn : 378 ≤ n) :
      ∃ L : MatrixBlockLegs (C.h_orth.idem n) (Fin (n ^ 4)),
        (∀ i, C.e n * L.left i = L.left i) ∧ (∀ i, L.right i * C.e n = L.right i) := by
    have hle : ((n ^ 4 : ℕ) : ℝ) * N (C.h n) ≤ N (C.e n) := by
      rw [Nat.cast_pow, C.h_rank, C.e_rank]
      exact width_rank_arith n hn
    obtain ⟨a, b, hs, hba⟩ :=
      exists_block_legs hsim hnotArt hreg hinj hdf (C.e_orth.idem n) (C.h_orth.idem n) (n ^ 4) hle
    exact ⟨⟨a, b, fun i => (hs i).2.1, fun i => (hs i).2.2.1, hba⟩,
      fun i => (hs i).1, fun i => (hs i).2.2.2⟩
  have hmatUnits (n : ℕ) {m : ℕ} (hm : 0 < m) (hle : 1 / (m : ℝ) ≤ N (C.h n)) :
      ∃ (g : R) (a b : Fin m → R),
        IsIdempotentElem g ∧ C.h n * g = g ∧ g * C.h n = g ∧ N g = 1 / (m : ℝ) ∧
        (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧ (∑ i, a i * b i = 1) := by
    obtain ⟨g, a, b, hg, hhg, hgh, hNg, hag, hgb, -, hunit⟩ :=
      SimpleRegularRank.exists_corner_matrixUnits hsim hreg hinj hdf hnotArt (C.h_orth.idem n)
        hm hle
    exact ⟨g, a, b, hg, hhg, hgh, hNg, hag, hgb, hunit⟩
  have hbundle (n : ℕ) (hpos : 0 < N (C.h n)) (q : (C.h_orth.idem n).Corner)
      (hq : IsIdempotentElem q) {s : ℕ} (hs : 0 < s)
      (hsize : 1 / (s : ℝ) ≤ (N.corner (C.h_orth.idem n) hpos) q) :=
    exists_corner_bundle hsim hnotArt hreg hinj hdf (C.h_orth.idem n) hpos hq hs hsize
  obtain ⟨V, hVl, hVr, hY⟩ :=
    exists_rapid_max_blocks_generic hsim hreg N hfaith C.e C.h C.h_orth C.h_rank hlegs hmatUnits
      hbundle hlarge
  exact C.not_P_148_right_of_rapid_blocks hinj V hVl hVr hY

/-- A simple, non-Artinian, von Neumann regular, left self-injective, Dedekind-finite ring is
not a left Max ring. -/
public theorem not_P_148_left
    (hsim : IsSimpleRing R) (hnotArt : ¬ IsArtinianRing R)
    (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) : ¬ P_148.left R := by
  classical
  by_cases hc : #R ≤ 𝔠
  · exact not_P_148_left_of_card_lt hsim hnotArt hreg hinj hdf (hc.trans_lt (Cardinal.cantor _))
  have hlarge : 𝔠 < #R := lt_of_not_ge hc
  have hlarge_op : 𝔠 < #Rᵐᵒᵖ := by
    rwa [← Cardinal.mk_congr (MulOpposite.opEquiv : R ≃ Rᵐᵒᵖ)]
  let _ : IsSimpleRing R := hsim
  have hsim_op : IsSimpleRing Rᵐᵒᵖ := inferInstance
  have hreg_op : IsVonNeumannRegular Rᵐᵒᵖ := PseudoRankFunction.isVonNeumannRegular_op hreg
  let N := SimpleRegularRank.rankFunction hsim hreg hinj hdf
  have hfaith_op : N.op.IsRankFunction :=
    (SimpleRegularRank.rankFunction_isRankFunction hsim hreg hinj hdf).op
  obtain ⟨C⟩ := exists_polySchedule hsim hnotArt hreg hinj hdf
  let eOp : ℕ → Rᵐᵒᵖ := fun n => MulOpposite.op (C.e n)
  let hOp : ℕ → Rᵐᵒᵖ := fun n => MulOpposite.op (C.h n)
  have hhOp_orth : OrthogonalIdempotents hOp :=
    ⟨fun n => isIdempotentElem_op (C.h_orth.idem n), fun {i j} hij =>
      MulOpposite.unop_injective (by simpa [hOp] using C.h_orth.ortho hij.symm)⟩
  have hhOp_rank (n : ℕ) :
      N.op (hOp n) = 1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1) := C.h_rank n
  have hlegs_op (n : ℕ) (hn : 378 ≤ n) :
      ∃ L : MatrixBlockLegs (hhOp_orth.idem n) (Fin (n ^ 4)),
        (∀ i, eOp n * L.left i = L.left i) ∧ (∀ i, L.right i * eOp n = L.right i) := by
    have hle : ((n ^ 4 : ℕ) : ℝ) * N (C.h n) ≤ N (C.e n) := by
      rw [Nat.cast_pow, C.h_rank, C.e_rank]
      exact width_rank_arith n hn
    obtain ⟨a, b, hs, hba⟩ :=
      exists_block_legs hsim hnotArt hreg hinj hdf (C.e_orth.idem n) (C.h_orth.idem n) (n ^ 4) hle
    refine ⟨⟨fun i => MulOpposite.op (b i), fun i => MulOpposite.op (a i),
        fun i => MulOpposite.unop_injective (by simpa [hOp] using (hs i).2.2.1),
        fun i => MulOpposite.unop_injective (by simpa [hOp] using (hs i).2.1),
        fun i j => MulOpposite.unop_injective (by
          by_cases hij : i = j
          · subst hij; simpa [hOp] using hba i i
          · simpa [hOp, hij, Ne.symm hij] using hba j i)⟩,
      fun i => MulOpposite.unop_injective (by simpa [eOp] using (hs i).2.2.2),
      fun i => MulOpposite.unop_injective (by simpa [eOp] using (hs i).1)⟩
  have hmatUnits_op (n : ℕ) {m : ℕ} (hm : 0 < m) (hle : 1 / (m : ℝ) ≤ N.op (hOp n)) :
      ∃ (g : Rᵐᵒᵖ) (a b : Fin m → Rᵐᵒᵖ),
        IsIdempotentElem g ∧ hOp n * g = g ∧ g * hOp n = g ∧ N.op g = 1 / (m : ℝ) ∧
        (∀ i, a i * g = a i) ∧ (∀ i, g * b i = b i) ∧ (∑ i, a i * b i = 1) := by
    obtain ⟨g, a, b, hg, hhg, hgh, hNg, hag, hgb, -, hunit⟩ :=
      SimpleRegularRank.exists_corner_matrixUnits hsim hreg hinj hdf hnotArt (C.h_orth.idem n)
        hm hle
    refine ⟨MulOpposite.op g, fun i => MulOpposite.op (b i), fun i => MulOpposite.op (a i),
      isIdempotentElem_op hg,
      MulOpposite.unop_injective (by simpa [hOp] using hgh),
      MulOpposite.unop_injective (by simpa [hOp] using hhg),
      hNg,
      fun i => MulOpposite.unop_injective (by simpa using hgb i),
      fun i => MulOpposite.unop_injective (by simpa using hag i),
      MulOpposite.unop_injective ?_⟩
    have hsum : (∑ i : Fin m, MulOpposite.op (b i) * MulOpposite.op (a i)).unop =
        ∑ i : Fin m, a i * b i :=
      map_sum (MulOpposite.opAddEquiv.symm : Rᵐᵒᵖ ≃+ R) _ _
    rw [hsum, hunit, MulOpposite.unop_one]
  have hbundle_op (n : ℕ) (hpos : 0 < N.op (hOp n)) (q : (hhOp_orth.idem n).Corner)
      (hq : IsIdempotentElem q) {s : ℕ} (hs : 0 < s)
      (hsize : 1 / (s : ℝ) ≤ (N.op.corner (hhOp_orth.idem n) hpos) q) :=
    exists_corner_bundle_op hsim hnotArt hreg hinj hdf (C.h_orth.idem n) hpos hq hs hsize
  obtain ⟨Vop, hVopl, hVopr, hYop⟩ :=
    exists_rapid_max_blocks_generic hsim_op hreg_op N.op hfaith_op eOp hOp hhOp_orth hhOp_rank
      hlegs_op hmatUnits_op hbundle_op hlarge_op
  let V (x : R) (n : ℕ) : R := (Vop (MulOpposite.op x) n).unop
  have hVl (x : R) (n : ℕ) : C.h n * V x n = V x n := by
    have := congrArg MulOpposite.unop (hVopr (MulOpposite.op x) n)
    simpa [V, hOp] using this
  have hVr (x : R) (n : ℕ) : V x n * C.e n = V x n := by
    have := congrArg MulOpposite.unop (hVopl (MulOpposite.op x) n)
    simpa [V, eOp] using this
  have hY (s : Finset R) (l : R) (hl : l ∈ s) : ∃ Y : ℕ → R,
      (∀ n, C.e n * Y n = Y n) ∧ (∀ n, Y n * C.h n = Y n) ∧
      ∀ x ∈ s, Rapid (fun n => N (V x n * Y n - (if x = l then C.h n else 0)) / N (C.h n)) := by
    let sop : Finset Rᵐᵒᵖ := s.map ⟨MulOpposite.op, MulOpposite.op_injective⟩
    have hlop : MulOpposite.op l ∈ sop := Finset.mem_map.mpr ⟨l, hl, rfl⟩
    obtain ⟨Yop, hYopl, hYopr, hDop⟩ := hYop sop (MulOpposite.op l) hlop
    refine ⟨fun n => (Yop n).unop, ?_, ?_, fun x hx => ?_⟩
    · intro n
      have := congrArg MulOpposite.unop (hYopr n)
      simpa [eOp] using this
    · intro n
      have := congrArg MulOpposite.unop (hYopl n)
      simpa [hOp] using this
    · have hxop : MulOpposite.op x ∈ sop := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hD := hDop (MulOpposite.op x) hxop
      have heq (n : ℕ) :
          N (V x n * (Yop n).unop - (if x = l then C.h n else 0)) / N (C.h n) =
            N.op (Yop n * Vop (MulOpposite.op x) n -
              (if MulOpposite.op x = MulOpposite.op l then hOp n else 0)) / N.op (hOp n) := by
        by_cases hxl : x = l
        · subst hxl; simp [V, hOp]
        · have hne : MulOpposite.op x ≠ MulOpposite.op l := fun h => hxl (MulOpposite.op_injective h)
          simp [V, hxl, hne, hOp]
      simpa only [heq] using hD
  exact C.not_P_148_left_of_rapid_blocks hinj
    (fun _ hz => SimpleRegularRank.eq_zero_of_orthogonal_mul_left hsim hreg hinj hdf C.e_orth
      C.e_rank_tendsto hz)
    (fun _ hz => SimpleRegularRank.eq_zero_of_orthogonal_mul_left hsim hreg hinj hdf C.h_orth
      C.h_rank_tendsto hz)
    V hVl hVr hY

end MainTheorems

end DartLean.SimpleRegularNotMax
