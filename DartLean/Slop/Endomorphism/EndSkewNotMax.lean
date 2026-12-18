module

public import DartLean.Slop.Socle.MaxRingCyclicBlocks
public import DartLean.Slop.LinearAlgebra.EventuallyIndependentRows

@[expose] public section

/-! # `End_Δ(Δ^(ℕ))` is max on neither side, for every division ring `Δ`

Let `V = ℕ →₀ Δ` with basis `e_n`, and `E = End_Δ(V)` (composition `f * g = f ∘ g`).
Let `F ⊆ E` be the maps whose range lies in a finitely generated subspace: a two-sided ideal
not containing `1`, since `V` is not finitely generated. A map killing `e_n` for all large `n`
lies in `F` (`mem_finRank_of_eventually`).

Split the coordinates into stages: stage `n` has the `2 ^ (n + 1)` coordinates
`Nat.pair n i`. For rows `a n : Fin (2 ^ (n + 1)) → Δ` put
* `col a : e_n ↦ ∑ᵢ a n i • e_{(n,i)}`,
* `row b : e_{(n,i)} ↦ b n i • e_n`,
so `row b * col a` sends `e_n ↦ (∑ᵢ a n i * b n i) • e_n` (`row_mul_col_single`).

Take eventually independent coefficient rows `c x` (`exists_stream_coefficient_rows` for
infinite `Δ` with labels `ℕ → Δ`, `exists_binary_coefficient_rows` for finite `Δ` with labels
`ℕ → Bool`): on each finite set of labels, from some stage on, a column `coeff` extracts any
chosen label. Gluing these columns along the stages gives, for each finite set and label `l`,
one map `t` with `t * col (c x) ≡ δ_{x l}` modulo `F`. Read in `Eᵐᵒᵖ` this is the exact
extraction of `MaxRingIND.not_P_148_left_of_exact_extraction`, so the right max condition
would embed the power set of the labels into `E`; but `|E| ≤ |ℕ → ℕ → Δ|`, which is at most
the number of labels.

The left side is the same with `row (c x)` and the glued `col`, which needs the product in the
other order; this is obtained from the rows over `Δᵐᵒᵖ`.
-/

namespace DartLean.EndSkewNotMax

open Cardinal Finsupp

universe u

variable (Δ : Type u) [DivisionRing Δ]

/-- The endomorphism ring of `Δ^(ℕ)`. -/
abbrev E := Module.End Δ (ℕ →₀ Δ)

/-- Maps whose range lies in a finitely generated subspace. -/
def finRank : Set (E Δ) :=
  {f | ∃ s : Finset (ℕ →₀ Δ), LinearMap.range f ≤ Submodule.span Δ (s : Set (ℕ →₀ Δ))}

variable {Δ}

theorem zero_mem_finRank : (0 : E Δ) ∈ finRank Δ :=
  ⟨∅, by rw [LinearMap.range_zero]; exact bot_le⟩

theorem add_mem_finRank {f g : E Δ} (hf : f ∈ finRank Δ) (hg : g ∈ finRank Δ) :
    f + g ∈ finRank Δ := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', hs'⟩ := hg
  refine ⟨s ∪ s', ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.add_apply, Finset.coe_union, Submodule.span_union]
  exact Submodule.add_mem_sup (hs ⟨v, rfl⟩) (hs' ⟨v, rfl⟩)

theorem mul_mem_finRank_left (t : E Δ) {f : E Δ} (hf : f ∈ finRank Δ) :
    t * f ∈ finRank Δ := by
  classical
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.image t, ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [Finset.coe_image, ← Submodule.map_span]
  exact ⟨f v, hs ⟨v, rfl⟩, rfl⟩

theorem mul_mem_finRank_right {f : E Δ} (hf : f ∈ finRank Δ) (g : E Δ) :
    f * g ∈ finRank Δ := by
  obtain ⟨s, hs⟩ := hf
  exact ⟨s, fun _ ⟨v, hv⟩ => hs ⟨g v, hv⟩⟩

/-- The identity does not have finite rank: `Δ^(ℕ)` is not finitely generated. -/
theorem one_notMem_finRank : (1 : E Δ) ∉ finRank Δ := by
  classical
  rintro ⟨s, hs⟩
  let N := s.sup fun v => v.support.sup id + 1
  have hspan : Submodule.span Δ (s : Set (ℕ →₀ Δ)) ≤ supported Δ Δ (Set.Iio N) := by
    refine Submodule.span_le.mpr fun v hv => ?_
    intro m hm
    have h1 : m ≤ v.support.sup id := Finset.le_sup (f := id) hm
    have h2 : v.support.sup id + 1 ≤ N :=
      Finset.le_sup (f := fun v : ℕ →₀ Δ => v.support.sup id + 1) (Finset.mem_coe.mp hv)
    exact Set.mem_Iio.mpr (by omega)
  have h := hspan (hs ⟨single N 1, rfl⟩)
  rw [one_apply_eq_self, mem_supported, support_single,
    Finset.coe_singleton, Set.singleton_subset_iff] at h
  · exact lt_irrefl N h
  · exact one_ne_zero

/-- A map killing `e_n` for all `n ≥ N` has finite rank. -/
theorem mem_finRank_of_eventually {f : E Δ} {N : ℕ}
    (hf : ∀ n, N ≤ n → f (single n 1) = 0) : f ∈ finRank Δ := by
  classical
  refine ⟨(Finset.range N).image fun n => f (single n 1), ?_⟩
  rintro _ ⟨v, rfl⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single n c =>
    rw [← smul_single_one, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hn : n < N
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · rw [hf n (not_lt.mp hn)]; exact Submodule.zero_mem _

/-- Finite rank as a left ideal of `E`. -/
def finRankIdeal : Ideal (E Δ) where
  carrier := finRank Δ
  add_mem' := add_mem_finRank
  zero_mem' := zero_mem_finRank
  smul_mem' c _ hf := mul_mem_finRank_left c hf

/-- Finite rank as a left ideal of `Eᵐᵒᵖ`. -/
def finRankIdealOp : Ideal (E Δ)ᵐᵒᵖ where
  carrier := {g | g.unop ∈ finRank Δ}
  add_mem' hf hg := add_mem_finRank hf hg
  zero_mem' := zero_mem_finRank
  smul_mem' c g hg := mul_mem_finRank_right (f := g.unop) hg c.unop

/-- `col a : e_n ↦ ∑ᵢ a n i • e_{(n,i)}`. -/
noncomputable def col (a : (n : ℕ) → Fin (2 ^ (n + 1)) → Δ) : E Δ :=
  linearCombination Δ fun n => ∑ i, a n i • single (Nat.pair n i) 1

/-- `row b : e_{(n,i)} ↦ b n i • e_n` for `i < 2 ^ (n + 1)`, and `0` elsewhere. -/
noncomputable def row (b : (n : ℕ) → Fin (2 ^ (n + 1)) → Δ) : E Δ :=
  linearCombination Δ fun m =>
    if h : (Nat.unpair m).2 < 2 ^ ((Nat.unpair m).1 + 1) then
      b (Nat.unpair m).1 ⟨(Nat.unpair m).2, h⟩ • single (Nat.unpair m).1 1 else 0

theorem row_mul_col_single (a b : (n : ℕ) → Fin (2 ^ (n + 1)) → Δ) (n : ℕ) :
    (row b * col a) (single n 1) = (∑ i, a n i * b n i) • single n 1 := by
  rw [mul_apply_eq_comp, col, linearCombination_single, one_smul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, row, linearCombination_single, one_smul]
  have key : ∀ m (hm : m = n) (h : (i : ℕ) < 2 ^ (m + 1)), b m ⟨i, h⟩ = b n i := by
    rintro m rfl h; rfl
  simp only [Nat.unpair_pair, Fin.is_lt, ↓reduceDIte]
  rw [smul_smul, key _ (Nat.unpair_pair n i ▸ rfl)]

/-- The glued column: `coeff n` from stage `N` on, `0` below. -/
noncomputable def glue {N : ℕ} (coeff : ∀ n, N ≤ n → Fin (2 ^ (n + 1)) → Δ) :
    (n : ℕ) → Fin (2 ^ (n + 1)) → Δ := fun n =>
  if h : N ≤ n then coeff n h else 0

theorem mem_finRank_sub {f : E Δ} {N : ℕ} {p : Prop} [Decidable p]
    (hf : ∀ n, N ≤ n → f (single n 1) = (if p then 1 else 0 : Δ) • single n 1) :
    f - (if p then 1 else 0 : E Δ) ∈ finRank Δ :=
  mem_finRank_of_eventually (N := N) fun n hn => by
    rw [LinearMap.sub_apply, hf n hn]
    split_ifs <;> simp

/-- `|E| ≤ |ℕ → ℕ → Δ|`. -/
theorem card_E_le : #(E Δ) ≤ #(ℕ → ℕ → Δ) := by
  refine Cardinal.mk_le_of_injective (f := fun f n => ⇑(f (single n 1))) ?_
  intro f g hfg
  refine Finsupp.basisSingleOne.ext fun n => ?_
  exact DFunLike.coe_injective (by simpa using congrFun hfg n)

/-- **Right side from coefficient rows.** -/
theorem not_P_148_right_of_rows.{v} {ι : Type v} [DecidableEq ι]
    (hcard : Cardinal.lift.{v} #(E Δ) ≤ Cardinal.lift.{u} #ι)
    (c : ι → (n : ℕ) → Fin (2 ^ (n + 1)) → Δ)
    (hc : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → Δ,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0) :
    ¬ P_148.right (E Δ) := by
  refine MaxRingIND.not_P_148_left_of_exact_extraction (R := (E Δ)ᵐᵒᵖ)
    (by rwa [mk_congr (MulOpposite.opEquiv (α := E Δ)).symm]) finRankIdealOp
    one_notMem_finRank (fun x => MulOpposite.op (col (c x)))
    (fun x r hr => mul_mem_finRank_left (col (c x)) hr) (fun s l hl => ?_)
  obtain ⟨N, hN⟩ := hc s l hl
  choose coeff hcoeff using hN
  refine ⟨MulOpposite.op (row (glue coeff)), fun r hr => mul_mem_finRank_left _ hr,
    fun x hx => ?_⟩
  change MulOpposite.unop (_ - _) ∈ finRank Δ
  rw [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
    apply_ite MulOpposite.unop, MulOpposite.unop_one, MulOpposite.unop_zero]
  refine mem_finRank_sub (N := N) fun n hn => ?_
  rw [row_mul_col_single]
  simp only [glue, dite_eq_left hn]
  rw [hcoeff n hn x hx]

/-- **Left side from coefficient rows** (product in the other order). -/
theorem not_P_148_left_of_rows.{v} {ι : Type v} [DecidableEq ι]
    (hcard : Cardinal.lift.{v} #(E Δ) ≤ Cardinal.lift.{u} #ι)
    (c : ι → (n : ℕ) → Fin (2 ^ (n + 1)) → Δ)
    (hc : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → Δ,
        ∀ x ∈ s, ∑ i, coeff i * c x n i = if x = l then 1 else 0) :
    ¬ P_148.left (E Δ) := by
  refine MaxRingIND.not_P_148_left_of_exact_extraction (R := E Δ) hcard finRankIdeal
    one_notMem_finRank (fun x => row (c x))
    (fun x r hr => mul_mem_finRank_right hr _) (fun s l hl => ?_)
  obtain ⟨N, hN⟩ := hc s l hl
  choose coeff hcoeff using hN
  refine ⟨col (glue coeff), fun r hr => mul_mem_finRank_right hr _, fun x hx => ?_⟩
  change row (c x) * col (glue coeff) - (if x = l then 1 else 0 : E Δ) ∈ finRank Δ
  refine mem_finRank_sub (N := N) fun n hn => ?_
  rw [row_mul_col_single]
  simp only [glue, dite_eq_left hn]
  rw [hcoeff n hn x hx]

/-- Coefficient rows over `Δᵐᵒᵖ` give rows over `Δ` with the product in the other order. -/
theorem rows_unop {ι : Type*} [DecidableEq ι]
    (c : ι → (n : ℕ) → Fin (2 ^ (n + 1)) → Δᵐᵒᵖ)
    (hc : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → Δᵐᵒᵖ,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0) :
    ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → Δ,
        ∀ x ∈ s, ∑ i, coeff i * (c x n i).unop = if x = l then 1 else 0 := by
  intro s l hl
  obtain ⟨N, hN⟩ := hc s l hl
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨coeff, hcoeff⟩ := hN n hn
  refine ⟨fun i => (coeff i).unop, fun x hx => ?_⟩
  have h := congrArg MulOpposite.unop (hcoeff x hx)
  rw [Finset.unop_sum] at h
  simp only [MulOpposite.unop_mul] at h
  rw [h]
  split_ifs <;> simp

theorem card_le_stream [Infinite Δ] : #(E Δ) ≤ #(ℕ → Δ) :=
  card_E_le.trans (mk_congr ((Equiv.curry ℕ ℕ Δ).symm.trans
    (Equiv.arrowCongr Nat.pairEquiv (Equiv.refl Δ)))).le

theorem card_le_binary [Finite Δ] :
    Cardinal.lift.{0} #(E Δ) ≤ Cardinal.lift.{u} #(ℕ → Bool) := by
  have h : #(ℕ → ℕ → Δ) = #(ℕ → Δ) := mk_congr ((Equiv.curry ℕ ℕ Δ).symm.trans
    (Equiv.arrowCongr Nat.pairEquiv (Equiv.refl Δ)))
  have hb : #(ℕ → Bool) = 2 ^ ℵ₀ := by simp
  have hΔ : #(ℕ → Δ) = #Δ ^ ℵ₀ := by simp
  rw [lift_uzero, hb, lift_power, lift_aleph0, lift_ofNat, ← power_self_eq le_rfl]
  refine (card_E_le.trans h.le).trans ?_
  rw [hΔ]
  exact power_le_power_right mk_le_aleph0

/-- **`End_Δ(Δ^(ℕ))` is not a right max ring**, for every division ring `Δ`. -/
theorem not_P_148_right_end_finsupp (Δ : Type u) [DivisionRing Δ] :
    ¬ P_148.right (Module.End Δ (ℕ →₀ Δ)) := by
  classical
  rcases finite_or_infinite Δ with hΔ | hΔ
  · obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := Δ)
    exact not_P_148_right_of_rows card_le_binary c hc
  · obtain ⟨c, hc⟩ := exists_stream_coefficient_rows (D := Δ)
    exact not_P_148_right_of_rows (by simpa only [lift_id] using card_le_stream) c hc

/-- **`End_Δ(Δ^(ℕ))` is not a left max ring**, for every division ring `Δ`. -/
theorem not_P_148_left_end_finsupp (Δ : Type u) [DivisionRing Δ] :
    ¬ P_148.left (Module.End Δ (ℕ →₀ Δ)) := by
  classical
  rcases finite_or_infinite Δ with hΔ | hΔ
  · have : Finite Δᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
    obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := Δᵐᵒᵖ)
    exact not_P_148_left_of_rows card_le_binary _ (rows_unop c hc)
  · have : Infinite Δᵐᵒᵖ := Infinite.of_injective MulOpposite.op MulOpposite.op_injective
    obtain ⟨c, hc⟩ := exists_stream_coefficient_rows (D := Δᵐᵒᵖ)
    have hcard : #(E Δ) ≤ #(ℕ → Δᵐᵒᵖ) := card_le_stream.trans
      (mk_congr (Equiv.arrowCongr (Equiv.refl ℕ) MulOpposite.opEquiv)).le
    exact not_P_148_left_of_rows (by simpa only [lift_id] using hcard) _ (rows_unop c hc)

end DartLean.EndSkewNotMax
