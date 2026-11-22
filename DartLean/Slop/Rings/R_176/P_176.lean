module

public import DartLean.Slop.Rings.R_176.Diagonal
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `T_ω(ℚ)` is semi-Noetherian on both sides (`PROP_000176`)

Both sides use one entry-wise argument.

* **Right ideals** `I ≠ 0`: fix a row `i` on which `I` is nonzero and let `k` be the *least*
  column with `y_{ik} ≠ 0` for some `y ∈ I`.  Then `M = {y ∈ I | y_{ik} = 0}` is a right ideal
  (`(y t)_{ik} = y_{ik} t_{kk}` since `y_{im} = 0` for `m < k`) and it is a maximal submodule of
  `I`: if `a ∈ M' ∖ M`, every `b ∈ I` is `(b - a·c E_{kk}) + a·c E_{kk}` with
  `c = b_{ik}/a_{ik}` and the first summand in `M`.
* **Left ideals** `N ≠ 0`: dually, fix a column `j` and let `k` be the *greatest* row with
  `y_{kj} ≠ 0` for some `y ∈ N` (rows are `≤ j`); `M = {y ∈ N | y_{kj} = 0}`.

(DART's argument goes through the row/column decompositions of `T`; this is its elementwise
core.) -/

namespace R_176

open R_176

/-- **One-term entry of a product**: if for every `m ≠ k` either `f_{im} = 0` or `g_{mj} = 0`,
then `(f g)_{ij} = f_{ik} g_{kj}`. -/
theorem entry_mul_single_term (f g : Module.End ℚ (ℕ →₀ ℚ)) {i j k : ℕ}
    (h : ∀ m, m ≠ k → entry f i m = 0 ∨ entry g m j = 0) :
    entry (f * g) i j = entry f i k * entry g k j := by
  classical
  set v := g (Finsupp.single j (1 : ℚ)) with hv
  have hvm : ∀ m, v m = entry g m j := fun m => rfl
  set w := v - Finsupp.single k (v k) with hw
  have hwsupp : ∀ m ∈ w.support, entry f i m = 0 := by
    intro m hm
    have hm0 : w m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hmk : m ≠ k := by
      rintro rfl
      exact hm0 (by rw [hw, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self])
    rcases h m hmk with h1 | h1
    · exact h1
    · exfalso
      apply hm0
      rw [hw, Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hmk), sub_zero, hvm, h1]
  have hsplit : v = Finsupp.single k (v k) + w := by rw [hw]; abel
  have hsm : (Finsupp.single k (v k) : ℕ →₀ ℚ) = v k • Finsupp.single k (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [entry_def, mul_apply_eq_comp, ← hv, hsplit, map_add, Finsupp.add_apply,
    apply_eq_zero_of_forall f w i hwsupp, add_zero, hsm, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  exact mul_comm _ _

theorem exists_entry_ne_zero {x : R_176} (hx : x ≠ 0) : ∃ i j, entry (toEnd x) i j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hx (toEnd_injective ?_)
  rw [map_zero]
  refine LinearMap.ext fun v => Finsupp.ext fun i => ?_
  exact apply_eq_zero_of_forall _ v i fun k _ => hcon i k

/-- `c • E_{kk}`, as a diagonal element. -/
noncomputable def dk (k : ℕ) (c : ℚ) : R_176 := diagElt (Pi.single k c : ℕ → ℚ)

theorem entry_dk (k : ℕ) (c : ℚ) (m n : ℕ) :
    entry (toEnd (dk k c)) m n = if m = n then (Pi.single k c : ℕ → ℚ) n else 0 := by
  rw [dk, toEnd_diagElt, entry_diagEnd]

theorem entry_dk_self (k : ℕ) (c : ℚ) : entry (toEnd (dk k c)) k k = c := by
  rw [entry_dk, ite_eq_left rfl, Pi.single_eq_same]

end R_176

open R_176 R_176 in
/-- **`T_ω(ℚ)` is left semi-Noetherian.** -/
@[dart_ring_property]
theorem P_176_left_R_176 : P_176.left R_176 := by
  intro N hN
  obtain ⟨y₀, hy₀N, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨k₀, j, hk₀⟩ := exists_entry_ne_zero hy₀
  classical
  let P : ℕ → Prop := fun k => ∃ y ∈ N, entry (toEnd y) k j ≠ 0
  have hk₀j : k₀ ≤ j := not_lt.mp fun h => hk₀ (toEnd_mem y₀ k₀ j h)
  set k := Nat.findGreatest P j with hk
  have hPk : P k := Nat.findGreatest_spec hk₀j ⟨y₀, hy₀N, hk₀⟩
  have hgt : ∀ y ∈ N, ∀ m, k < m → entry (toEnd y) m j = 0 := by
    intro y hy m hm
    by_contra hne
    rcases le_or_gt m j with hmj | hmj
    · exact Nat.findGreatest_is_greatest hm hmj ⟨y, hy, hne⟩
    · exact hne (toEnd_mem y m j hmj)
  -- the product formula on row `k`
  have hrow : ∀ (c : R_176) (y : R_176), y ∈ N →
      entry (toEnd (c * y)) k j = entry (toEnd c) k k * entry (toEnd y) k j := by
    intro c y hy
    rw [map_mul]
    refine entry_mul_single_term _ _ fun m hmk => ?_
    rcases lt_or_gt_of_ne hmk with h | h
    · exact Or.inl (toEnd_mem c k m h)
    · exact Or.inr (hgt y hy m h)
  let M : Ideal R_176 :=
    { carrier := {y | y ∈ N ∧ entry (toEnd y) k j = 0}
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, by
        rw [map_add, entry_def, LinearMap.add_apply, Finsupp.add_apply, ← entry_def,
          ← entry_def, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨N.zero_mem, by rw [map_zero]; rfl⟩
      smul_mem' := fun c y hy => ⟨N.smul_mem c hy.1, by
        rw [smul_eq_mul, hrow c y hy.1, hy.2, mul_zero]⟩ }
  obtain ⟨y₁, hy₁N, hy₁⟩ := hPk
  refine ⟨M, fun y hy => hy.1, fun h => hy₁ (h ▸ hy₁N : y₁ ∈ M).2, fun M' hMM' hM'N => ?_⟩
  by_cases hle : M' ≤ M
  · exact Or.inl (le_antisymm hle hMM')
  · obtain ⟨a, haM', haM⟩ := Set.not_subset.mp hle
    have haN := hM'N haM'
    have ha0 : entry (toEnd a) k j ≠ 0 := fun h => haM ⟨haN, h⟩
    refine Or.inr (le_antisymm hM'N fun b hb => ?_)
    set c := entry (toEnd b) k j / entry (toEnd a) k j
    have hdiff : b - dk k c * a ∈ M := by
      refine ⟨N.sub_mem hb (N.mul_mem_left _ haN), ?_⟩
      rw [map_sub, entry_def, LinearMap.sub_apply, Finsupp.sub_apply, ← entry_def, ← entry_def,
        hrow _ _ haN, entry_dk_self, div_mul_cancel₀ _ ha0, sub_self]
    have := M'.add_mem (hMM' hdiff) (M'.mul_mem_left (dk k c) haM')
    rwa [sub_add_cancel] at this

open R_176 R_176 in
/-- **`T_ω(ℚ)` is right semi-Noetherian.** -/
@[dart_ring_property]
theorem P_176_right_R_176 : P_176.right R_176 := by
  intro I hI
  obtain ⟨z₀, hz₀I, hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hz₀' : z₀.unop ≠ 0 := fun h => hz₀ (by rw [← MulOpposite.op_unop z₀, h]; rfl)
  obtain ⟨i, k₀, hk₀⟩ := exists_entry_ne_zero hz₀'
  classical
  have hex : ∃ k, ∃ z ∈ I, entry (toEnd z.unop) i k ≠ 0 := ⟨k₀, z₀, hz₀I, hk₀⟩
  set k := Nat.find hex with hk
  have hPk := Nat.find_spec hex
  have hlt : ∀ z ∈ I, ∀ m, m < k → entry (toEnd z.unop) i m = 0 := by
    intro z hz m hm
    by_contra hne
    exact Nat.find_min hex hm ⟨z, hz, hne⟩
  -- `(z • c)` in `Rᵐᵒᵖ` is `z.unop * c.unop`
  have hrow : ∀ (c : R_176ᵐᵒᵖ) (z : R_176ᵐᵒᵖ), z ∈ I →
      entry (toEnd (c * z).unop) i k = entry (toEnd z.unop) i k * entry (toEnd c.unop) k k := by
    intro c z hz
    rw [MulOpposite.unop_mul, map_mul]
    refine entry_mul_single_term _ _ fun m hmk => ?_
    rcases lt_or_gt_of_ne hmk with h | h
    · exact Or.inl (hlt z hz m h)
    · exact Or.inr (toEnd_mem c.unop m k h)
  let M : Ideal R_176ᵐᵒᵖ :=
    { carrier := {z | z ∈ I ∧ entry (toEnd z.unop) i k = 0}
      add_mem' := fun {a b} ha hb => ⟨I.add_mem ha.1 hb.1, by
        rw [MulOpposite.unop_add, map_add, entry_def, LinearMap.add_apply, Finsupp.add_apply,
          ← entry_def, ← entry_def, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨I.zero_mem, by rw [MulOpposite.unop_zero, map_zero]; rfl⟩
      smul_mem' := fun c z hz => ⟨I.smul_mem c hz.1, by
        rw [smul_eq_mul, hrow c z hz.1, hz.2, zero_mul]⟩ }
  obtain ⟨z₁, hz₁I, hz₁⟩ := hPk
  refine ⟨M, fun z hz => hz.1, fun h => hz₁ (h ▸ hz₁I : z₁ ∈ M).2, fun M' hMM' hM'I => ?_⟩
  by_cases hle : M' ≤ M
  · exact Or.inl (le_antisymm hle hMM')
  · obtain ⟨a, haM', haM⟩ := Set.not_subset.mp hle
    have haI := hM'I haM'
    have ha0 : entry (toEnd a.unop) i k ≠ 0 := fun h => haM ⟨haI, h⟩
    refine Or.inr (le_antisymm hM'I fun b hb => ?_)
    set c := entry (toEnd b.unop) i k / entry (toEnd a.unop) i k
    have hdiff : b - MulOpposite.op (dk k c) * a ∈ M := by
      refine ⟨I.sub_mem hb (I.mul_mem_left _ haI), ?_⟩
      rw [MulOpposite.unop_sub, map_sub, entry_def, LinearMap.sub_apply, Finsupp.sub_apply,
        ← entry_def, ← entry_def, hrow _ _ haI, MulOpposite.unop_op, entry_dk_self,
        mul_div_cancel₀ _ ha0, sub_self]
    have := M'.add_mem (hMM' hdiff) (M'.mul_mem_left (MulOpposite.op (dk k c)) haM')
    rwa [sub_add_cancel] at this

end DartLean
