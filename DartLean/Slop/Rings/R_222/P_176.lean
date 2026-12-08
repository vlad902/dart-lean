module

public import DartLean.Slop.Rings.R_222.MatrixUnits
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_176.P_176

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222` is left semi-Noetherian (`PROP_000176`)

The entry-wise argument of `P_176_left_R_176` works verbatim in `R_222 = ℚ·1 + I`: for a left
ideal `N ≠ 0` fix a column `j` and let `k` be the *greatest* row with `y_{kj} ≠ 0` for some
`y ∈ N`.  Then `M = {y ∈ N | y_{kj} = 0}` is a left ideal (`(c y)_{kj} = c_{kk} y_{kj}`) and is a
maximal submodule of `N`: if `a ∈ M' ∖ M` then every `b ∈ N` is
`(b - (t E_{kk}) a) + (t E_{kk}) a` with `t = b_{kj}/a_{kj}`.  The only ring elements used are the
scaled matrix units `t E_{kk}`, which lie in `I ⊆ R_222`.

(DART's informal proof instead splits on `L ⊆ I` and uses the chain description of left ideals in
`I`; the entry-wise route avoids that.) -/

open R_222.SemiNA R_176 in
/-- **`RING_000222` is left semi-Noetherian.** -/
@[dart_ring_property]
theorem P_176_left_R_222 : P_176.left R_222 := by
  intro N hN
  obtain ⟨y₀, hy₀N, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨k₀, j, hk₀⟩ := exists_entry_ne_zero hy₀
  classical
  let P : ℕ → Prop := fun k => ∃ y ∈ N, entry (R_222.toEnd y) k j ≠ 0
  have hk₀j : k₀ ≤ j := not_lt.mp fun h => hk₀ (entry_eq_zero y₀ h)
  set k := Nat.findGreatest P j with hk
  have hPk : P k := Nat.findGreatest_spec hk₀j ⟨y₀, hy₀N, hk₀⟩
  have hgt : ∀ y ∈ N, ∀ m, k < m → entry (R_222.toEnd y) m j = 0 := by
    intro y hy m hm
    by_contra hne
    rcases le_or_gt m j with hmj | hmj
    · exact Nat.findGreatest_is_greatest hm hmj ⟨y, hy, hne⟩
    · exact hne (entry_eq_zero y hmj)
  have hrow : ∀ (c : R_222) (y : R_222), y ∈ N →
      entry (R_222.toEnd (c * y)) k j = entry (R_222.toEnd c) k k * entry (R_222.toEnd y) k j := by
    intro c y hy
    rw [map_mul]
    refine entry_mul_single_term _ _ fun m hmk => ?_
    rcases lt_or_gt_of_ne hmk with h | h
    · exact Or.inl (entry_eq_zero c h)
    · exact Or.inr (hgt y hy m h)
  let M : Ideal R_222 :=
    { carrier := {y | y ∈ N ∧ entry (R_222.toEnd y) k j = 0}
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
    have ha0 : entry (R_222.toEnd a) k j ≠ 0 := fun h => haM ⟨haN, h⟩
    refine Or.inr (le_antisymm hM'N fun b hb => ?_)
    set c := entry (R_222.toEnd b) k j / entry (R_222.toEnd a) k j
    have hdiff : b - ek k c * a ∈ M := by
      refine ⟨N.sub_mem hb (N.mul_mem_left _ haN), ?_⟩
      rw [map_sub, entry_def, LinearMap.sub_apply, Finsupp.sub_apply, ← entry_def, ← entry_def,
        hrow _ _ haN, entry_ek_self, div_mul_cancel₀ _ ha0, sub_self]
    have := M'.add_mem (hMM' hdiff) (M'.mul_mem_left (ek k c) haM')
    rwa [sub_add_cancel] at this

end DartLean
