module

public import DartLean.Slop.Rings.R_145.Mod
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

noncomputable section

namespace DartLean

variable {prm : R_145.Param}

open TrivSqZeroExt

/-! # `RING_000145` has zero socle (`PROP_000100` fails)

`R_145 = T(R_144, E)`, `E = Q/S_ℳ`.  No nonzero ideal is minimal: for `0 ≠ r ∈ R_145`,

* if `r = (a, e)` with `a ≠ 0`, then `0 ≠ (x, 0)·r` and `r ∉ R·(x, 0)·r`, since otherwise
  `c x a = a` makes `x` a unit;
* if `r = (0, e)` with `e = [q] ≠ 0`, i.e. `v₁(q) < 0`, pick `b = x^{1/(k+1)} ∈ ℳ` with
  `v₁(b) < -v₁(q)`, so that `b e ≠ 0`; and `e ∉ R_144·b e`, because `c b e = e` gives
  `(1 - c b) e = 0` with `1 - c b ∉ ℳ`, and elements outside `ℳ` act injectively on `E`.

So the ideal lattice has no atoms and the socle is `0`. -/

namespace R_145

/-- Elements of `R_144` outside `ℳ` act injectively on `Q/S_ℳ`. -/
theorem eq_zero_of_smul_eq_zero {s : R_144 prm} (hs : s ∉ M144 prm) {m : Mod145 prm} (h : s • m = 0)
    :
    m = 0 := by
  obtain ⟨q, rfl⟩ := mk145_surjective m
  rw [mk145_smul, mk145_eq_zero_iff, mem_Sloc145_iff, map_mul, L145_algebraMap, mem_D144₁,
    AddValuation.map_mul, v144_incl_eq_zero_of_notMem_M144 hs, zero_add] at h
  rw [mk145_eq_zero_iff, mem_Sloc145_iff, mem_D144₁]
  exact h

/-- Every nonzero element of `Q/S_ℳ` survives multiplication by some element of `ℳ`. -/
theorem exists_mem_M144_smul_ne_zero {m : Mod145 prm} (hm : m ≠ 0) : ∃ b ∈ M144 prm, b • m ≠ 0 := by
  obtain ⟨q, rfl⟩ := mk145_surjective m
  have hLq : L145 prm q ≠ 0 := fun h =>
    hm (by rw [L145_injective (h.trans (map_zero (L145 prm)).symm), mk145_zero])
  have hnot : L145 prm q ∉ D144₁ := fun h =>
    hm ((mk145_eq_zero_iff q).mpr ((mem_Sloc145_iff q).mpr h))
  rw [mem_D144₁_iff_order hLq, not_le] at hnot
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hnot)
  have hb0 : xrootR prm k ≠ 0 := fun h => xroot_ne_zero k (by rw [← incl144_xrootR, h, map_zero])
  have hord : (incl144 prm (xrootR prm k)).order = 1 / ((k : ℚ) + 1) := by
    rw [incl144_xrootR, xroot, HahnSeries.order_single one_ne_zero]
  refine ⟨xrootR prm k, (mem_M144_iff_ord1 hb0).mpr (by rw [ord1, hord]; positivity), ?_⟩
  rw [mk145_smul, Ne, mk145_eq_zero_iff, mem_Sloc145_iff, map_mul, L145_algebraMap,
    mem_D144₁_iff_order (mul_ne_zero (incl144_ne_zero hb0) hLq),
    HahnSeries.order_mul (incl144_ne_zero hb0) hLq, hord, not_le]
  linarith

theorem snd_mul_inr (c : R_145 prm) (n : Mod145 prm) :
    TrivSqZeroExt.snd (c * (show (R_145 prm) from inr n)) = TrivSqZeroExt.fst c • n := by
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, MulOpposite.op_zero,
      zero_smul,
    add_zero]

/-- Every nonzero element `r` has a multiple `s r ≠ 0` not generating `r` back. -/
theorem exists_mul_ne_zero_notMem_span {r : R_145 prm} (hr : r ≠ 0) :
    ∃ s : R_145 prm, s * r ≠ 0 ∧ r ∉ Ideal.span {s * r} := by
  by_cases ha : TrivSqZeroExt.fst r = 0
  · have hrm : r = inr (TrivSqZeroExt.snd r) := TrivSqZeroExt.ext (by simpa using ha) rfl
    set m := TrivSqZeroExt.snd r with hm
    have hm0 : m ≠ 0 := fun h => hr (by rw [hrm, h, inr_zero])
    obtain ⟨b, hbM, hbm⟩ := exists_mem_M144_smul_ne_zero hm0
    refine ⟨inl b, ?_, ?_⟩
    · rw [hrm, inl_mul_inr]
      exact fun h => hbm (by simpa using congrArg TrivSqZeroExt.snd h)
    · intro hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have h2 := congrArg TrivSqZeroExt.snd hc
      rw [hrm, inl_mul_inr, snd_mul_inr, TrivSqZeroExt.snd_inr, smul_smul] at h2
      have h3 : (1 - TrivSqZeroExt.fst c * b) • m = 0 := by
        rw [sub_smul, one_smul, h2, sub_self]
      refine hm0 (eq_zero_of_smul_eq_zero (fun h1 => ?_) h3)
      have : (1 : R_144 prm) ∈ M144 prm := by
        have := (M144 prm).add_mem h1 ((M144 prm).mul_mem_left (TrivSqZeroExt.fst c) hbM)
        rwa [sub_add_cancel] at this
      exact M144_isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  · refine ⟨inl (x_R144 prm), fun h => ?_, fun hmem => ?_⟩
    · have := congrArg TrivSqZeroExt.fst h
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] at this
      exact ha ((mul_eq_zero.mp this).resolve_left x_R144_ne_zero)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have h2 := congrArg TrivSqZeroExt.fst hc
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, ← mul_assoc]
        at h2
      have h3 : TrivSqZeroExt.fst c * x_R144 prm = 1 := by
        have h4 : (TrivSqZeroExt.fst c * x_R144 prm) * TrivSqZeroExt.fst r =
            1 * TrivSqZeroExt.fst r := by rw [one_mul, h2]
        exact mul_right_cancel₀ ha h4
      exact R_144_x_not_isUnit (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h3))

/-- The ideal lattice of `R_145` has no atoms. -/
theorem not_isAtom (p : Ideal (R_145 prm)) : ¬ IsAtom p := by
  intro hp
  obtain ⟨r, hrp, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  obtain ⟨s, hsr, hnot⟩ := exists_mul_ne_zero_notMem_span hr0
  have hle : Ideal.span {s * r} ≤ p :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (p.mul_mem_left s hrp))
  have hlt : Ideal.span {s * r} < p := lt_of_le_of_ne hle (fun h => hnot (h ▸ hrp))
  exact hsr (Ideal.span_singleton_eq_bot.mp (hp.2 _ hlt))

theorem socle_eq_bot : Ring.socle (R_145 prm) = ⊥ := by
  rw [socle_eq_sSup_atoms]
  have : {p : Ideal (R_145 prm) | IsAtom p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => not_isAtom p hp
  rw [this, sSup_empty]

end R_145

/-- `R_145` has zero (left) socle. -/
@[dart_ring_property]
theorem not_P_100_left_R_145 (prm : R_145.Param) : ¬ P_100.left (R_145 prm) := fun h => h
    R_145.socle_eq_bot

/-- **`RING_000145` has zero right socle** (`PROP_000100`, DART side `3`). -/
@[dart_ring_property]
theorem not_P_100_right_R_145 (prm : R_145.Param) : ¬ P_100.right (R_145 prm) := fun h =>
  not_P_100_left_R_145 prm
    ((RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h)

end DartLean
