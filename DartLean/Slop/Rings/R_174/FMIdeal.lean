module

public import DartLean.Slop.Rings.R_173.Def
public import DartLean.Slop.Rings.R_174.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! `RING_000174 = RCFM_ω(ℚ)` is not simple: the matrices with finitely many nonzero entries form
a proper nonzero two-sided ideal of it.

`FM` is a left ideal of the whole column-finite ring `R_15` (`R_173FM_mul_mem_left`); the point
here is the *right*-hand absorption `FM · RCFM ⊆ FM`, which is exactly where row-finiteness of the
right factor is used: column `j` of `f g` is nonzero only if some row `k` of `g` with
`f e_k ≠ 0` has a nonzero entry in column `j`, and there are only finitely many such `k`, each
contributing finitely many `j`. -/

/-- **`FM · RCFM ⊆ FM`.**  (This fails for `f g` with `g` merely column-finite.) -/
theorem R_173FM_mul_mem_right {f g : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_173FM)
    (hg : g ∈ R_174Sub) : f * g ∈ R_173FM := by
  refine Set.Finite.subset (Set.Finite.biUnion hf fun k _ => hg k) ?_
  intro j hj
  by_contra hcon
  refine hj ?_
  rw [mul_apply_eq_comp]
  refine apply_eq_zero_of_forall_column f _ fun k hk => ?_
  by_contra hfk
  refine hcon (Set.mem_biUnion hfk ?_)
  change entry g k j ≠ 0
  rw [entry_def]
  exact Finsupp.mem_support_iff.mp hk

/-- `FM` as a two-sided ideal of `R_174 = RCFM_ω(ℚ)`. -/
noncomputable def R_174FMIdeal : TwoSidedIdeal R_174 :=
  TwoSidedIdeal.mk' {x : R_174 | R_174.toEnd x ∈ R_173FM}
    (by simpa only [Set.mem_ofPred_eq, map_zero] using R_173FM_zero_mem)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq, map_add] at *
      exact R_173FM_add_mem hx hy)
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq, map_neg] at *
      exact R_173FM_neg_mem hx)
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq, map_mul] at *
      exact R_173FM_mul_mem_left _ hy)
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq, map_mul] at *
      exact R_173FM_mul_mem_right hx y.property)

theorem mem_R_174FMIdeal {x : R_174} : x ∈ R_174FMIdeal ↔ R_174.toEnd x ∈ R_173FM :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem R_174FMIdeal_ne_bot : R_174FMIdeal ≠ ⊥ := by
  intro hbot
  set e : R_174 := ⟨rankOne 0 (Finsupp.single 0 (1 : ℚ)), rankOne_mem_R_174Sub 0 _⟩ with he
  have hmem : e ∈ R_174FMIdeal := mem_R_174FMIdeal.mpr (rankOne_mem_R_173FM 0 _)
  have he0 : e = 0 := (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
  have hz : rankOne (K := ℚ) 0 (Finsupp.single 0 (1 : ℚ)) = 0 := by
    have h : R_174.toEnd e = 0 := by rw [he0, map_zero]
    exact h
  exact Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp hz)

theorem R_174FMIdeal_ne_top : R_174FMIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : R_174) ∈ R_174FMIdeal := htop ▸ TwoSidedIdeal.mem_top _
  have hfin : {j : ℕ | (1 : Module.End ℚ (ℕ →₀ ℚ)) (Finsupp.single j (1 : ℚ)) ≠ 0}.Finite := by
    have h := mem_R_174FMIdeal.mp h1
    rwa [map_one] at h
  have huniv : {j : ℕ | (1 : Module.End ℚ (ℕ →₀ ℚ)) (Finsupp.single j (1 : ℚ)) ≠ 0} =
      Set.univ := by
    ext j
    simp only [Set.mem_ofPred_eq, one_apply_eq_self, Set.mem_univ, iff_true, ne_eq]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end DartLean
