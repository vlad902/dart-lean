module

public import DartLean.Slop.Rings.R_79.Def

@[expose] public section

namespace DartLean

/-! # Normal-form bookkeeping for `RING_000079`

`cf x` is the vector of normal-form coefficients of `x` (Cohn's irreducible words are a
`ℤ`-basis, `CohnPres.ev`).  Multiplying `x` on both sides by words `P`, `X` such that every
`P ++ W ++ X` (`W` a word of `x`) is irreducible just concatenates (`cf_mon_mul_mul_mon`), and left
multiplication by a single generator only changes the first letter of a word
(`support_actw`). -/

namespace R_79

open CohnPres CohnNF

/-- The normal-form coefficients of `x`. -/
noncomputable def cf (x : R_79) : Mod 2 3 := (cohnPres_79.ev x : Mod 2 3)

theorem irr_of_mem {x : R_79} {W : List (CohnGen 2 3)} (h : W ∈ (cf x).support) : Irr W :=
  irr_of_mem_Nsub (cohnPres_79.ev x).property h

theorem cf_add (x y : R_79) : cf (x + y) = cf x + cf y := by
  simp [cf, cohnPres_79.ev_add]

theorem cf_zsmul (c : ℤ) (x : R_79) : cf (c • x) = c • cf x := by
  rw [cf, cf, cohnPres_79.ev_zsmul, Submodule.coe_smul]

theorem cf_sum {ι : Type*} (S : Finset ι) (f : ι → R_79) : cf (∑ i ∈ S, f i) = ∑ i ∈ S, cf (f i) := by
  simp [cf, cohnPres_79.ev_sum]

theorem cf_mon {l : List (CohnGen 2 3)} (hl : Irr l) : cf (cohnPres_79.mon l) = Finsupp.single l 1 :=
  cohnPres_79.ev_mon_of_irr hl

theorem cf_eq_zero_iff {x : R_79} : cf x = 0 ↔ x = 0 := by
  rw [cf, ZeroMemClass.coe_eq_zero, cohnPres_79.ev_eq_zero_iff (by norm_num) (by norm_num)]

theorem eq_sum (x : R_79) :
    x = ∑ W ∈ (cf x).support, cf x W • cohnPres_79.mon W :=
  cohnPres_79.ev_eq_sum (by norm_num) (by norm_num) x

/-- Concatenation with words on both sides. -/
theorem cf_mon_mul_mul_mon (P X : List (CohnGen 2 3)) (y : R_79)
    (h : ∀ W ∈ (cf y).support, Irr (P ++ W ++ X)) :
    cf (cohnPres_79.mon P * y * cohnPres_79.mon X) =
      Finsupp.mapDomain (fun W => P ++ W ++ X) (cf y) := by
  conv_lhs => rw [eq_sum y]
  rw [Finset.mul_sum, Finset.sum_mul, cf_sum, Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← cohnPres_79.mon_append, ← cohnPres_79.mon_append,
    cf_zsmul, cf_mon (h W hW), Finsupp.smul_single_one]

/-- The degree: the greatest length of a word of `x`. -/
noncomputable def dg (x : R_79) : ℕ := (cf x).support.sup List.length

theorem length_le_dg {x : R_79} {W : List (CohnGen 2 3)} (h : W ∈ (cf x).support) :
    W.length ≤ dg x := Finset.le_sup h

theorem mem_support_sum_single {ι : Type*} {S : Finset ι} {f : ι → List (CohnGen 2 3)}
    {Z : List (CohnGen 2 3)} (h : Z ∈ (∑ i ∈ S, Finsupp.single (f i) (1 : ℤ)).support) :
    ∃ i ∈ S, f i = Z := by
  have h' := Finsupp.mem_support_iff.1 h
  rw [Finsupp.finsetSum_apply] at h'
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact ⟨i, hi, (Finsupp.single_apply_ne_zero.1 hne).1.symm⟩

/-- Left multiplication by a generator only changes the first letter. -/
theorem support_actw (g : CohnGen 2 3) (h : CohnGen 2 3) (t : List (CohnGen 2 3))
    {Z : List (CohnGen 2 3)} (hZ : Z ∈ (actw g (h :: t)).support) :
    ∃ pre : List (CohnGen 2 3), pre.length ≤ 2 ∧ Z = pre ++ t := by
  rcases g with ⟨i, v⟩ | ⟨v, i⟩ <;> rcases h with ⟨j, w⟩ | ⟨w, j⟩
  · simp only [actw] at hZ
    exact ⟨[_, _], by simp, (Finset.mem_singleton.1 (Finsupp.support_single_subset hZ))⟩
  · simp only [actw] at hZ
    split_ifs at hZ with h1 h2
    · rcases Finset.mem_union.1 (Finsupp.support_sub hZ) with hh | hh
      · exact ⟨[], by simp, Finset.mem_singleton.1 (Finsupp.support_single_subset hh)⟩
      · obtain ⟨v', -, rfl⟩ := mem_support_sum_single hh
        exact ⟨[_, _], by simp, rfl⟩
    · rcases Finset.mem_union.1 (Finsupp.support_sub hZ) with hh | hh
      · simp at hh
      · obtain ⟨v', -, rfl⟩ := mem_support_sum_single hh
        exact ⟨[_, _], by simp, rfl⟩
    · exact ⟨[_, _], by simp, (Finset.mem_singleton.1 (Finsupp.support_single_subset hZ))⟩
  · simp only [actw] at hZ
    split_ifs at hZ with h1 h2
    · rcases Finset.mem_union.1 (Finsupp.support_sub hZ) with hh | hh
      · exact ⟨[], by simp, Finset.mem_singleton.1 (Finsupp.support_single_subset hh)⟩
      · obtain ⟨v', -, rfl⟩ := mem_support_sum_single hh
        exact ⟨[_, _], by simp, rfl⟩
    · rcases Finset.mem_union.1 (Finsupp.support_sub hZ) with hh | hh
      · simp at hh
      · obtain ⟨v', -, rfl⟩ := mem_support_sum_single hh
        exact ⟨[_, _], by simp, rfl⟩
    · exact ⟨[_, _], by simp, (Finset.mem_singleton.1 (Finsupp.support_single_subset hZ))⟩
  · simp only [actw] at hZ
    exact ⟨[_, _], by simp, (Finset.mem_singleton.1 (Finsupp.support_single_subset hZ))⟩

end R_79

end DartLean
