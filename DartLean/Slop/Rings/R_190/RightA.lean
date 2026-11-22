module

public import DartLean.Slop.Rings.R_190.Degree

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-! # Right multiplication by `a` on the normal form of `RING_000190`

`ρa190` is the operator "append `a`" on normal-form words: a word ending in `a` dies
(`a s a = 0`), a word `w b · s` survives exactly when `s = X⁻ʲ` and `w β_j` is a good word
(`b X⁻ʲ a = β_j`, `b q a = 0` for the other `q ∈ S`), and the empty word `c` becomes `c a`.
It commutes with the left action (`rhoR_190_comm_ρa190`), so `evL (x a) = ρa190 (evL x)`
(`evL_mul_a_190`).  Since it is injective on surviving words, the left annihilator `l(a)` is
spanned by the words that `ρa190` kills (`surv190_eq_none_of_mul_a`). -/

open Classical in
/-- Where a basis word goes under right multiplication by `a` (if it survives). -/
noncomputable def surv190 (prm : R_190.Param) : Idx190 prm → Option (Idx190 prm)
  | none => some (some (true, nilGL190, false, one_S190 prm))
  | some (_, _, false, _) => none
  | some (ε, l, true, s) =>
      match blockIdx190 s with
      | none => none
      | some j =>
          if h : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j]) then
            some (some (ε, ⟨l.val ++ [j], h⟩, false, one_S190 prm))
          else none

/-- Target family of `ρa190`. -/
noncomputable def tgtA190 (ω : Idx190 prm) : RatFunc ℚ →ₗ[ℚ] (W190 prm) :=
  match (surv190 prm) ω with
  | some ω' => Finsupp.lsingle ω'
  | none => 0

/-- Right multiplication by `a`, on normal forms. -/
noncomputable def ρa190 (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) := Finsupp.lsum ℚ tgtA190

theorem ρa190_single (ω : Idx190 prm) (c : RatFunc ℚ) :
    ρa190 prm (Finsupp.single ω c) = tgtA190 ω c :=
  Finsupp.lsum_single (S := ℚ) tgtA190 ω c

theorem tgtA190_of_surv {ω ω' : Idx190 prm} (h : surv190 prm ω = some ω') (c : RatFunc ℚ) :
    tgtA190 ω c = Finsupp.single ω' c := by
  rw [tgtA190, h]; rfl

theorem tgtA190_of_not_surv {ω : Idx190 prm} (h : surv190 prm ω = none) (c : RatFunc ℚ) :
    tgtA190 ω c = 0 := by
  rw [tgtA190, h]; rfl

theorem surv190_false (ε : Bool) (l : GL190) (s : SIdx190 prm) :
    surv190 prm (some (ε, l, false, s)) = none := rfl

theorem surv190_true_none {ε : Bool} {l : GL190} {s : SIdx190 prm} (hs : blockIdx190 s = none) :
    surv190 prm (some (ε, l, true, s)) = none := by
  simp [surv190, hs]

theorem surv190_true_some {ε : Bool} {l : GL190} {s : SIdx190 prm} {j : ℕ}
    (hs : blockIdx190 s = some j) (h : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])) :
    surv190 prm (some (ε, l, true, s)) = some (some (ε, ⟨l.val ++ [j], h⟩, false, one_S190 prm)) := by
  simp only [surv190, hs]
  rw [dite_eq_left h]

theorem surv190_true_bad {ε : Bool} {l : GL190} {s : SIdx190 prm} {j : ℕ}
    (hs : blockIdx190 s = some j) (h : ¬ ((∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j]))) :
    surv190 prm (some (ε, l, true, s)) = none := by
  simp only [surv190, hs]
  rw [dite_eq_right h]

/-- Goodness passes to infixes. -/
theorem good_of_infix_190 {l l' : List ℕ} (h : l <:+: l')
    (hg : (∀ i ∈ l', 0 < i) ∧ ¬ BadL190 l') : (∀ i ∈ l, 0 < i) ∧ ¬ BadL190 l :=
  ⟨fun i hi => hg.1 i (h.subset hi), fun hb => hg.2 (hb.mono h)⟩

theorem ρa190_comm_alpha (prm : R_190.Param) : ρa190 prm ∘ₗ (alphaOp190 prm) = alphaOp190 prm ∘ₗ (ρa190 prm) := by
  classical
  refine Finsupp.lhom_ext fun ω c => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, ρa190_single, alphaOp190_single]
  rcases ω with _ | ⟨ε, l, δ, s⟩
  · rw [tgtA190_of_surv rfl, alphaOp_true_190]
    simp only [alphaTgt190]
    rw [map_lsumOf190, lsumOf190_eq_zero (fun t => by
      rw [ρa190_single, tgtA190_of_not_surv (surv190_false _ _ _)])]
    rfl
  · cases ε
    · simp only [alphaTgt190, mu1Of190_apply, map_smul]
      cases δ
      · rw [ρa190_single, tgtA190_of_not_surv (surv190_false _ _ _),
          tgtA190_of_not_surv (surv190_false _ _ _), map_zero, smul_zero]
      · rcases hs : blockIdx190 s with _ | j
        · rw [ρa190_single, tgtA190_of_not_surv (surv190_true_none hs),
            tgtA190_of_not_surv (surv190_true_none hs), map_zero, smul_zero]
        · by_cases hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])
          · rw [ρa190_single, tgtA190_of_surv (surv190_true_some hs hg),
              tgtA190_of_surv (surv190_true_some hs hg), alphaOp_false_190,
              ← single_algebraMap_190]
          · rw [ρa190_single, tgtA190_of_not_surv (surv190_true_bad hs hg),
              tgtA190_of_not_surv (surv190_true_bad hs hg), map_zero, smul_zero]
    · simp only [alphaTgt190, LinearMap.zero_apply, map_zero]
      cases δ
      · rw [tgtA190_of_not_surv (surv190_false _ _ _), map_zero]
      · rcases hs : blockIdx190 s with _ | j
        · rw [tgtA190_of_not_surv (surv190_true_none hs), map_zero]
        · by_cases hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])
          · rw [tgtA190_of_surv (surv190_true_some hs hg), alphaOp_true_190]
          · rw [tgtA190_of_not_surv (surv190_true_bad hs hg), map_zero]

theorem ρa190_comm_beta (prm : R_190.Param) : ρa190 prm ∘ₗ (betaOp190 prm) = betaOp190 prm ∘ₗ (ρa190 prm) := by
  classical
  refine Finsupp.lhom_ext fun ω c => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, ρa190_single]
  rcases ω with _ | ⟨ε, l, δ, s⟩
  · rw [tgtA190_of_surv rfl, betaOp_true_190, betaOp190_single]
    simp only [betaTgt190]
    rw [map_lsumOf190]
    refine congrArg (fun g => lsumOf190 g c) (funext fun t => ?_)
    rw [ρa190_single]
    rcases hs : blockIdx190 t with _ | j
    · rw [tgtA190_of_not_surv (surv190_true_none hs)]; rfl
    · have hj := blockIdx190_pos hs
      have hg : (∀ i ∈ nilGL190.val ++ [j], 0 < i) ∧ ¬ BadL190 (nilGL190.val ++ [j]) :=
        ⟨by simp [nilGL190]; omega, by simpa [nilGL190] using not_badL190_singleton j⟩
      have hg' : (∀ i ∈ j :: nilGL190.val, 0 < i) ∧ ¬ BadL190 (j :: nilGL190.val) :=
        ⟨by simp [nilGL190]; omega, by simpa [nilGL190] using not_badL190_singleton j⟩
      rw [tgtA190_of_surv (surv190_true_some hs hg), Option.elim_some, consW190_of_ok prm hg']
      rfl
  · cases ε
    · rw [betaOp_false_190, map_zero]
      cases δ
      · rw [tgtA190_of_not_surv (surv190_false _ _ _), map_zero]
      · rcases hs : blockIdx190 s with _ | j
        · rw [tgtA190_of_not_surv (surv190_true_none hs), map_zero]
        · by_cases hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])
          · rw [tgtA190_of_surv (surv190_true_some hs hg), betaOp_false_190]
          · rw [tgtA190_of_not_surv (surv190_true_bad hs hg), map_zero]
    · rw [betaOp_true_190, map_lsumOf190]
      cases δ
      · rw [tgtA190_of_not_surv (surv190_false _ _ _), map_zero, lsumOf190_eq_zero]
        · rfl
        · intro t
          rcases blockIdx190 t with _ | j'
          · exact map_zero _
          · simp only [Option.elim_some]
            rw [consW190]
            split_ifs
            · rw [ρa190_single, tgtA190_of_not_surv (surv190_false _ _ _)]
            · exact map_zero _
      · rcases hs : blockIdx190 s with _ | j
        · rw [tgtA190_of_not_surv (surv190_true_none hs), map_zero, lsumOf190_eq_zero]
          · rfl
          · intro t
            rcases blockIdx190 t with _ | j'
            · exact map_zero _
            · simp only [Option.elim_some]
              rw [consW190]
              split_ifs
              · rw [ρa190_single, tgtA190_of_not_surv (surv190_true_none hs)]
              · exact map_zero _
        · by_cases hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])
          · rw [tgtA190_of_surv (surv190_true_some hs hg), betaOp_true_190]
            refine congrArg (fun g => lsumOf190 g c) (funext fun t => ?_)
            rcases blockIdx190 t with _ | j'
            · exact map_zero _
            · simp only [Option.elim_some]
              by_cases g1 : (∀ i ∈ j' :: (l.val ++ [j]), 0 < i) ∧ ¬ BadL190 (j' :: (l.val ++ [j]))
              · have g0 : (∀ i ∈ j' :: l.val, 0 < i) ∧ ¬ BadL190 (j' :: l.val) :=
                  good_of_infix_190 (List.IsPrefix.isInfix ⟨[j], by simp⟩) g1
                have g2 : (∀ i ∈ (⟨j' :: l.val, g0⟩ : GL190).val ++ [j], 0 < i) ∧
                    ¬ BadL190 ((⟨j' :: l.val, g0⟩ : GL190).val ++ [j]) := g1
                rw [consW190_of_ok prm g0, ρa190_single, tgtA190_of_surv (surv190_true_some hs g2)]
                rw [consW190_of_ok prm (l := ⟨l.val ++ [j], hg⟩) g1]
                rfl
              · rw [consW190_of_bad prm (m := ⟨l.val ++ [j], hg⟩) g1]
                rw [consW190]
                split_ifs with g0
                · have g2 : ¬ ((∀ i ∈ (⟨j' :: l.val, g0⟩ : GL190).val ++ [j], 0 < i) ∧
                      ¬ BadL190 ((⟨j' :: l.val, g0⟩ : GL190).val ++ [j])) := g1
                  rw [ρa190_single, tgtA190_of_not_surv (surv190_true_bad hs g2)]
                · exact map_zero _
          · rw [tgtA190_of_not_surv (surv190_true_bad hs hg), map_zero, lsumOf190_eq_zero]
            · rfl
            · intro t
              rcases blockIdx190 t with _ | j'
              · exact map_zero _
              · simp only [Option.elim_some]
                rw [consW190]
                split_ifs with g0
                · have g2 : ¬ ((∀ i ∈ (⟨j' :: l.val, g0⟩ : GL190).val ++ [j], 0 < i) ∧
                      ¬ BadL190 ((⟨j' :: l.val, g0⟩ : GL190).val ++ [j])) := fun h =>
                    hg (good_of_infix_190 (List.IsSuffix.isInfix ⟨[j'], by simp⟩) h)
                  rw [ρa190_single, tgtA190_of_not_surv (surv190_true_bad hs g2)]
                · exact map_zero _

theorem ρa190_comm_scal (prm : R_190.Param) (e : RatFunc ℚ) : ρa190 prm ∘ₗ (scalOp190 prm) e = scalOp190 prm e ∘ₗ (ρa190 prm) := by
  refine Finsupp.lhom_ext fun ω c => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply]
  change ρa190 prm (e • Finsupp.single ω c) = e • ρa190 prm (Finsupp.single ω c)
  rw [Finsupp.smul_single, ρa190_single, ρa190_single]
  rcases h : surv190 prm ω with _ | ω'
  · rw [tgtA190_of_not_surv h, tgtA190_of_not_surv h, smul_zero]
  · rw [tgtA190_of_surv h, tgtA190_of_surv h, Finsupp.smul_single]

theorem rhoR_190_comm_ρa190 (x : (R_190 prm)) : rhoR_190 prm x * ρa190 prm = ρa190 prm * rhoR_190 prm x := by
  have h : (Subring.centralizer {ρa190 prm}).comap (rhoR_190 prm) = ⊤ := by
    rw [eq_top_iff, ← R_190_gen, Subring.closure_le]
    have key : ∀ y : (R_190 prm), ρa190 prm * rhoR_190 prm y = rhoR_190 prm y * ρa190 prm →
        y ∈ (Subring.centralizer {ρa190 prm}).comap (rhoR_190 prm) := by
      intro y hy
      rw [Subring.mem_comap, Subring.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]; exact hy
    rintro x (⟨e, rfl⟩ | hx)
    · apply key; rw [rhoR_190_ιR]; exact ρa190_comm_scal prm e
    · rcases hx with rfl | rfl
      · apply key; rw [rhoR_190_a]; exact ρa190_comm_alpha prm
      · apply key; rw [rhoR_190_b]; exact ρa190_comm_beta prm
  have hx : x ∈ (Subring.centralizer {ρa190 prm}).comap (rhoR_190 prm) := by rw [h]; trivial
  rw [Subring.mem_comap, Subring.mem_centralizer_iff] at hx
  exact (hx (ρa190 prm) rfl).symm

/-- **`evL (x a) = ρa (evL x)`.** -/
theorem evL_mul_a_190 (x : (R_190 prm)) : evL_190 prm (x * a_R190 prm) = ρa190 prm (evL_190 prm x) := by
  have ha : evL_190 prm (a_R190 prm) = ρa190 prm (v0_190 prm) := by
    rw [evL_190_a, v0_190, ρa190_single, tgtA190_of_surv rfl]
  rw [evL_mul_190, ha, evL_190_apply, ← mul_apply_eq_comp, rhoR_190_comm_ρa190,
    mul_apply_eq_comp]

theorem surv190_eq_some {ω ω' : Idx190 prm} (h : surv190 prm ω = some ω') :
    (ω = none ∧ ω' = some (true, nilGL190, false, one_S190 prm)) ∨
    ∃ ε l s j hg, ω = some (ε, l, true, s) ∧ blockIdx190 s = some j ∧
      ω' = some (ε, (⟨l.val ++ [j], hg⟩ : GL190), false, one_S190 prm) := by
  rcases ω with _ | ⟨ε, l, δ, s⟩
  · left; exact ⟨rfl, (Option.some_inj.mp h).symm⟩
  · right
    cases δ
    · rw [surv190_false] at h; exact absurd h (by simp)
    · rcases hs : blockIdx190 s with _ | j
      · rw [surv190_true_none hs] at h; exact absurd h (by simp)
      · by_cases hg : (∀ i ∈ l.val ++ [j], 0 < i) ∧ ¬ BadL190 (l.val ++ [j])
        · rw [surv190_true_some hs hg] at h
          exact ⟨ε, l, s, j, hg, rfl, hs, (Option.some_inj.mp h).symm⟩
        · rw [surv190_true_bad hs hg] at h; exact absurd h (by simp)

theorem surv190_inj {ω₁ ω₂ ω' : Idx190 prm} (h₁ : surv190 prm ω₁ = some ω') (h₂ : surv190 prm ω₂ = some ω') :
    ω₁ = ω₂ := by
  rcases surv190_eq_some h₁ with ⟨rfl, rfl⟩ | ⟨ε, l, s, j, hg, rfl, hs, rfl⟩ <;>
    rcases surv190_eq_some h₂ with ⟨rfl, he⟩ | ⟨ε', l', s', j', hg', rfl, hs', he⟩
  · rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    have := congrArg Subtype.val he.2.1
    simp [nilGL190] at this
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    have := congrArg Subtype.val he.2.1
    simp [nilGL190] at this
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hl, -, -⟩ := he
    have hl' := congrArg Subtype.val hl
    simp only at hl'
    obtain ⟨hll, hjj⟩ := List.append_inj' hl' rfl
    simp only [List.cons.injEq, and_true] at hjj
    subst hjj
    have : l = l' := Subtype.ext hll
    subst this
    rw [blockIdx190_eq_some_190 hs, blockIdx190_eq_some_190 hs']

/-- **`l(a)` is spanned by the words `ρa190` kills**: if `x a = 0`, every word in the normal form
of `x` dies under right multiplication by `a`. -/
theorem surv190_eq_none_of_mul_a {x : (R_190 prm)} (hx : x * a_R190 prm = 0) {ω : Idx190 prm}
    (hω : ω ∈ (evL_190 prm x).support) : surv190 prm ω = none := by
  classical
  by_contra hne
  obtain ⟨ω', hω'⟩ := Option.ne_none_iff_exists'.mp hne
  have h0 : ρa190 prm (evL_190 prm x) = 0 := by rw [← evL_mul_a_190, hx, map_zero]
  have hc := congrArg (fun w => w ω') h0
  simp only [Finsupp.zero_apply] at hc
  rw [ρa190, Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ω] at hc
  · rw [tgtA190_of_surv hω', Finsupp.single_eq_same] at hc
    exact (Finsupp.mem_support_iff.mp hω) hc
  · intro ω'' _ hne'
    rcases h'' : surv190 prm ω'' with _ | ω'''
    · rw [tgtA190_of_not_surv h'', Finsupp.zero_apply]
    · rw [tgtA190_of_surv h'', Finsupp.single_apply]
      split_ifs with heq
      · subst heq; exact absurd (surv190_inj h'' hω') hne'
      · rfl
  · intro h; exact absurd hω h

/-! ### Words only grow on the left -/

/-- Indices whose word ends with the block list `l0`, with given `δ` and right coefficient. -/
def ExtSet190 (l0 : List ℕ) (δ0 : Bool) (s0 : SIdx190 prm) : Set (Idx190 prm) :=
  {ω | ∃ ε l, ω = some (ε, l, δ0, s0) ∧ l0 <:+ l.val}

/-- Normal forms supported on `ExtSet190`. -/
noncomputable def ExtSub190 (l0 : List ℕ) (δ0 : Bool) (s0 : SIdx190 prm) : Submodule ℚ (W190 prm) :=
  Finsupp.supported (RatFunc ℚ) ℚ (ExtSet190 l0 δ0 s0)

theorem single_mem_ExtSub190 (prm : R_190.Param) {l0 : List ℕ} {δ0 : Bool} {s0 : SIdx190 prm} {ε : Bool} {l : GL190}
    (h : l0 <:+ l.val) (c : RatFunc ℚ) :
    Finsupp.single (some (ε, l, δ0, s0)) c ∈ ExtSub190 l0 δ0 s0 :=
  Finsupp.single_mem_supported ℚ c ⟨ε, l, rfl, h⟩

theorem map_mem_ExtSub190 {l0 : List ℕ} {δ0 : Bool} {s0 : SIdx190 prm} {φ : W190 prm →ₗ[ℚ] (W190 prm)}
    (h : ∀ ε (l : GL190) c, l0 <:+ l.val →
      φ (Finsupp.single (some (ε, l, δ0, s0)) c) ∈ ExtSub190 l0 δ0 s0)
    {w : W190 prm} (hw : w ∈ ExtSub190 l0 δ0 s0) : φ w ∈ ExtSub190 l0 δ0 s0 := by
  have hw' := (Finsupp.mem_supported' ℚ w).mp hw
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ω hω => ?_
  obtain ⟨ε, l, rfl, hl⟩ : ω ∈ ExtSet190 l0 δ0 s0 := by
    by_contra hc; exact (Finsupp.mem_support_iff.mp hω) (hw' ω hc)
  exact h ε l _ hl

theorem rhoR_190_mem_ExtSub190 (l0 : List ℕ) (δ0 : Bool) (s0 : SIdx190 prm) (x : (R_190 prm)) {w : W190 prm}
    (hw : w ∈ ExtSub190 l0 δ0 s0) : rhoR_190 prm x w ∈ ExtSub190 l0 δ0 s0 := by
  classical
  let S : Subring (R_190 prm) :=
    { carrier := {x | ∀ w ∈ ExtSub190 l0 δ0 s0, rhoR_190 prm x w ∈ ExtSub190 l0 δ0 s0}
      mul_mem' := fun {x y} hx hy w hw => by
        rw [map_mul, mul_apply_eq_comp]; exact hx _ (hy w hw)
      one_mem' := fun w hw => by rw [map_one]; exact hw
      add_mem' := fun {x y} hx hy w hw => by
        rw [map_add, LinearMap.add_apply]; exact add_mem (hx w hw) (hy w hw)
      zero_mem' := fun w _ => by rw [map_zero]; exact Submodule.zero_mem _
      neg_mem' := fun {x} hx w hw => by
        rw [map_neg, LinearMap.neg_apply]; exact neg_mem (hx w hw) }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← R_190_gen, Subring.closure_le]
    rintro y (⟨e, rfl⟩ | hy)
    · intro w hw
      rw [rhoR_190_ιR]
      refine map_mem_ExtSub190 (fun ε l c hl => ?_) hw
      change e • Finsupp.single _ c ∈ _
      rw [Finsupp.smul_single]
      exact single_mem_ExtSub190 prm hl _
    · rcases hy with rfl | rfl
      · intro w hw
        rw [rhoR_190_a]
        refine map_mem_ExtSub190 (fun ε l c hl => ?_) hw
        cases ε
        · rw [alphaOp_false_190]; exact single_mem_ExtSub190 prm hl _
        · rw [alphaOp_true_190]; exact Submodule.zero_mem _
      · intro w hw
        rw [rhoR_190_b]
        refine map_mem_ExtSub190 (fun ε l c hl => ?_) hw
        cases ε
        · rw [betaOp_false_190]; exact Submodule.zero_mem _
        · rw [betaOp_true_190]
          refine lsumOf190_mem (fun t => ?_) c
          rcases blockIdx190 t with _ | j
          · exact Submodule.zero_mem _
          · simp only [Option.elim_some]
            rw [consW190]
            split_ifs with h
            · exact single_mem_ExtSub190 prm (hl.trans (List.suffix_cons j l.val)) _
            · exact Submodule.zero_mem _
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx w hw

end DartLean
