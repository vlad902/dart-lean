module

public import DartLean.Slop.Divisibility.AtomicClosureAtoms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Comaximal factorizations in Roitman's atomic closure `𝒜^∞(R)`

The Laurent-degree argument: in `𝒜(R; S)` (with `S` a set of nonunits) a factor `d` of an element
`c ∈ R` is a "Laurent monomial" `c₁ X^m`, and if `d` is *comaximal* with its cofactor
`z = c₂ X^{-m}` then, reading `α d + β z = 1` in degree `0`, every `s` with `mₛ ≠ 0` divides `1`.
So `m = 0`: comaximal factorizations of elements of `R` never leave `R`.  Iterating along the tower,
the same holds in `𝒜^∞(R)` (`exists_isCoprime_of_atomicClosure`).
-/

namespace DartLean
namespace Roitman

open MvPolynomial

section StepComax

variable {R : Type u} [CommRing R] [IsDomain R] {S : Set R}

omit [IsDomain R] in
theorem dvd_nfCoef {F : Finset S} {d e : S →₀ ℕ} {s : S} (hs : s ∈ F) (h : e s < d s) :
    (s : R) ∣ nfCoef R S F d e :=
  (dvd_pow_self (s : R) (by omega)).trans (Finset.dvd_prod_of_mem _ hs)

/-- **One step.**  If `d * z = c ∈ R` in `𝒜(R; S)` with `d, z` comaximal, then `d, z ∈ R` and
they are comaximal already in `R`. -/
theorem exists_isCoprime_of_step (hS : ∀ s : S, ¬ IsUnit (s : R)) {c : R} (hc : c ≠ 0)
    {d z : Step R S} (hdz : d * z = stepHom R S c) (hcop : IsCoprime d z) :
    ∃ d' z' : R, stepHom R S d' = d ∧ stepHom R S z' = z ∧ IsCoprime d' z' := by
  classical
  obtain ⟨α, β, hαβ⟩ := hcop
  have hαβ' : (α : StepFrac R S) * d + (β : StepFrac R S) * z = 1 := by
    have := congrArg Subtype.val hαβ
    push_cast at this
    exact this
  obtain ⟨a, gα, hα, kα⟩ := isStepNF_of_mem α.property
  obtain ⟨b, gβ, hβ, kβ⟩ := isStepNF_of_mem β.property
  have hstart : (d : StepFrac R S) * z * monGen R S 0 =
      algebraMap (StepPoly R S) (StepFrac R S) (monomial 0 c) := by
    rw [monGen_zero, mul_one]
    have := congrArg Subtype.val hdz
    push_cast at this
    rw [this, monomial_zero']
    rfl
  obtain ⟨d₁, e₁, d₂, e₂, F, c₁, c₂, hF₀, hd₁, hd₂, hd', hz', hsum, hprod, hn₁, hn₂⟩ :=
    exists_monomial_of_mul (a.support ∪ b.support) d.property z.property hc hstart
  rw [add_zero, zero_add] at hsum
  have haF : a.support ⊆ F := Finset.subset_union_left.trans hF₀
  have hbF : b.support ⊆ F := Finset.subset_union_right.trans hF₀
  -- the polynomial identity `X^D (α d + β z) = X^D`
  set D : S →₀ ℕ := a + d₁ + b + d₂ with hD
  have key : gα * monomial (e₁ + (b + d₂)) c₁ + gβ * monomial (e₂ + (a + d₁)) c₂ =
      monomial D 1 := by
    refine IsFractionRing.injective (StepPoly R S) (StepFrac R S) ?_
    have hm₁ : (monomial (e₁ + (b + d₂)) c₁ : StepPoly R S) =
        monomial e₁ c₁ * monomial (b + d₂) 1 := by rw [monomial_mul_monomial, mul_one]
    have hm₂ : (monomial (e₂ + (a + d₁)) c₂ : StepPoly R S) =
        monomial e₂ c₂ * monomial (a + d₁) 1 := by rw [monomial_mul_monomial, mul_one]
    rw [map_add, map_mul, map_mul, hm₁, hm₂, map_mul, map_mul, ← hα, ← hβ, ← hd', ← hz']
    have hmg : ∀ e : S →₀ ℕ, algebraMap (StepPoly R S) (StepFrac R S) (monomial e 1) =
        monGen R S e := fun _ ↦ rfl
    rw [hmg, hmg, hmg, hD, monGen_add, monGen_add, monGen_add, monGen_add, monGen_add]
    linear_combination (monGen R S a * monGen R S d₁ * monGen R S b * monGen R S d₂) * hαβ'
  have hcoef := congrArg (fun g : StepPoly R S ↦ g.coeff D) key
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_monomial', coeff_mul_monomial',
    coeff_monomial] at hcoef
  simp only [eq_self, ↓reduceIte] at hcoef
  by_cases hall : ∀ s ∈ F, d₁ s = e₁ s
  · have h1 : ∀ s, d₁ s = e₁ s := by
      intro s
      by_cases hs : s ∈ F
      · exact hall s hs
      · have hd1 : d₁ s = 0 := by
          by_contra h0
          exact hs (hd₁ (Finsupp.mem_support_iff.mpr h0))
        have hd2 : d₂ s = 0 := by
          by_contra h0
          exact hs (hd₂ (Finsupp.mem_support_iff.mpr h0))
        have := congrArg (fun t ↦ t s) hsum
        simp only [Finsupp.add_apply, hd1, hd2] at this
        omega
    have he₁ : e₁ = d₁ := Finsupp.ext fun s ↦ (h1 s).symm
    have he₂ : e₂ = d₂ := by
      refine Finsupp.ext fun s ↦ ?_
      have := congrArg (fun t ↦ t s) hsum
      simp only [Finsupp.add_apply, ← h1 s] at this
      omega
    subst he₁
    subst he₂
    refine ⟨c₁, c₂, Subtype.ext (eq_baseHom_of_mul_monGen hd').symm,
      Subtype.ext (eq_baseHom_of_mul_monGen hz').symm, ?_⟩
    have hle₁ : e₁ + (b + e₂) ≤ D :=
      Finsupp.le_def.mpr fun s ↦ by simp only [hD, Finsupp.add_apply]; omega
    have hle₂ : e₂ + (a + e₁) ≤ D :=
      Finsupp.le_def.mpr fun s ↦ by simp only [hD, Finsupp.add_apply]; omega
    have hs₁ : D - (e₁ + (b + e₂)) = a := by
      ext s; simp only [hD, Finsupp.add_apply, Finsupp.tsub_apply]; omega
    have hs₂ : D - (e₂ + (a + e₁)) = b := by
      ext s; simp only [hD, Finsupp.add_apply, Finsupp.tsub_apply]; omega
    simp only [hle₁, hle₂, ↓reduceIte, hs₁, hs₂] at hcoef
    exact ⟨_, _, hcoef⟩
  · exfalso
    push Not at hall
    obtain ⟨s, hsF, hsne⟩ := hall
    have hss := congrArg (fun t ↦ t s) hsum
    simp only [Finsupp.add_apply] at hss
    refine hS s (isUnit_of_dvd_one ?_)
    rw [← hcoef]
    rcases lt_or_gt_of_ne hsne with hlt | hlt
    · -- `d₁ s < e₁ s`, so `d₂ s > e₂ s`
      refine dvd_add ?_ ?_
      · split_ifs with hle
        · refine Dvd.dvd.mul_right ((dvd_nfCoef (hs := haF ?_) ?_).trans (kα F haF _)) _
          · have := Finsupp.le_def.mp hle s
            simp only [hD, Finsupp.add_apply] at this
            exact Finsupp.mem_support_iff.mpr (by omega)
          · have := Finsupp.le_def.mp hle s
            simp only [hD, Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢
            omega
        · exact dvd_zero _
      · split_ifs
        · exact Dvd.dvd.mul_left ((dvd_nfCoef hsF (by omega)).trans hn₂) _
        · exact dvd_zero _
    · refine dvd_add ?_ ?_
      · split_ifs
        · exact Dvd.dvd.mul_left ((dvd_nfCoef hsF (by omega)).trans hn₁) _
        · exact dvd_zero _
      · split_ifs with hle
        · refine Dvd.dvd.mul_right ((dvd_nfCoef (hs := hbF ?_) ?_).trans (kβ F hbF _)) _
          · have := Finsupp.le_def.mp hle s
            simp only [hD, Finsupp.add_apply] at this
            exact Finsupp.mem_support_iff.mpr (by omega)
          · have := Finsupp.le_def.mp hle s
            simp only [hD, Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢
            omega
        · exact dvd_zero _

end StepComax

section ColimitComax

variable (R : Type u) [CommRing R] [IsDomain R]

/-- Comaximal factorizations of elements of `R` at a finite stage of the tower come from `R`. -/
theorem exists_isCoprime_stage (k : ℕ) {c : Stage R 0} (hc : c ≠ 0) {d z : Stage R k}
    (hdz : d * z = stageMap R 0 k (Nat.zero_le k) c) (hcop : IsCoprime d z) :
    ∃ d' z' : Stage R 0, stageMap R 0 k (Nat.zero_le k) d' = d ∧
      stageMap R 0 k (Nat.zero_le k) z' = z ∧ IsCoprime d' z' := by
  induction k with
  | zero =>
    exact ⟨d, z, by rw [stageMap_self]; rfl, by rw [stageMap_self]; rfl, hcop⟩
  | succ k ih =>
    rw [stageMap_succ R 0 k (Nat.zero_le k) (Nat.zero_le _), RingHom.comp_apply] at hdz
    have hc' : stageMap R 0 k (Nat.zero_le k) c ≠ 0 := fun h0 ↦
      hc (stageMap_injective R 0 k _ (by rw [h0, map_zero]))
    obtain ⟨d₀, z₀, hd₀, hz₀, hcop₀⟩ := exists_isCoprime_of_step (S := Red (Stage R k))
      (fun s ↦ not_isUnit_of_mem_red s.property) hc' hdz hcop
    have hdz₀ : d₀ * z₀ = stageMap R 0 k (Nat.zero_le k) c := by
      refine stageHom_injective R k ?_
      rw [map_mul]
      exact (congrArg₂ (· * ·) hd₀ hz₀).trans hdz
    obtain ⟨d', z', hd', hz', hcop'⟩ := ih hdz₀ hcop₀
    refine ⟨d', z', ?_, ?_, hcop'⟩
    · rw [stageMap_succ R 0 k (Nat.zero_le k) (Nat.zero_le _), RingHom.comp_apply, hd']
      exact hd₀
    · rw [stageMap_succ R 0 k (Nat.zero_le k) (Nat.zero_le _), RingHom.comp_apply, hz']
      exact hz₀

/-- **Comaximal factors of elements of `R` in `𝒜^∞(R)` lie in `R`**, and are comaximal there. -/
theorem exists_isCoprime_of_atomicClosure {c : R} (hc : c ≠ 0) {d z : AtomicClosure R}
    (hdz : d * z = toAtomicClosure R c) (hcop : IsCoprime d z) :
    ∃ d' z' : R, toAtomicClosure R d' = d ∧ toAtomicClosure R z' = z ∧ IsCoprime d' z' := by
  obtain ⟨α, β, hαβ⟩ := hcop
  obtain ⟨i₁, d₀, rfl⟩ := exists_of R d
  obtain ⟨i₂, z₀, rfl⟩ := exists_of R z
  obtain ⟨i₃, α₀, rfl⟩ := exists_of R α
  obtain ⟨i₄, β₀, rfl⟩ := exists_of R β
  set k := max (max i₁ i₂) (max i₃ i₄) with hk
  have h₁ : i₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : i₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : i₃ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : i₄ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  set D := stageMap R i₁ k h₁ d₀
  set Z := stageMap R i₂ k h₂ z₀
  have hD : ofStage R k D = ofStage R i₁ d₀ := ofStage_stageMap ..
  have hZ : ofStage R k Z = ofStage R i₂ z₀ := ofStage_stageMap ..
  have hDZ : D * Z = stageMap R 0 k (Nat.zero_le k) ((stageZeroEquiv R).symm c) := by
    refine ofStage_injective R k ?_
    rw [map_mul, hD, hZ, hdz, ofStage_stageMap]
    rfl
  have hcopk : IsCoprime D Z := by
    refine ⟨stageMap R i₃ k h₃ α₀, stageMap R i₄ k h₄ β₀, ofStage_injective R k ?_⟩
    rw [map_add, map_mul, map_mul, hD, hZ, ofStage_stageMap, ofStage_stageMap, map_one, hαβ]
  have hc0 : (stageZeroEquiv R).symm c ≠ 0 := by simpa using hc
  obtain ⟨d', z', hd', hz', hcop'⟩ := exists_isCoprime_stage R k hc0 hDZ hcopk
  refine ⟨d', z', ?_, ?_, hcop'⟩
  · rw [← hD, ← hd', ofStage_stageMap]; rfl
  · rw [← hZ, ← hz', ofStage_stageMap]; rfl

end ColimitComax

end Roitman
end DartLean
