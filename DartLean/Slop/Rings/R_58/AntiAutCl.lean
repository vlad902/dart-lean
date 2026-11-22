module

public import DartLean.Slop.Rings.R_58.AntiAutJ

@[expose] public section

namespace DartLean

/-! # The closure `Cl(d₀)` and its transport `Int(σ d₀)`

Input to the proof that `R_58` has no anti-automorphism.

* `cl_d₀`: for every `x ∈ R_58` there is a **least** idempotent `e` commuting with `d₀` such that
  `(1 − e) x = 0`: the coordinate projection onto the rows on which some column of a lift of `x`
  is nonzero.  (The idempotents commuting with `d₀` are the classes of coordinate projections,
  `exists_indicator_of_idempotent`.)
* `int_d`: transported by an anti-automorphism `σ`: for every `y` there is a least idempotent
  `p` commuting with `d = s d₀` such that `y (1 − p) = 0`. -/

namespace R_58

open LinearMap Submodule Module R_58 EndFinsupp

attribute [local instance] algebraQ

local notation "V" => (ℕ →₀ ℚ)

/-- Elements commuting with `d₀` commute with each other. -/
theorem commute_of_commute_d₀ {a b : R_58} (ha : Commute a d₀) (hb : Commute b d₀) :
    Commute a b := by
  obtain ⟨α, rfl⟩ := exists_diag_of_commute ha
  obtain ⟨β, rfl⟩ := exists_diag_of_commute hb
  change R_58.mk _ * R_58.mk _ = R_58.mk _ * R_58.mk _
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]

theorem commute_mk_diag_d₀ (a : ℕ → ℚ) : Commute (R_58.mk (diag a)) d₀ := by
  change R_58.mk _ * R_58.mk _ = R_58.mk _ * R_58.mk _
  rw [← map_mul, ← map_mul, D₀, ← map_mul, ← map_mul, mul_comm]

/-- The idempotents commuting with `d₀` are the classes of coordinate projections. -/
theorem exists_indicator_of_idempotent {e : R_58} (he : IsIdempotentElem e)
    (hc : Commute e d₀) : ∃ S : Set ℕ, e = R_58.mk (diag (S.indicator 1)) := by
  classical
  obtain ⟨a, rfl⟩ := exists_diag_of_commute hc
  have h1 : R_58.mk (diag (a * a)) = R_58.mk (diag a) := by rw [map_mul, map_mul]; exact he.eq
  rw [mk_eq_mk_iff, ← map_sub, hasFiniteRange_diag_iff] at h1
  refine ⟨{i | a i ≠ 0}, mk_diag_eq_mk_diag (h1.subset fun i hi => ?_)⟩
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.mul_apply, ne_eq] at hi ⊢
  by_cases h0 : a i = 0
  · exact absurd (by rw [Set.indicator_of_notMem (by simpa using h0), h0]) hi
  · rw [Set.indicator_of_mem (by simpa using h0), Pi.one_apply] at hi
    intro h
    rw [sub_eq_zero] at h
    have : a i = 1 := by
      have h2 : a i * (a i - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h0)
    exact hi this

theorem indicator_mul_self (S : Set ℕ) : S.indicator (1 : ℕ → ℚ) * S.indicator 1 =
    S.indicator 1 := by
  classical
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The closure `Cl(d₀)` (with `q = 1`). -/
theorem cl_d₀ (x : R_58) : ∃ e : R_58, IsIdempotentElem e ∧ Commute e d₀ ∧ (1 - e) * x = 0 ∧
    ∀ e' : R_58, IsIdempotentElem e' → Commute e' d₀ → (1 - e') * x = 0 → e * e' = e := by
  classical
  obtain ⟨X, rfl⟩ := mk_surjective' x
  set S : Set ℕ := {i | ∃ j, X (Finsupp.single j 1) i ≠ 0} with hS
  set χ : ℕ → ℚ := S.indicator 1 with hχ
  refine ⟨R_58.mk (diag χ), ?_, commute_mk_diag_d₀ χ, ?_, fun e' he' hc' hx' => ?_⟩
  · change R_58.mk _ * R_58.mk _ = R_58.mk _
    rw [← map_mul, ← map_mul, hχ, indicator_mul_self]
  · have h0 : diag (1 - χ) * X = 0 := by
      refine LinearMap.ext fun v => Finsupp.ext fun i => ?_
      rw [mul_apply_eq_comp, diag_apply, LinearMap.zero_apply, Finsupp.coe_zero,
        Pi.zero_apply]
      by_cases hi : i ∈ S
      · rw [Pi.sub_apply, hχ, Set.indicator_of_mem hi, Pi.one_apply, sub_self, zero_mul]
      · refine mul_eq_zero_of_right _ (apply_eq_zero_of_forall X v i fun j _ => ?_)
        rw [entry_def]
        by_contra hne
        exact hi ⟨j, hne⟩
    rw [← map_one R_58.mk, ← map_one diag, ← map_sub, ← map_sub, ← map_mul, h0, map_zero]
  · obtain ⟨S', rfl⟩ := exists_indicator_of_idempotent he' hc'
    rw [← map_one R_58.mk, ← map_one diag, ← map_sub, ← map_sub, ← map_mul,
      R_58.mk_eq_zero_iff, mem_R_58S] at hx'
    obtain ⟨R, hR⟩ := exists_le_supported_of_fg hx'
    rw [← map_mul, ← map_mul]
    refine mk_diag_eq_mk_diag (R.finite_toSet.subset fun i hi => ?_)
    have hiS : i ∈ S := by
      by_contra hiS
      exact hi (by simp [hχ, Set.indicator_of_notMem hiS])
    have hiS' : i ∉ S' := by
      intro hiS'
      exact hi (by simp [hχ, Set.indicator_of_mem hiS, Set.indicator_of_mem hiS'])
    obtain ⟨j, hj⟩ := hiS
    have hmem := hR ⟨Finsupp.single j 1, rfl⟩
    rw [Finsupp.mem_supported] at hmem
    refine hmem (Finsupp.mem_support_iff.mpr ?_)
    rw [mul_apply_eq_comp, diag_apply, Pi.sub_apply, Set.indicator_of_notMem hiS',
      Pi.one_apply, sub_zero, one_mul]
    exact hj

variable (σ : R_58 ≃+* R_58ᵐᵒᵖ)

/-- **`Int(d)`**, the transport of `Cl(d₀)` by the anti-automorphism. -/
theorem int_d (y : R_58) : ∃ p : R_58, IsIdempotentElem p ∧ Commute p (d σ) ∧ y * (1 - p) = 0 ∧
    ∀ p' : R_58, IsIdempotentElem p' → Commute p' (d σ) → y * (1 - p') = 0 → p * p' = p := by
  obtain ⟨e, he, hec, hex, hleast⟩ := cl_d₀ (sInv σ y)
  refine ⟨s σ e, isIdempotentElem_s σ he, (commute_s_iff σ).mpr hec, ?_, fun p' hp' hpc hyp => ?_⟩
  · rw [← s_one σ, ← s_sub, ← s_sInv σ y, ← s_mul, hex, s_zero]
  · set e' := sInv σ p' with he'
    have hp'e : p' = s σ e' := (s_sInv σ p').symm
    have he'i : IsIdempotentElem e' := by
      change e' * e' = e'
      rw [he', ← sInv_mul, hp'.eq]
    have he'c : Commute e' d₀ := by
      rw [← commute_s_iff σ, ← hp'e]
      exact hpc
    have he'x : (1 - e') * sInv σ y = 0 := by
      apply s_injective σ
      rw [s_mul, s_sub, s_one, s_sInv, ← hp'e, hyp, s_zero]
    have h1 := hleast e' he'i he'c he'x
    have h2 : e' * e = e * e' := (commute_of_commute_d₀ he'c hec).eq
    rw [hp'e, ← s_mul, h2, h1]

end R_58

end DartLean
