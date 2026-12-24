module

public import DartLean.Slop.QuasiFrobenius.ACCPDual.Defs
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_91.Def

@[expose] public section

/-! # Left ACCP and right duality: the ACCP return lemma, finiteness of simple left types (part A of `T_102089`) -/

universe u

namespace DartLean

namespace ACCPDual

open MulOpposite

variable {R : Type u} [Ring R]

/-- `P_91.right` unpacked elementwise. -/
theorem rightDual_of_P_91_right (h : P_91.right R) : RightDual R := by
  intro B y hy
  have hB : {x : Rᵐᵒᵖ | ∀ z : Rᵐᵒᵖ, (∀ b ∈ B, b * z = 0) → x * z = 0} = (B : Set Rᵐᵒᵖ) := h B
  have hy' : op y ∉ {x : Rᵐᵒᵖ | ∀ z : Rᵐᵒᵖ, (∀ b ∈ B, b * z = 0) → x * z = 0} := by
    rw [hB]; exact hy
  simp only [Set.mem_ofPred_eq, not_forall] at hy'
  obtain ⟨z, hz, hyz⟩ := hy'
  refine ⟨z.unop, fun b hb => ?_, fun h0 => hyz ?_⟩
  · simpa using congrArg unop (hz b hb)
  · apply unop_injective
    simpa using h0

/-- **ACCP return.** If `d` maps the minimal right ideal `x R` into itself nontrivially, some
`r d` is the identity on `x R`. -/
theorem accp_return (hacc : P_88.left R) {x d : R} (hx : RMin x) (hd : d * x ≠ 0)
    (hdU : ∃ s : R, d * x = x * s) : ∃ r : R, r * d * x = x := by
  obtain ⟨s₀, hs₀⟩ := hdU
  obtain ⟨s, hs⟩ := hx.2 s₀ (hs₀ ▸ hd)
  have hdxs : d * (x * s) = x := by rw [← mul_assoc, hs₀, hs]
  have hwf : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  let f : R → {I : Ideal R // I.IsPrincipal} := fun w => ⟨Ideal.span {w}, ⟨w, rfl⟩⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hmax⟩ :=
    WellFounded.has_min hwf ((fun t => f (x * t)) '' {t | x * t ≠ 0})
      ⟨_, 1, by simpa using hx.1, rfl⟩
  have ht : x * t ≠ 0 := ht
  have hdv : d * (x * (s * t)) = x * t := by rw [← mul_assoc x s t, ← mul_assoc d, hdxs]
  have hv : x * (s * t) ≠ 0 := fun h => ht (by rw [← hdv, h, mul_zero])
  have hle : Ideal.span {x * t} ≤ Ideal.span {x * (s * t)} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.2 ⟨d, hdv⟩
  have hge : Ideal.span {x * (s * t)} ≤ Ideal.span {x * t} := by
    by_contra hne
    exact hmax _ ⟨s * t, hv, rfl⟩ (Subtype.mk_lt_mk.2 (lt_of_le_not_ge hle hne))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hge (Ideal.mem_span_singleton_self _))
  obtain ⟨q, hq⟩ := hx.2 (s * t) hv
  refine ⟨r, ?_⟩
  calc r * d * x = r * d * (x * (s * t) * q) := by rw [hq]
    _ = r * (d * (x * (s * t))) * q := by simp only [mul_assoc]
    _ = x := by rw [hdv, hr, hq]

/-- A good element generates a minimal left ideal. -/
theorem Good.lmin (hacc : P_88.left R) {N : Ideal Rᵐᵒᵖ} {x a : R} (hg : Good N x a) : LMin x := by
  refine ⟨hg.rmin.1, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := hg.back b hb
  obtain ⟨s, hs⟩ := hg.proj (c * b)
  obtain ⟨r, hr⟩ :=
    accp_return hacc hg.rmin (d := a * c * b) hc ⟨s, by rw [mul_assoc a c b]; exact hs⟩
  refine ⟨r * a * c, ?_⟩
  rw [show r * a * c * (b * x) = r * (a * c * b) * x by simp only [mul_assoc]]
  exact hr

/-- If `l(a xᵢ) ⊆ l(b xₖ)` with `b xₖ ≠ 0` for minimal left ideals `R xᵢ`, `R xₖ`, then
`R xₖ ≅ R xᵢ`. -/
private theorem lIso_of_ann_le {xk xi a b : R} (hi : LMin xi) (hk : LMin xk) (hb : b * xk ≠ 0)
    (hle : ∀ r : R, r * (a * xi) = 0 → r * (b * xk) = 0) : LIso xk xi := by
  have hrev : ∀ r : R, r * (b * xk) = 0 → r * (a * xi) = 0 := by
    intro r hr
    by_contra h
    obtain ⟨t, ht⟩ := hi.2 (r * a) (by simpa [mul_assoc] using h)
    have h1 : (1 - a * t * r) * (a * xi) = 0 := by
      have : a * t * r * (a * xi) = a * (t * (r * a * xi)) := by simp only [mul_assoc]
      rw [sub_mul, one_mul, this, ht, sub_self]
    have h2 := hle _ h1
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    apply hb
    rw [h2]
    simp [mul_assoc, hr]
  obtain ⟨p, hp⟩ := hk.2 b hb
  refine ⟨p * a, fun h => hk.1 ?_, fun r => ?_⟩
  · rw [← hp]
    exact hle p (by simpa [mul_assoc] using h)
  · have e1 : r * xk = (r * p) * (b * xk) := by rw [mul_assoc, hp]
    have e2 : r * (p * a * xi) = (r * p) * (a * xi) := by simp only [mul_assoc]
    rw [e1, e2]
    exact ⟨hrev _, hle _⟩

/-- Separation of pairwise non-isomorphic minimal left ideals: some `e` fixes `xₖ` and kills
every `xⱼ`, `j ∈ S`. -/
private theorem exists_sep {ι : Type*} (x : ι → R) (hx : ∀ i, LMin (x i))
    (hinj : ∀ i j, LIso (x i) (x j) → i = j) (S : Finset ι) :
    ∀ k ∉ S, ∃ e : R, e * x k = x k ∧ ∀ j ∈ S, e * x j = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun k _ => ⟨1, one_mul _, by simp⟩
  | insert m S _ ih =>
    intro k hk
    rw [Finset.mem_insert, not_or] at hk
    obtain ⟨e₁, he₁k, he₁S⟩ := ih k hk.2
    by_cases hw : e₁ * x m = 0
    · refine ⟨e₁, he₁k, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hw
      · exact he₁S j hj
    by_cases hex : ∃ r : R, r * (e₁ * x m) = 0 ∧ r * x k ≠ 0
    · obtain ⟨r, hr0, hrk⟩ := hex
      obtain ⟨p, hp⟩ := (hx k).2 r hrk
      refine ⟨p * r * e₁, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc]
        rw [he₁k]
        exact hp
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp only [mul_assoc]
          rw [hr0, mul_zero]
        · simp only [mul_assoc]
          rw [he₁S j hj, mul_zero, mul_zero]
    · push Not at hex
      exact absurd (hinj k m (lIso_of_ann_le (b := 1) (hx m) (hx k) (by simpa using (hx k).1)
        (fun r hr => by simpa using hex r hr))) hk.1

/-- Independence: a nonzero element of `R xₘ` is never annihilated by everything annihilating
the elements `aⱼ xⱼ`, `j ∈ S ∌ m`. -/
private theorem not_dep {ι : Type*} (x : ι → R) (hx : ∀ i, LMin (x i))
    (hinj : ∀ i j, LIso (x i) (x j) → i = j) (a : ι → R) (b : R) (m : ι) (hb : b * x m ≠ 0)
    (S : Finset ι) :
    m ∉ S → (∀ q : R, (∀ j ∈ S, q * (a j * x j) = 0) → q * (b * x m) = 0) → False := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ h => hb (by simpa using h 1 (by simp))
  | insert j₀ S _ ih =>
    intro hm h
    rw [Finset.mem_insert, not_or] at hm
    by_cases hS : ∀ q : R, (∀ j ∈ S, q * (a j * x j) = 0) → q * (b * x m) = 0
    · exact ih hm.2 hS
    push Not at hS
    obtain ⟨q, hqS, hqm⟩ := hS
    have hle : ∀ r : R, r * (q * a j₀ * x j₀) = 0 → r * (q * b * x m) = 0 := by
      intro r hr
      have := h (r * q) (by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simpa [mul_assoc] using hr
        · rw [mul_assoc, hqS j hj, mul_zero])
      simpa [mul_assoc] using this
    exact hm.1 (hinj m j₀ (lIso_of_ann_le (hx j₀) (hx m) (by simpa [mul_assoc] using hqm) hle))

/-- Under left ACCP a family of pairwise non-isomorphic minimal left ideals is finite. -/
theorem finite_of_lmin (hacc : P_88.left R) {ι : Type*} (x : ι → R) (hx : ∀ i, LMin (x i))
    (hinj : ∀ i j, LIso (x i) (x j) → i = j) : Finite ι := by
  classical
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  have hwf : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  let f : Finset ι → {I : Ideal R // I.IsPrincipal} :=
    fun S => ⟨Ideal.span {∑ j ∈ S, x j}, ⟨_, rfl⟩⟩
  obtain ⟨_, ⟨S, rfl⟩, hmax⟩ := WellFounded.has_min hwf (Set.range f) ⟨f ∅, ∅, rfl⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset S
  refine hmax (f (insert m S)) ⟨_, rfl⟩ (Subtype.mk_lt_mk.2 (lt_of_le_not_ge ?_ ?_))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Submodule.sum_mem _ fun k hk => ?_
    obtain ⟨e, hek, he0⟩ :=
      exists_sep x hx hinj ((insert m S).erase k) k (Finset.notMem_erase k _)
    refine Ideal.mem_span_singleton'.2 ⟨e, ?_⟩
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem k (Finset.mem_insert_of_mem hk)
      (fun j hj hjk => he0 j (Finset.mem_erase.2 ⟨hjk, hj⟩)), hek]
  · intro hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hle (Ideal.mem_span_singleton_self _))
    rw [Finset.sum_insert hm] at hr
    refine not_dep x hx hinj (fun _ => r - 1) 1 m (by simpa using (hx m).1) S hm fun q hq => ?_
    have hxm : x m = ∑ j ∈ S, (r - 1) * x j := by
      rw [← Finset.mul_sum, sub_mul, one_mul, hr, add_sub_cancel_right]
    rw [one_mul, hxm, Finset.mul_sum]
    exact Finset.sum_eq_zero hq

/-- Isomorphic minimal left ideals of good elements come from isomorphic simple right types. -/
theorem rIsoMax_of_lIso (hd : RightDual R) {N₁ N₂ : Ideal Rᵐᵒᵖ} {x₁ x₂ a₁ a₂ : R}
    (h₁ : Good N₁ x₁ a₁) (h₂ : Good N₂ x₂ a₂) (h : LIso x₁ x₂) : RIsoMax N₁ N₂ := by
  obtain ⟨s, hs0, hs⟩ := h
  have hmem : op x₁ ∈ Ideal.span {op (s * x₂)} := by
    by_contra hn
    obtain ⟨a, ha, hax⟩ := hd _ x₁ hn
    exact hax ((hs a).2 (ha _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  have hx₁ : x₁ = s * x₂ * t.unop := by simpa using (congrArg unop ht).symm
  refine ⟨t.unop, fun r => ?_⟩
  rw [← h₁.ann, ← h₂.ann, hx₁]
  constructor
  · intro h0
    by_contra hne
    obtain ⟨q, hq⟩ := h₂.rmin.2 _ hne
    apply hs0
    rw [← hq]
    simp only [← mul_assoc] at h0 ⊢
    rw [h0, zero_mul]
  · intro h0
    simp [mul_assoc, h0]

end ACCPDual

end DartLean
