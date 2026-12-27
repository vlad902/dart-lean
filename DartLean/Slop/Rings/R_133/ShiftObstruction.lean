module

public import DartLean.Slop.Rings.R_133.Basis
public import DartLean.Slop.Rings.R_133.P_94

@[expose] public section

namespace DartLean

universe u

/-! # The shift obstruction in `R_133`: `aR ∩ sR = 0` for `a = 1 - x x*`, `s = 1 + x`

In the Fock representation (`R_133.rep`, words in `X`; `x` prepends, `x*` deletes a leading `x`):

* `s = 1 + x` and `1 + x*` are injective (shortest, resp. longest, word in the support survives),
  so `s` is regular (`R_133.one_add_gE_mem_nonZeroDivisors`; the right side via the involution).
* `a = 1 - x x*` projects onto the words not starting with `x`.  For such a word `u`, the functional
  `φᵤ(xᵏ u) = (-1)ᵏ` kills `im s`, and `φᵤ ∘ a` is the `u`-coordinate.  Hence `im a ∩ im s = 0`, so
  `a r = s b` forces `a r = 0` (`R_133.idem_mul_eq_zero_of_eq_one_add_gE_mul`). -/

/-- Strip the leading copies of the letter `x` from a word: `xᵏ u ↦ (k, u)`. -/
def stripLetter {α : Type*} [DecidableEq α] (x : α) : List α → ℕ × List α
  | [] => (0, [])
  | f :: w => if f = x then ((stripLetter x w).1 + 1, (stripLetter x w).2) else (0, f :: w)

namespace R_133

open CohnPath

variable (prm : R_133.Param.{u})

open scoped Classical in
/-- `1 + x` is injective on the Fock space: a shortest word in the support survives. -/
theorem eq_zero_of_add_stdE_eq_zero (x : prm.X) {v : PMod prm.K Unit prm.X}
    (h : v + stdE prm.K (sr prm) (sr prm) x v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨⟨u, w⟩, hw, hmin⟩ := Finset.exists_min_image v.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hv)
  have hw0 := congrArg (fun z => z ((), w)) h
  simp only [add_apply, zero_apply] at hw0
  apply Finsupp.mem_support_iff.mp hw
  cases w with
  | nil => rwa [DartLean.R_133.NotOre.E_apply_nil, add_zero] at hw0
  | cons f w =>
      rw [DartLean.R_133.NotOre.E_apply_cons] at hw0
      split_ifs at hw0 with hf
      · have hnot : ((), w) ∉ v.support := fun hmem => by
          have := hmin _ hmem
          simp at this
        rwa [Finsupp.notMem_support_iff.mp hnot, add_zero] at hw0
      · rwa [add_zero] at hw0

open scoped Classical in
/-- `1 + x*` is injective on the Fock space: a longest word in the support survives. -/
theorem eq_zero_of_add_stdS_eq_zero (x : prm.X) {v : PMod prm.K Unit prm.X}
    (h : v + stdS prm.K (sr prm) (sr prm) x v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨⟨u, w⟩, hw, hmax⟩ := Finset.exists_max_image v.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hv)
  have hw0 := congrArg (fun z => z ((), w)) h
  simp only [add_apply, zero_apply, DartLean.R_133.NotOre.S_apply] at hw0
  have hnot : ((), x :: w) ∉ v.support := fun hmem => by
    have := hmax _ hmem
    simp at this
  rw [Finsupp.notMem_support_iff.mp hnot, add_zero] at hw0
  exact Finsupp.mem_support_iff.mp hw hw0

open scoped Classical in
theorem eq_zero_of_one_add_gE_mul_eq_zero (x : prm.X) {r : R_133 prm}
    (h : (1 + gE prm x) * r = 0) : r = 0 := by
  refine rep_injective prm (end_ext fun p c => ?_)
  have := congrArg (fun f => f (Finsupp.single p c)) (congrArg (rep prm) h)
  simp only [map_mul, map_add, map_one, map_zero, rep_gE, mul_apply_eq_comp,
    LinearMap.add_apply, one_apply_eq_self, LinearMap.zero_apply] at this
  rw [eq_zero_of_add_stdE_eq_zero prm x this, map_zero, LinearMap.zero_apply]

open scoped Classical in
theorem eq_zero_of_one_add_gS_mul_eq_zero (x : prm.X) {r : R_133 prm}
    (h : (1 + gS prm x) * r = 0) : r = 0 := by
  refine rep_injective prm (end_ext fun p c => ?_)
  have := congrArg (fun f => f (Finsupp.single p c)) (congrArg (rep prm) h)
  simp only [map_mul, map_add, map_one, map_zero, rep_gS, mul_apply_eq_comp,
    LinearMap.add_apply, one_apply_eq_self, LinearMap.zero_apply] at this
  rw [eq_zero_of_add_stdS_eq_zero prm x this, map_zero, LinearMap.zero_apply]

/-- `r (1 + x) = 0 ⟹ r = 0`, via the involution `x ↔ x*`. -/
theorem eq_zero_of_mul_one_add_gE_eq_zero (x : prm.X) {r : R_133 prm}
    (h : r * (1 + gE prm x) = 0) : r = 0 := by
  have h2 := congrArg (fun z => (sigma z).unop) h
  simp only [map_mul, MulOpposite.unop_mul, map_add, map_one, MulOpposite.unop_add,
    MulOpposite.unop_one, sigma_gE, MulOpposite.unop_op, map_zero, MulOpposite.unop_zero] at h2
  have h3 := eq_zero_of_one_add_gS_mul_eq_zero prm x h2
  rw [← sigma_sigma r, h3, map_zero, MulOpposite.unop_zero]

open scoped Classical in
/-- The functional `φ_w (xᵏ w) = (-1)ᵏ`, zero on the other words. -/
noncomputable def phiW (x : prm.X) (w : List prm.X) : PMod prm.K Unit prm.X →ₗ[prm.K] prm.K :=
  Finsupp.linearCombination prm.K fun p : Unit × List prm.X =>
    if (stripLetter x p.2).2 = w then (-1 : prm.K) ^ (stripLetter x p.2).1 else 0

open scoped Classical in
/-- `φ_w` kills the image of `1 + x`. -/
theorem phiW_add_stdE (x : prm.X) (w : List prm.X) (v : PMod prm.K Unit prm.X) :
    phiW prm x w (v + stdE prm.K (sr prm) (sr prm) x v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      simp only [map_add] at hf hg ⊢
      rw [add_add_add_comm, hf, hg, add_zero]
  | single p c =>
      obtain ⟨u, m⟩ := p
      rw [stdE_single, ite_eq_left rfl, map_add, phiW, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
      simp only [stripLetter]
      split_ifs <;> simp [pow_succ]

open scoped Classical in
/-- On words not starting with `x`, `φ_w ∘ (1 - x x*)` is the `w`-coordinate. -/
theorem phiW_sub_stdE_stdS (x : prm.X) (w : List prm.X) (hw : ∀ w', w ≠ x :: w')
    (v : PMod prm.K Unit prm.X) :
    phiW prm x w (v - stdE prm.K (sr prm) (sr prm) x (stdS prm.K (sr prm) (sr prm) x v)) =
      v ((), w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add, map_add, add_sub_add_comm, map_add, hf, hg, add_apply]
  | single p c =>
      obtain ⟨u, m⟩ := p
      cases m with
      | nil =>
          rw [stdS_single_nil, map_zero, sub_zero, phiW, Finsupp.linearCombination_single]
          simp only [stripLetter, Finsupp.single_apply, Prod.mk.injEq, true_and]
          split_ifs <;> simp_all
      | cons f m =>
          rcases eq_or_ne f x with rfl | hf
          · rw [stdS_single_cons, ite_eq_left ⟨rfl, rfl⟩, stdE_single, ite_eq_left rfl, sub_self, map_zero,
              Finsupp.single_apply, ite_eq_right]
            rintro h
            simp only [Prod.mk.injEq, true_and] at h
            exact hw m h
          · rw [stdS_single_cons, ite_eq_right (fun h => hf h.2), map_zero, sub_zero, phiW,
              Finsupp.linearCombination_single]
            simp only [stripLetter, ite_eq_right hf, Finsupp.single_apply, Prod.mk.injEq, true_and]
            by_cases h : f :: m = w
            · subst h; simp
            · have h' : w ≠ f :: m := fun hc => h hc.symm
              simp [h, h']

open scoped Classical in
/-- **`im (1 - x x*) ∩ im (1 + x) = 0`** on the Fock space. -/
theorem sub_stdE_stdS_eq_zero (x : prm.X) {z₁ z₂ : PMod prm.K Unit prm.X}
    (h : z₁ - stdE prm.K (sr prm) (sr prm) x (stdS prm.K (sr prm) (sr prm) x z₁) =
      z₂ + stdE prm.K (sr prm) (sr prm) x z₂) :
    z₁ - stdE prm.K (sr prm) (sr prm) x (stdS prm.K (sr prm) (sr prm) x z₁) = 0 := by
  ext ⟨u, w⟩
  rw [sub_apply, zero_apply]
  by_cases hw : ∃ w', w = x :: w'
  · obtain ⟨w', rfl⟩ := hw
    rw [DartLean.R_133.NotOre.E_apply_cons, ite_eq_left rfl, DartLean.R_133.NotOre.S_apply, sub_self]
  · push Not at hw
    have hE : stdE prm.K (sr prm) (sr prm) x (stdS prm.K (sr prm) (sr prm) x z₁) ((), w) = 0 := by
      cases w with
      | nil => exact DartLean.R_133.NotOre.E_apply_nil x _
      | cons f w =>
          rw [DartLean.R_133.NotOre.E_apply_cons, ite_eq_right]
          rintro rfl
          exact hw w rfl
    rw [hE, sub_zero, ← phiW_sub_stdE_stdS prm x w hw z₁, h, phiW_add_stdE]

open scoped Classical in
/-- **The shift obstruction in `R_133`**: `(1 - x x*) r = (1 + x) b` forces `(1 - x x*) r = 0`. -/
theorem idem_mul_eq_zero_of_eq_one_add_gE_mul (x : prm.X) {r b : R_133 prm}
    (h : (1 - gE prm x * gS prm x) * r = (1 + gE prm x) * b) :
    (1 - gE prm x * gS prm x) * r = 0 := by
  refine rep_injective prm (end_ext fun p c => ?_)
  have := congrArg (fun f => f (Finsupp.single p c)) (congrArg (rep prm) h)
  simp only [map_mul, map_add, map_sub, map_one, rep_gE, rep_gS, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self] at this ⊢
  rw [sub_stdE_stdS_eq_zero prm x this, map_zero, LinearMap.zero_apply]

end R_133

end DartLean
