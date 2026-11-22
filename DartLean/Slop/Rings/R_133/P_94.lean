module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_133.Involution
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public section

namespace DartLean

universe u

/-! # `R_133` is not right Ore (`PROP_000094`)

Fix a letter `x`.  In the faithful Fock representation `R_133.rep` on the free module `F` on
words (`x` prepends, `x*` deletes a leading `x`):

* `1 + x` is injective on `F` (the shortest words of `v` survive in `v + x v`), and `1 + x*` is
  injective on `F` (the longest words of `v` survive in `v + x* v`).  So `s = 1 + x` is a left
  non-zero-divisor, and via the involution `x ↔ x*` (`R_133.sigma`) also a right one.
* `a = 1 - x x* ≠ 0` and every vector in the image of `a` vanishes on words starting with `x`.
* If `a t = s b` with `t` regular, then `a t ≠ 0`, so some `u = (a t) v ≠ 0` equals `y + x y` for
  `y = b v ≠ 0`; but at `x w`, `w` a longest word of `y`, `y + x y` has coefficient `y(w) ≠ 0`.
-/

namespace R_133.NotOre

open CohnPath

variable {prm : R_133.Param.{u}}

open scoped Classical in
/-- `x` acting on the coefficient of a word `y :: m`. -/
theorem E_apply_cons (x y : prm.X) (m : List prm.X) (v : PMod prm.K Unit prm.X) :
    stdE prm.K (sr prm) (sr prm) x v ((), y :: m) = if y = x then v ((), m) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single p c =>
    obtain ⟨w, l⟩ := p
    rw [stdE_single]
    simp [Finsupp.single_apply]
    split_ifs <;> simp_all [eq_comm]

open scoped Classical in
theorem E_apply_nil (x : prm.X) (v : PMod prm.K Unit prm.X) :
    stdE prm.K (sr prm) (sr prm) x v ((), []) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single p c =>
    obtain ⟨w, l⟩ := p
    rw [stdE_single]
    simp

open scoped Classical in
theorem S_apply (x : prm.X) (m : List prm.X) (v : PMod prm.K Unit prm.X) :
    stdS prm.K (sr prm) (sr prm) x v ((), m) = v ((), x :: m) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single p c =>
    obtain ⟨w, l⟩ := p
    cases l with
    | nil => simp
    | cons f l =>
      rw [stdS_single_cons]
      simp [Finsupp.single_apply]
      split_ifs <;> simp_all

open scoped Classical in
/-- `1 + x` is injective on the Fock space. -/
theorem eq_zero_of_add_E (x : prm.X) {v : PMod prm.K Unit prm.X}
    (h : v + stdE prm.K (sr prm) (sr prm) x v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨⟨⟨⟩, m⟩, hp, hmin⟩ := Finset.exists_min_image v.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hv)
  have h1 := congrArg (fun z => z ((), m)) h
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  have hE : stdE prm.K (sr prm) (sr prm) x v ((), m) = 0 := by
    cases m with
    | nil => exact E_apply_nil x v
    | cons y m' =>
      rw [E_apply_cons]
      split_ifs
      · by_contra hne
        have := hmin _ (Finsupp.mem_support_iff.mpr hne)
        simp at this
      · rfl
  rw [hE, add_zero] at h1
  exact Finsupp.mem_support_iff.mp hp h1

open scoped Classical in
/-- `1 + x*` is injective on the Fock space. -/
theorem eq_zero_of_add_S (x : prm.X) {v : PMod prm.K Unit prm.X}
    (h : v + stdS prm.K (sr prm) (sr prm) x v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨⟨⟨⟩, m⟩, hp, hmax⟩ := Finset.exists_max_image v.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hv)
  have h1 := congrArg (fun z => z ((), m)) h
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, S_apply] at h1
  have hS : v ((), x :: m) = 0 := by
    by_contra hne
    have := hmax _ (Finsupp.mem_support_iff.mpr hne)
    simp at this
  rw [hS, add_zero] at h1
  exact Finsupp.mem_support_iff.mp hp h1

open scoped Classical in
/-- A vector of the form `y + x y` with no word starting with `x` is zero. -/
theorem eq_zero_of_add_E_cons (x : prm.X) {y : PMod prm.K Unit prm.X}
    (h : ∀ m, (y + stdE prm.K (sr prm) (sr prm) x y) ((), x :: m) = 0) : y = 0 := by
  by_contra hy
  obtain ⟨⟨⟨⟩, m⟩, hp, hmax⟩ := Finset.exists_max_image y.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hy)
  have h1 := h m
  simp only [Finsupp.add_apply, E_apply_cons, ite_true] at h1
  have hS : y ((), x :: m) = 0 := by
    by_contra hne
    have := hmax _ (Finsupp.mem_support_iff.mpr hne)
    simp at this
  rw [hS, zero_add] at h1
  exact Finsupp.mem_support_iff.mp hp h1

/-- Left cancellation from injectivity in the faithful representation. -/
theorem eq_zero_of_mul_eq_zero {q r : R_133 prm} (hq : ∀ v, rep prm q v = 0 → v = 0)
    (h : q * r = 0) : r = 0 := by
  apply rep_injective prm
  rw [map_zero]
  refine LinearMap.ext fun v => hq _ ?_
  have := congrArg (fun z => rep prm z v) h
  simpa using this

open scoped Classical in
theorem rep_one_add_gE (x : prm.X) (v : PMod prm.K Unit prm.X) :
    rep prm (1 + gE prm x) v = v + stdE prm.K (sr prm) (sr prm) x v := by
  rw [map_add, map_one, rep_gE, LinearMap.add_apply, one_apply_eq_self]

open scoped Classical in
theorem rep_one_add_gS (x : prm.X) (v : PMod prm.K Unit prm.X) :
    rep prm (1 + gS prm x) v = v + stdS prm.K (sr prm) (sr prm) x v := by
  rw [map_add, map_one, rep_gS, LinearMap.add_apply, one_apply_eq_self]

/-- `s = 1 + x` is a non-zero-divisor. -/
theorem mem_nonZeroDivisors (x : prm.X) : 1 + gE prm x ∈ nonZeroDivisors (R_133 prm) := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · exact eq_zero_of_mul_eq_zero (fun v hv => eq_zero_of_add_E x (by rwa [← rep_one_add_gE])) hr
  · -- `r * s = 0`: apply the involution, which turns `s` into `1 + x*`
    have h := congrArg (fun z => (sigma z).unop) hr
    simp only [map_mul, map_add, map_one, sigma_gE, MulOpposite.unop_mul, MulOpposite.unop_add,
      MulOpposite.unop_one, MulOpposite.unop_op, map_zero, MulOpposite.unop_zero] at h
    have h0 : (sigma r).unop = 0 :=
      eq_zero_of_mul_eq_zero (fun v hv => eq_zero_of_add_S x (by rwa [← rep_one_add_gS])) h
    have := sigma_sigma r
    rw [h0, map_zero, MulOpposite.unop_zero] at this
    exact this.symm

open scoped Classical in
/-- Every vector in the image of `a = 1 - x x*` vanishes on words starting with `x`. -/
theorem rep_a_apply_cons (x : prm.X) (w : PMod prm.K Unit prm.X) (m : List prm.X) :
    rep prm (1 - gE prm x * gS prm x) w ((), x :: m) = 0 := by
  rw [map_sub, map_one, map_mul, rep_gE, rep_gS, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, Finsupp.sub_apply, E_apply_cons, S_apply]
  simp

theorem a_ne_zero (x : prm.X) : (1 - gE prm x * gS prm x : R_133 prm) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun z => rep prm z (Finsupp.single ((), []) (1 : prm.K)) ((), [])) h
  simp only [map_sub, map_one, map_mul, rep_gS, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, stdS_single_nil, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, LinearMap.zero_apply, sub_zero, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

end R_133.NotOre

open MulOpposite R_133 R_133.NotOre in
/-- **`RING_000133` is not right Ore** (`PROP_000094`): with `s = 1 + x` and `a = 1 - x x*`,
`a t = s b` has no solution with `t` regular. -/
@[dart_ring_property]
theorem not_P_94_right_R_133 (prm : R_133.Param.{u}) : ¬ P_94.right (R_133 prm) := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty prm.X)
  obtain ⟨-, hore⟩ := OreLocalization.nonempty_oreSet_iff.mp h
  have hs : op (1 + gE prm x) ∈ nonZeroDivisors (R_133 prm)ᵐᵒᵖ := by
    have hs := R_133.NotOre.mem_nonZeroDivisors (prm := prm) x
    refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have := congrArg unop hz
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).2 _ this)
    · have := congrArg unop hz
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 _ this)
  obtain ⟨r', s', heq⟩ := hore (op (1 - gE prm x * gS prm x)) ⟨_, hs⟩
  have heq' := congrArg unop heq
  simp only [unop_mul, unop_op] at heq'
  obtain ⟨t, ht⟩ : ∃ t, unop (s' : (R_133 prm)ᵐᵒᵖ) = t := ⟨_, rfl⟩
  have hs't : (s' : (R_133 prm)ᵐᵒᵖ) = op t := by rw [← ht, op_unop]
  rw [ht] at heq'
  have htr : ∀ z : R_133 prm, z * t = 0 → z = 0 := fun z hz => by
    have := (mem_nonZeroDivisors_iff.mp s'.property).1 (op z) (by rw [hs't, ← op_mul, hz, op_zero])
    exact op_injective this
  have hat : (1 - gE prm x * gS prm x) * t ≠ 0 := fun h0 => a_ne_zero x (htr _ h0)
  obtain ⟨v, hv⟩ : ∃ v, rep prm ((1 - gE prm x * gS prm x) * t) v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hat (rep_injective prm (by rw [map_zero]; exact LinearMap.ext hcon))
  have hv' := congrArg (fun z => rep prm z v) heq'
  simp only [map_mul, mul_apply_eq_comp] at hv'
  rw [map_mul, mul_apply_eq_comp] at hv
  refine hv ?_
  rw [hv', eq_zero_of_add_E_cons x (y := rep prm (unop r') v) fun m => ?_, map_zero]
  rw [← rep_one_add_gE, ← hv']
  exact rep_a_apply_cons x _ m

end DartLean
