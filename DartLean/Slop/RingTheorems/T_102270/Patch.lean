module

public import DartLean.Slop.RingTheorems.T_102270.TestOrders

@[expose] public section

/-! # A regular multiplier for every Ore equation

Let `R` be right FPF of finite left uniform dimension, `s` regular and `b ∈ R`. We find a regular `c`
with `c b ∈ R s`.

* Tests detect zero left annihilators (`exists_tests`) and the right hull `H` detects zero right
  annihilators (`exists_rightHull_ker`); `Z = ker H.hom`.
* `test_cases`: each test either passes for every right-monic element or has the kernel of a left
  order.
* `exists_hull_unit`: a hull unit in the colon that is also a unit in the finitely many left orders
  whose kernels contain `Z`, by `OreHull.patch` with local witnesses from `finite_patch`.
* `exists_regular_mem_colon`: then correct inside `Z` at the left orders whose kernels do not contain
  `Z`. This preserves the hull unit and the first family, and the remaining tests pass since the
  element is right-monic. -/

namespace DartLean.CrossedFPFOre

open MulOpposite BilateralFPF

universe u

variable {R : Type u} [Ring R]

/-- **Each test is automatic or a left order.** -/
theorem test_cases (h79 : P_79.right R) (H : OreHull R)
    (hH : ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0)
    (hHker : ∀ r : R, H.hom r = 0 ↔ op r ∈ singularIdeal Rᵐᵒᵖ) (t : Test R) :
    (∀ c : R, IsUnit (H.hom c) → IsUnit (t.π c)) ∨ ∃ o : LeftOrder R, o.ker = t.ker := by
  by_cases h1 : TwoSidedIdeal.ker H.hom ≤ t.ker
  · exact Or.inr (exists_leftOrder h79 t (Or.inl fun r hr =>
      (TwoSidedIdeal.mem_ker _).mp (h1 ((TwoSidedIdeal.mem_ker _).mpr ((hHker r).mpr hr)))))
  by_cases h2 : ∃ z ∈ TwoSidedIdeal.ker H.hom, t.π z = 1
  · obtain ⟨z, hz, hz1⟩ := h2
    exact Or.inr (exists_leftOrder h79 t (Or.inr
      ⟨z, (hHker z).mp ((TwoSidedIdeal.mem_ker _).mp hz), hz1⟩))
  · push Not at h2
    exact Or.inl fun c hc => isUnit_of_supported h79 H hH t h1 h2 hc

/-- **A hull unit in the colon that is a unit at left orders above `Z`** -/
theorem exists_hull_unit (h79 : P_79.right R) (H : OreHull R) (hcl : ClearsLeft H.hom)
    (hH : ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0)
    {ι : Type*} [Finite ι] (o : ι → LeftOrder R) (ho : ∀ i, TwoSidedIdeal.ker H.hom ≤ (o i).ker)
    (b s : R) (hs : s ∈ nonZeroDivisors R) (hu : ∀ i, IsUnit ((o i).f s)) :
    ∃ c ∈ colon b s, IsUnit (H.hom c) ∧ ∀ i, IsUnit ((o i).f c) := by
  have hsH : IsUnit (H.hom s) := (hH s).mpr (mem_nonZeroDivisors_iff.mp hs).left
  have hcolon (o' : LeftOrder R) (hu' : IsUnit (o'.f s)) :
      ∀ x : o'.A, (∀ c ∈ colon b s, o'.f c * x = 0) → x = 0 :=
    o'.colon_annihilator h79 b s hs hu'
  have hone (o' : LeftOrder R) : ¬ (⊤ : TwoSidedIdeal R) ≤ o'.ker := fun h => by
    have h1 : o'.f 1 = 0 := (TwoSidedIdeal.mem_ker _).mp (h (TwoSidedIdeal.mem_top _))
    exact one_ne_zero (h1.symm.trans (map_one o'.f)).symm
  -- the auxiliary predicate: in `C` and a unit at every order of the family
  let P (r : R) := r ∈ colon b s ∧ ∀ i, IsUnit ((o i).f r)
  have hP : ∃ r, P r := by
    obtain ⟨z, hzC, -, hz⟩ := finite_patch o (colon b s) (fun i => hcolon (o i) (hu i)) ⊤
      (fun i => hone (o i)) 0
    exact ⟨z, hzC, fun i => by simpa using hz i⟩
  have hswitch (t a₁ a₂ : R) (ht : IsIdempotentElem (H.hom t)) (htc : H.hom t ∈ Set.center H.B)
      (ha₁ : P a₁) (ha₂ : P a₂) : P (t * a₁ + (1 - t) * a₂) := by
    refine ⟨(colon b s).add_mem ((colon b s).mul_mem_left _ ha₁.1)
      ((colon b s).mul_mem_left _ ha₂.1), fun i => ?_⟩
    rcases H.selector_of_ker_le (o i).f (Or.inl (o i).clears) (ho i) ht htc with h0 | h1
    · simpa only [map_add, map_mul, map_sub, map_one, h0, zero_mul, sub_zero, one_mul,
        zero_add] using ha₂.2 i
    · simpa only [map_add, map_mul, map_sub, map_one, h1, one_mul, sub_self, zero_mul,
        add_zero] using ha₁.2 i
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) : ∃ e r, IsIdempotentElem e ∧
      e ∈ Set.center H.B ∧ e ∉ I ∧ P r ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → IsUnit (H.stalk J r) := by
    -- local witness: `finite_patch` at the family plus the stalk order at `I`
    let o' : ι ⊕ Unit → LeftOrder R := Sum.elim o fun _ => stalkOrder H hcl I hI
    have hu' (i : ι ⊕ Unit) : IsUnit ((o' i).f s) := by
      rcases i with i | _
      · exact hu i
      · exact hsH.map I.ringCon.mk'
    obtain ⟨z, hzC, -, hz⟩ := finite_patch o' (colon b s) (fun i => hcolon (o' i) (hu' i)) ⊤
      (fun i => hone (o' i)) 0
    simp only [zero_add] at hz
    have hzI : IsUnit (I.ringCon.mk' (H.hom z)) := hz (Sum.inr ())
    obtain ⟨e, he, hec, heI, hcut⟩ := H.unit_cut hI hzI
    exact ⟨e, z, he, hec, heI, ⟨hzC, fun i => hz (Sum.inl i)⟩,
      fun J hJ heJ => hcut J hJ heJ⟩
  obtain ⟨r, ⟨hrC, hrU⟩, hrI⟩ := H.patch P hP hswitch (fun _ x => IsUnit x) hloc
  exact ⟨r, hrC, H.isUnit_of_stalk_units _ fun I hI => hrI I hI, hrU⟩

/-- **A regular left multiplier for every Ore equation.** -/
theorem exists_regular_mem_colon (h79 : P_79.right R) (h85 : P_85.left R) (b s : R)
    (hs : s ∈ nonZeroDivisors R) : ∃ c ∈ nonZeroDivisors R, ∃ w : R, c * b = w * s := by
  classical
  obtain ⟨ι, _, t, ht⟩ := exists_tests h85
  obtain ⟨H, hcl, hH, hHker⟩ := exists_rightHull_ker h79
  have hcase := fun i => test_cases h79 H hH hHker (t i)
  let G := {i : ι // ∃ o : LeftOrder R, o.ker = (t i).ker}
  choose o ho using fun i : G => i.property
  have hsu : ∀ i, IsUnit ((t i).π s) := (ht s).mp (mem_nonZeroDivisors_iff.mp hs).right
  have hou (i : G) : IsUnit ((o i).f s) := (o i).isUnit_f_of_ker_eq (t i) (ho i) (hsu i)
  let G₀ := {i : G // TwoSidedIdeal.ker H.hom ≤ (o i).ker}
  let G₁ := {i : G // ¬ TwoSidedIdeal.ker H.hom ≤ (o i).ker}
  obtain ⟨r, hrC, hrH, hrG⟩ := exists_hull_unit h79 H hcl hH (fun i : G₀ => o i.val)
    (fun i => i.property) b s hs (fun i => hou i.val)
  obtain ⟨z, hzC, hzZ, hzG⟩ := finite_patch (fun i : G₁ => o i.val) (colon b s)
    (fun i x hx => (o i.val).colon_annihilator h79 b s hs (hou i.val) x hx)
    (TwoSidedIdeal.ker H.hom) (fun i => i.property) r
  have hz0 : H.hom z = 0 := (TwoSidedIdeal.mem_ker _).mp hzZ
  have hcH : IsUnit (H.hom (r + z)) := by rwa [map_add, hz0, add_zero]
  have hcG (i : G) : IsUnit ((o i).f (r + z)) := by
    by_cases hi : TwoSidedIdeal.ker H.hom ≤ (o i).ker
    · have : (o i).f z = 0 := (TwoSidedIdeal.mem_ker _).mp (hi hzZ)
      rw [map_add, this, add_zero]
      exact hrG ⟨i, hi⟩
    · exact hzG ⟨i, hi⟩
  have htc (i : ι) : IsUnit ((t i).π (r + z)) := by
    by_cases hi : ∃ o : LeftOrder R, o.ker = (t i).ker
    · exact (o ⟨i, hi⟩).isUnit_of_ker_eq (t i) (ho ⟨i, hi⟩) (hcG ⟨i, hi⟩)
    · exact ((hcase i).resolve_right hi) _ hcH
  exact ⟨r + z, mem_nonZeroDivisors_iff.mpr ⟨(hH _).mp hcH, (ht _).mpr htc⟩,
    mem_colon.mp ((colon b s).add_mem hrC hzC)⟩

end DartLean.CrossedFPFOre
