module

public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

/-! # Uniform left ideals in two-sided serial rings

A uniform left ideal embeds in a uniserial column. Finitely many columns and comparability
of cyclic subideals give a single dominant column for all pure generators. Solving the
resulting right-multiplier equations puts the uniform ideal inside a uniserial summand.
-/

namespace DartLean.SerialUniformGraph

open MulOpposite NoethSerial

universe u

variable {R : Type u} [Ring R]

private theorem mem_span {a x : R} : x ∈ Ideal.span {a} ↔ ∃ r : R, x = r * a := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩

private theorem span_ne_bot {x : R} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ :=
  fun h => hx (by simpa [h] using Ideal.mem_span_singleton_self x)

private theorem mul_sum_eq {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (x : R) : ∑ i, x * e i = x := by
  rw [← Finset.mul_sum, he.complete, mul_one]

private theorem sum_mul_eq {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (x : R) : ∑ i, e i * x = x := by
  rw [← Finset.sum_mul, he.complete, one_mul]

private theorem exists_family (hl : P_77.left R) (hr : P_77.right R) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, CU (e i)) ∧ (∀ i, RU (e i)) := by
  obtain ⟨κ, _, x, hx, hxcu⟩ := exists_family_left hl
  obtain ⟨ι, _, y, hy, hycu⟩ := exists_family_left (R := Rᵐᵒᵖ) hr
  have hidem : ∀ i, IsIdempotentElem (unop (y i)) := fun i =>
    show unop (y i) * unop (y i) = unop (y i) by rw [← unop_mul, (hy.idem i).eq]
  refine ⟨ι, inferInstance, fun i => unop (y i), ⟨⟨hidem, fun i j hij => ?_⟩, ?_⟩,
    fun i => cu_of_family (hidem i) (ru_unop (hycu i)) hx.complete hxcu hx.idem,
    fun i => ru_unop (hycu i)⟩
  · change unop (y i) * unop (y j) = 0
    rw [← unop_mul, hy.ortho hij.symm, unop_zero]
  · rw [← Finset.unop_sum, hy.complete, unop_one]

/-- All cyclic subideals of a uniform left ideal are comparable. -/
private theorem compare_span {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, CU (e i))
    {U : Ideal R} (hU : IsUniformSubmodule U) {a b : R} (ha : a ∈ U) (hb : b ∈ U) :
    Ideal.span {a} ≤ Ideal.span {b} ∨ Ideal.span {b} ≤ Ideal.span {a} := by
  classical
  let K (i : ι) : Ideal R := U ⊓ LinearMap.ker (LinearMap.mulRight R (e i))
  have hzero : ∃ j, K j = ⊥ := by
    by_contra! hall
    have hne : ∀ s : Finset ι, (U ⊓ s.inf K) ≠ ⊥ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hU.ne_bot
      | insert i s hi ih =>
        rw [Finset.inf_insert, ← inf_assoc, inf_comm U (K i), inf_assoc]
        exact hU.2 (K i) (U ⊓ s.inf K) inf_le_left inf_le_left (hall i) ih
    apply hne Finset.univ
    apply le_bot_iff.mp
    intro x hx
    have hz (i : ι) : x * e i = 0 :=
      (show x ∈ K i from (Finset.inf_le (Finset.mem_univ i) : Finset.univ.inf K ≤ K i) hx.2).2
    simpa [hz] using (mul_sum_eq he x).symm
  obtain ⟨j, hj⟩ := hzero
  have hinj {x y : R} (hx : x ∈ U) (hy : y ∈ U) (hxy : x * e j = y * e j) : x = y := by
    apply sub_eq_zero.mp
    have hm : x - y ∈ K j := ⟨U.sub_mem hx hy, by
      change (x - y) * e j = 0
      rw [sub_mul, hxy, sub_self]⟩
    simpa [hj] using hm
  have cmp {x y : R} (hx : x ∈ U) (hy : y ∈ U) {r : R}
      (h : x * e j = r * (y * e j)) : Ideal.span {x} ≤ Ideal.span {y} := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact mem_span.mpr ⟨r, hinj hx (U.mul_mem_left r hy) (by rwa [mul_assoc])⟩
  rcases hcu j (a * e j) (b * e j) (by simp [mul_assoc, (he.idem j).eq])
    (by simp [mul_assoc, (he.idem j).eq]) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl (cmp ha hb hr)
  · exact Or.inr (cmp hb ha hr)

private theorem exists_finite_dominator {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {α : Type*} [PartialOrder α] (f : ι → α)
    (hc : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j ∨ f j ≤ f i) :
    ∃ j ∈ s, ∀ i ∈ s, f i ≤ f j := by
  obtain ⟨j, hj, hmax⟩ := s.exists_maximalFor f hs
  refine ⟨j, hj, fun i hi => ?_⟩
  exact (hc i hi j hj).elim id (fun h => hmax hi h)

private def Dominates {ι : Type*} (e : ι → R) (x : R) (j : ι) : Prop :=
  ∀ i, ∃ c : R, x * e j * c = x * e i

private theorem dominates_of_span_le {ι : Type*} {e : ι → R} {x y : R} {j : ι}
    (hxy : Ideal.span {x} ≤ Ideal.span {y}) (hy : Dominates e y j) :
    Dominates e x j := by
  obtain ⟨r, rfl⟩ := mem_span.mp (hxy (Ideal.mem_span_singleton_self x))
  intro i
  obtain ⟨c, hc⟩ := hy i
  exact ⟨c, by simpa only [mul_assoc] using congrArg (r * ·) hc⟩

/-- A single column dominates all elements of the uniform left ideal. -/
private theorem exists_dominates {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, CU (e i)) (hru : ∀ i, RU (e i))
    {U : Ideal R} (hU : IsUniformSubmodule U) :
    ∃ j, ∀ x ∈ U, Dominates e x j := by
  classical
  obtain ⟨z, _, hz⟩ := Submodule.ne_bot_iff _ |>.mp hU.ne_bot
  have hι : Nonempty ι := by
    by_contra! h
    let : IsEmpty ι := h
    exact hz (by simpa using (mul_sum_eq he z).symm)
  let := hι
  let S := {x : R // x ∈ U ∧ ∃ k, e k * x = x}
  have hpure (x : S) : ∃ j, Dominates e x.val j := by
    obtain ⟨k, hk⟩ := x.property.2
    let f (i : ι) := Ideal.span {op (x.val * e i)}
    obtain ⟨j, _, hmax⟩ := exists_finite_dominator Finset.univ Finset.univ_nonempty f
      (fun i _ j _ => by
        have hrow (i : ι) : e k * (x.val * e i) = x.val * e i := by rw [← mul_assoc, hk]
        rcases hru k _ _ (hrow i) (hrow j) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inl ((Ideal.span_singleton_le_iff_mem _).mpr (mem_span.mpr
            ⟨op r, congrArg op hr⟩))
        · exact Or.inr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_span.mpr
            ⟨op r, congrArg op hr⟩)))
    refine ⟨j, fun i => ?_⟩
    obtain ⟨c, hc⟩ := mem_span.mp (hmax i (Finset.mem_univ _) (Ideal.mem_span_singleton_self _))
    exact ⟨c.unop, (congrArg unop hc).symm⟩
  have hj : ∃ j, ∀ x : S, Dominates e x.val j := by
    by_contra! h
    choose x hx using h
    obtain ⟨k, _, hk⟩ := exists_finite_dominator Finset.univ Finset.univ_nonempty
      (fun i => Ideal.span {(x i).val}) (fun i _ j _ =>
        compare_span he hcu hU (x i).property.1 (x j).property.1)
    obtain ⟨j, hdom⟩ := hpure (x k)
    exact hx j (dominates_of_span_le (hk j (Finset.mem_univ j)) hdom)
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, fun x hx => ?_⟩
  let row (k : ι) : S :=
    ⟨e k * x, U.mul_mem_left _ hx, k, by rw [← mul_assoc, (he.idem k).eq]⟩
  obtain ⟨k, _, hk⟩ := exists_finite_dominator Finset.univ Finset.univ_nonempty
    (fun i => Ideal.span {(row i).val}) (fun i _ j _ =>
      compare_span he hcu hU (row i).property.1 (row j).property.1)
  apply dominates_of_span_le (y := (row k).val) _ (hj (row k))
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [← sum_mul_eq he x]
  exact Submodule.sum_mem _ fun i hi => hk i hi (Ideal.mem_span_singleton_self _)

private theorem uniserial_graph {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, CU (e i)) {U : Ideal R}
    (hU : IsUniformSubmodule U) {j : ι}
    (hsolve : ∀ i, ∃ c : R, ∀ x ∈ U, x * e j * c = x * e i) :
    ∃ D : Ideal R, (∃ C : Ideal R, IsCompl D C) ∧ IsEssentialIn U D := by
  classical
  choose c hc using hsolve
  let a (i : ι) := if i = j then 1 else c i
  have ha (i : ι) (x : R) (hx : x ∈ U) : x * e j * a i = x * e i := by
    by_cases h : i = j
    · subst i
      simp [a]
    · simpa [a, h] using hc i x hx
  let d := ∑ i, e j * a i * e i
  have hd₁ : e j * d = d := by
    simp only [d, Finset.mul_sum, ← mul_assoc, (he.idem j).eq]
  have hd₂ : d * e j = e j := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_eq_single j]
    · simp [a, (he.idem j).eq]
    · intro i _ hi
      rw [mul_assoc, he.ortho hi, mul_zero]
    · simp
  have hd : IsIdempotentElem d := by
    change d * d = d
    calc
      d * d = d * (e j * d) := by rw [hd₁]
      _ = d := by rw [← mul_assoc, hd₂, hd₁]
  let D : Ideal R := Ideal.span {d}
  have hUD : U ≤ D := by
    intro x hx
    have hx' : x * d = x := by
      simp only [d, Finset.mul_sum, ← mul_assoc, ha _ _ hx, mul_assoc x, (he.idem _).eq]
      exact mul_sum_eq he x
    exact mem_span.mpr ⟨x, hx'.symm⟩
  have hCU : CU d := by
    intro x y hx hy
    have k (x : R) (hx : x * d = x) : x * e j * d = x := by
      calc
        x * e j * d = x * (e j * d) := mul_assoc _ _ _
        _ = x := by rw [hd₁, hx]
    rcases hcu j (x * e j) (y * e j) (by rw [mul_assoc, (he.idem _).eq])
        (by rw [mul_assoc, (he.idem _).eq]) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, by simpa only [mul_assoc r, k x hx, k y hy] using congrArg (· * d) hr⟩
    · exact Or.inr ⟨r, by simpa only [mul_assoc r, k x hx, k y hy] using congrArg (· * d) hr⟩
  refine ⟨D, ⟨_, isCompl_span_singleton_idempotent hd⟩, hUD, fun V hVD hV => ?_⟩
  rcases SerialHelpers.chain_of_cu hd hCU U V hUD hVD with h | h
  · rw [inf_eq_left.mpr h]
    exact hU.ne_bot
  · rwa [inf_eq_right.mpr h]

/-- Solvability of the multiplier systems on a left ideal reduces to finite solvability. -/
def SolvesMultipliers (R : Type u) [Ring R] : Prop :=
  ∀ (U : Ideal R) (a b : R),
    (∀ s : Finset U, ∃ c : R, ∀ x ∈ s, (x : R) * a * c = (x : R) * b) →
    (∀ x y : U, Ideal.span {(x : R)} ≤ Ideal.span {(y : R)} ∨
      Ideal.span {(y : R)} ≤ Ideal.span {(x : R)}) →
    ∃ c : R, ∀ x ∈ U, x * a * c = x * b

theorem uniform_splits (hl : P_77.left R) (hr : P_77.right R)
    (hsolve : SolvesMultipliers R) (U : Ideal R) (hU : IsUniformSubmodule U) :
    ∃ D : Ideal R, (∃ C : Ideal R, IsCompl D C) ∧ IsEssentialIn U D := by
  classical
  obtain ⟨ι, _, e, he, hcu, hru⟩ := exists_family hl hr
  obtain ⟨j, hj⟩ := exists_dominates he hcu hru hU
  apply uniserial_graph he hcu hU (j := j)
  intro i
  apply hsolve U (e j) (e i) _ (fun x y => compare_span he hcu hU x.property y.property)
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨y, _, hy⟩ := exists_finite_dominator s hs (fun z => Ideal.span {(z : R)})
      (fun x _ y _ => compare_span he hcu hU x.property y.property)
    obtain ⟨c, hc⟩ := hj y y.property i
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_span.mp (hy x hx (Ideal.mem_span_singleton_self _))
    rw [hr]
    simpa only [mul_assoc] using congrArg (r * ·) hc
  · exact ⟨0, fun _ hx => (hs ⟨_, hx⟩).elim⟩

end DartLean.SerialUniformGraph
