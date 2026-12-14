module

public import DartLean.Slop.RingTheorems.T_102219.Hulls

@[expose] public section

/-! # The trace of the Ore equations in a right injective hull -/

namespace DartLean.BilateralFPF

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The left ideal of common multipliers of a finite family of Ore equations. -/
def oreColon {J : Type*} (a s : J → R) : Ideal R where
  carrier := {c | ∀ j, ∃ b : R, c * a j = b * s j}
  zero_mem' := fun j => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy j
    obtain ⟨b, hb⟩ := hx j
    obtain ⟨c, hc⟩ := hy j
    exact ⟨b + c, by rw [add_mul, hb, hc, add_mul]⟩
  smul_mem' := by
    intro r x hx j
    obtain ⟨b, hb⟩ := hx j
    exact ⟨r * b, by change (r * x) * a j = (r * b) * s j; rw [mul_assoc, hb, mul_assoc]⟩

private theorem exists_smul_eq_of_injective {S E : Type u} [Ring S] [AddCommGroup E] [Module S E]
    (hE : Module.Injective S E) {s : S} (hs : ∀ x : S, x * s = 0 → x = 0) (v : E) :
    ∃ z : E, s • z = v := by
  let f := LinearMap.mulRight S s
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (show ∀ x, f x = 0 → x = 0 from hs))
  obtain ⟨g, hg⟩ := hE.out f hf (LinearMap.toSpanSingleton S E v)
  refine ⟨g 1, ?_⟩
  rw [← map_smul, smul_eq_mul, mul_one]
  simpa [f] using hg 1

/-- The Ore colon has no common right annihilator in a simple Artinian quotient of either hull.
A finite family of equations in the right injective hull produces the required faithful module. -/
theorem oreColon_annihilator {A : Type u} [Ring A] [IsSimpleRing A] [IsSemisimpleRing Aᵐᵒᵖ]
    (h79 : P_79.right R) (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f)
    {J : Type*} [Finite J] (a s : J → R) (hs : ∀ j, s j ∈ nonZeroDivisors R)
    (hu : ∀ j, IsUnit (f (s j))) (x : A)
    (hx : ∀ c ∈ oreColon a s, f c * x = 0) : x = 0 := by
  classical
  by_contra hx0
  have h1 : (1 : A) ∈ Submodule.span Aᵐᵒᵖ (Set.range fun r : R => f r * x) :=
    (span_orbit f hf hx0).symm ▸ Submodule.mem_top
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  choose r hr using fun t : T => hT t.property
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := Rᵐᵒᵖ) Rᵐᵒᵖ
  have hs' (j : J) (b : Rᵐᵒᵖ) (hb : b * op (s j) = 0) : b = 0 :=
    unop_injective ((mem_nonZeroDivisors_iff.mp (hs j)).1 _ (congrArg unop hb))
  choose z hz using fun ij : T × J => exists_smul_eq_of_injective hι.injective_module
    (hs' ij.2) (ι (op (r ij.1 * a ij.2)))
  let N := Submodule.span Rᵐᵒᵖ (Set.range z ∪ {ι 1})
  have hN : LinearMap.range ι ≤ N := by
    rintro _ ⟨b, rfl⟩
    have h := N.smul_mem b (Submodule.subset_span (Or.inr (Set.mem_singleton (ι 1))))
    simpa [← map_smul, smul_eq_mul] using h
  have : Module.Finite Rᵐᵒᵖ N := Module.Finite.of_fg (Submodule.fg_span
    ((Set.finite_range z).union (Set.finite_singleton _)))
  obtain ⟨n, g, v, hg, hsum⟩ := FPFHullTrace.exists_trace hι h79 N hN
  have hcoeff (i : Fin n) : ∀ y ∈ N, ∃ b : R, g i y = ι (op b) ∧ f b = 0 := by
    obtain ⟨u, hu'⟩ := hg i _ (hN ⟨1, rfl⟩)
    let u' := u.unop
    have hbase (b : R) : g i (ι (op b)) = ι (op (u' * b)) := by
      have h := congrArg (fun y : E => (op b : Rᵐᵒᵖ) • y) hu'
      have h' : (g i) (ι (op b)) = ι (op b * u) := by
        simpa only [← map_smul, smul_eq_mul, mul_one] using h.symm
      rw [h', op_mul, op_unop]
    have hgen (t : T) (j : J) : ∃ w : R, g i (z (t, j)) = ι (op w) ∧
        u' * (r t * a j) = w * s j := by
      obtain ⟨w, hw⟩ := hg i _ (Submodule.subset_span (Or.inl ⟨(t, j), rfl⟩))
      refine ⟨w.unop, hw.symm, op_injective (hι.injective_map ?_)⟩
      have h := congrArg (g i) (hz (t, j))
      rw [map_smul, ← hw, hbase] at h
      have h' : ι (op (u' * (r t * a j))) = ι (op (s j) * w) := by
        simpa only [← map_smul, smul_eq_mul] using h.symm
      simpa only [op_mul, op_unop] using h'
    have hc (t : T) : u' * r t ∈ oreColon a s := fun j => by
      obtain ⟨w, -, hw⟩ := hgen t j
      exact ⟨w, by simpa only [mul_assoc] using hw⟩
    have hfu : f u' = 0 := by
      let F := LinearMap.mulLeft Aᵐᵒᵖ (f u')
      have hle : Submodule.span Aᵐᵒᵖ (T : Set A) ≤ F.ker := Submodule.span_le.mpr (by
        intro t ht
        change f u' * t = 0
        have hrt : f (r ⟨t, ht⟩) * x = t := hr ⟨t, ht⟩
        rw [← hrt, ← mul_assoc, ← map_mul]
        exact hx _ (hc ⟨t, ht⟩))
      have h := hle h1T
      change f u' * 1 = 0 at h
      rwa [mul_one] at h
    intro y hy
    refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hy
    · rcases hy with ⟨⟨t, j⟩, rfl⟩ | he
      · obtain ⟨w, hw, hw'⟩ := hgen t j
        refine ⟨w, hw, (hu j).mul_left_inj.mp ?_⟩
        have h := congrArg f hw'
        simpa [map_mul, hfu] using h.symm
      · obtain rfl : y = ι 1 := he
        exact ⟨u', hu'.symm, hfu⟩
    · exact ⟨0, by simp, map_zero f⟩
    · rintro y w - - ⟨b, hb, hf'⟩ ⟨c, hc', hc⟩
      exact ⟨b + c, by simp only [map_add, hb, hc', op_add], by simp [hf', hc]⟩
    · rintro b y - ⟨c, hc', hc⟩
      refine ⟨c * b.unop, ?_, by simp [hc]⟩
      change g i (b • y) = ι (op (c * b.unop))
      rw [map_smul, hc', ← map_smul, smul_eq_mul, op_mul, op_unop]
  choose w hw hw0 using fun i => hcoeff i (v i : E) (v i).property
  have hzsum : (∑ i, f (w i)) = 0 := Finset.sum_eq_zero fun i _ => hw0 i
  have hone : (∑ i, w i) = 1 := by
    apply op_injective
    apply hι.injective_map
    calc
      _ = ∑ i, ι (op (w i)) := by
        change ι (opAddEquiv (∑ i, w i)) = _
        rw [map_sum, map_sum]
        rfl
      _ = ι (op 1) := by simpa only [hw, op_one] using hsum
  exact one_ne_zero (by rwa [← map_sum, hone, map_one] at hzsum)

end DartLean.BilateralFPF
