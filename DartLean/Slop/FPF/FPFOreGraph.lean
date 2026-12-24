module

public import DartLean.Slop.FPF.IrreducibleTests

@[expose] public section

/-! # Traces of Ore equations over a right FPF ring

For `b, s ∈ R` the *colon* `{c | c b ∈ R s}` is a left ideal (`colon b s`; `oreColon` is the version
for a finite family of equations). A finitely generated submodule of the right injective hull that
contains `R` is faithful, so its trace is `R` when `R` is right FPF. The values of its maps to `R`
solve the Ore equations.

* `graph_trace`: if a two-sided ideal contains all solutions `u, wᵢ` of `u rᵢ b = wᵢ s`, it is `R`.
* `oreColon_annihilator`: the colon has no common right annihilator at an order where the
  denominators are units.
* `colon_kernel_of_leftRegular`, `colon_kernel_of_supported`: the same at a test.
* `isUnit_of_leftRegular`, `isUnit_of_supported`: hence right-monic elements act invertibly in a
  test under a regularity or support condition.
* `exists_denominators`: the solutions of one Ore equation over a left FPF ring generate the unit left
  ideal. -/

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

/-- Division by a left-cancellable element in an injective module. -/
theorem exists_smul_eq_of_injective {S E : Type u} [Ring S] [AddCommGroup E] [Module S E]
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

namespace DartLean.CrossedFPFOre

open MulOpposite BilateralFPF

variable {R : Type u} [Ring R]

/-- The left ideal of multipliers `c` with `c b ∈ R s`. -/
abbrev colon (b s : R) : Ideal R := oreColon (fun _ : Unit => b) (fun _ => s)

theorem mem_colon {b s c : R} : c ∈ colon b s ↔ ∃ w : R, c * b = w * s :=
  ⟨fun h => h (), fun h _ => h⟩

/-- **The FPF trace of the translated Ore graph.** Adapt the proof of
`BilateralFPF.oreColon_annihilator`: inside `E = E(R_R)` (as an `Rᵐᵒᵖ`-module) pick `zᵢ` with
`s • zᵢ = ι(rᵢ b)` (`s` acts injectively, `E` injective), let `N = span(zᵢ, ι 1) ⊇ ι(R)`,
and apply `FPFHullTrace.exists_trace`. Each trace map sends `ι 1 ↦ ι u` and `zᵢ ↦ ι wᵢ` with
`u rᵢ b = wᵢ s`, so by `hK` all values on `N` lie in `ι(K)` (closure under sums and right
multiples uses that `K` is two-sided); the trace identity gives `1 ∈ K`. -/
theorem graph_trace (h79 : P_79.right R) {ι : Type*} [Finite ι] (s b : R)
    (hs : ∀ x : R, s * x = 0 → x = 0) (r : ι → R) (K : TwoSidedIdeal R)
    (hK : ∀ (u : R) (w : ι → R), (∀ i, u * r i * b = w i * s) → u ∈ K ∧ ∀ i, w i ∈ K) :
    (1 : R) ∈ K := by
  classical
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := Rᵐᵒᵖ) Rᵐᵒᵖ
  have hs' (x : Rᵐᵒᵖ) (hx : x * op s = 0) : x = 0 :=
    unop_injective (hs _ (by simpa using congrArg unop hx))
  choose z hz using fun i : ι => exists_smul_eq_of_injective hj.injective_module hs'
    (j (op (r i * b)))
  let N := Submodule.span Rᵐᵒᵖ (Set.range z ∪ {j 1})
  have hN : LinearMap.range j ≤ N := by
    rintro _ ⟨c, rfl⟩
    have h := N.smul_mem c (Submodule.subset_span (Or.inr (Set.mem_singleton (j 1))))
    simpa [← map_smul, smul_eq_mul] using h
  have : Module.Finite Rᵐᵒᵖ N := Module.Finite.of_fg (Submodule.fg_span
    ((Set.finite_range z).union (Set.finite_singleton _)))
  obtain ⟨n, g, v, hg, hsum⟩ := FPFHullTrace.exists_trace hj h79 N hN
  have hcoeff (i : Fin n) : ∀ y ∈ N, ∃ k ∈ K, g i y = j (op k) := by
    obtain ⟨u, hu'⟩ := hg i _ (hN ⟨1, rfl⟩)
    let u' := u.unop
    have hbase (c : R) : g i (j (op c)) = j (op (u' * c)) := by
      have h := congrArg (fun y : E => (op c : Rᵐᵒᵖ) • y) hu'
      have h' : (g i) (j (op c)) = j (op c * u) := by
        simpa only [← map_smul, smul_eq_mul, mul_one] using h.symm
      rw [h', op_mul, op_unop]
    have hgen (k : ι) : ∃ w : R, g i (z k) = j (op w) ∧ u' * (r k * b) = w * s := by
      obtain ⟨w, hw⟩ := hg i _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
      refine ⟨w.unop, hw.symm, op_injective (hj.injective_map ?_)⟩
      have h := congrArg (g i) (hz k)
      rw [map_smul, ← hw, hbase] at h
      have h' : j (op (u' * (r k * b))) = j (op s * w) := by
        simpa only [← map_smul, smul_eq_mul] using h.symm
      simpa only [op_mul, op_unop] using h'
    choose w hw hw' using hgen
    have hKu := hK u' w fun k => by rw [mul_assoc]; exact hw' k
    intro y hy
    refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hy
    · rcases hy with ⟨k, rfl⟩ | he
      · exact ⟨w k, hKu.2 k, hw k⟩
      · obtain rfl : y = j 1 := he
        exact ⟨u', hKu.1, hu'.symm⟩
    · exact ⟨0, K.zero_mem, by simp⟩
    · rintro y y' - - ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
      exact ⟨c + d, K.add_mem hc hd, by simp only [map_add, hc', hd', op_add]⟩
    · rintro a y - ⟨c, hc, hc'⟩
      refine ⟨c * a.unop, K.mul_mem_right _ _ hc, ?_⟩
      change g i (a • y) = j (op (c * a.unop))
      rw [map_smul, hc', ← map_smul, smul_eq_mul, op_mul, op_unop]
  choose w hw hw0 using fun i => hcoeff i (v i : E) (v i).property
  have hone : (∑ i, w i) = 1 := by
    apply op_injective
    apply hj.injective_map
    calc
      _ = ∑ i, j (op (w i)) := by
        change j (opAddEquiv (∑ i, w i)) = _
        rw [map_sum, map_sum]
        rfl
      _ = j (op 1) := by simpa only [hw0, op_one] using hsum
  rw [← hone]
  exact sum_mem fun i _ => hw i

/-- **Zero common kernel of the colon at a left-regular image.** From `graph_trace` with
`K = ker π` and the family of `Test.exists_spanning`: `u rᵢ ∈ C_b` gives `π(u) = 0`, and then
`π(wᵢ) π(s) = π(u rᵢ b) = 0` gives `π(wᵢ) = 0`; `1 ∉ ker π` since `V ≠ 0`. -/
theorem colon_kernel_of_leftRegular (h79 : P_79.right R) (t : Test R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) (hℓ : t.LeftRegular s) (b : R) {v : t.V}
    (hv : ∀ c ∈ colon b s, t.π c v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨k, r, hr⟩ := t.exists_spanning hv0
  have hu (u : R) (w : Fin k → R) (h : ∀ i, u * r i * b = w i * s) : t.π u = 0 :=
    hr u fun i => hv _ (mem_colon.mpr ⟨w i, h i⟩)
  have h1 := graph_trace h79 s b hs r t.ker fun u w h => by
    refine ⟨(TwoSidedIdeal.mem_ker _).mpr (hu u w h), fun i => (TwoSidedIdeal.mem_ker _).mpr ?_⟩
    apply hℓ
    rw [← h i, map_mul, map_mul, hu u w h, zero_mul, zero_mul]
  rw [TwoSidedIdeal.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- **Zero common kernel of the colon for a supported numerator.** From `graph_trace` with
`K = {x | ∃ z ∈ I, π x = π z}` (a proper two-sided ideal since no `z ∈ I` has `π z = 1`):
`π(u) = 0` as before, and `wᵢ s = u rᵢ b ∈ I` gives `wᵢ ∈ I`. -/
theorem colon_kernel_of_supported (h79 : P_79.right R) (t : Test R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) (I : TwoSidedIdeal R) (hsI : ∀ w : R, w * s ∈ I → w ∈ I)
    (hI : ∀ z ∈ I, t.π z ≠ 1) {b : R} (hb : b ∈ I) {v : t.V}
    (hv : ∀ c ∈ colon b s, t.π c v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨k, r, hr⟩ := t.exists_spanning hv0
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | ∃ z ∈ I, t.π x = t.π z}
    ⟨0, I.zero_mem, rfl⟩
    (by
      rintro x y ⟨z, hz, hxz⟩ ⟨z', hz', hyz⟩
      exact ⟨z + z', I.add_mem hz hz', by rw [map_add, map_add, hxz, hyz]⟩)
    (by
      rintro x ⟨z, hz, hxz⟩
      exact ⟨-z, I.neg_mem hz, by rw [map_neg, map_neg, hxz]⟩)
    (by
      rintro x y ⟨z, hz, hyz⟩
      exact ⟨x * z, I.mul_mem_left _ _ hz, by rw [map_mul, map_mul, hyz]⟩)
    (by
      rintro x y ⟨z, hz, hxz⟩
      exact ⟨z * y, I.mul_mem_right _ _ hz, by rw [map_mul, map_mul, hxz]⟩)
  have hKmem (x : R) : x ∈ K ↔ ∃ z ∈ I, t.π x = t.π z := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have h1 : (1 : R) ∈ K := graph_trace h79 s b hs r K fun u w h => by
    have hu : t.π u = 0 := hr u fun i => hv _ (mem_colon.mpr ⟨w i, h i⟩)
    refine ⟨(hKmem _).mpr ⟨0, I.zero_mem, by rw [hu, map_zero]⟩, fun i =>
      (hKmem _).mpr ⟨w i, hsI _ ?_, rfl⟩⟩
    rw [← h i]
    exact I.mul_mem_left _ _ hb
  obtain ⟨z, hz, h1z⟩ := (hKmem 1).mp h1
  exact hI z hz (by rw [← h1z, map_one])

/-- **A right-monic element with left-regular image acts invertibly** Apply `ker_eq_bot_of_clears` with `W = π(R)`: for `a = π(b)` and
`0 ≠ v ∈ im a`, `colon_kernel_of_leftRegular` gives `c ∈ C_b` with `π(c) v ≠ 0`, and
`c b = w s` gives `π(c) a = π(w) π(s)`. An injective endomorphism of a finite-dimensional space
is a unit. -/
theorem isUnit_of_leftRegular (h79 : P_79.right R) (t : Test R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) (hℓ : t.LeftRegular s) : IsUnit (t.π s) := by
  have hker := ker_eq_bot_of_clears t (Set.range t.π) ⟨1, ⟨1, map_one _⟩, one_ne_zero⟩
    (by rintro _ ⟨b, rfl⟩ r; exact ⟨b * r, map_mul _ _ _⟩) (t.π s) (by
      rintro _ ⟨b, rfl⟩ v - hv
      by_contra! h
      refine hv (colon_kernel_of_leftRegular h79 t hs hℓ b fun c hc => ?_)
      obtain ⟨w, hw⟩ := mem_colon.mp hc
      exact h c (t.π w) (by rw [← map_mul, hw, map_mul]))
  exact (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker

/-- **Proper supported images pass automatically** Let `Z = ker H.hom`. Since
`H.hom c` is a unit, `w c ∈ Z → w ∈ Z`. Apply `ker_eq_bot_of_clears` with `W = π(Z)`
(nonzero by `hZ`): for `a = π(b)`, `b ∈ Z`, `colon_kernel_of_supported` gives `c' ∈ C_b` with
`π(c') v ≠ 0`, and `c' b = w c` gives `π(c') a = π(w) π(c)`. -/
theorem isUnit_of_supported (h79 : P_79.right R) (H : OreHull R)
    (hH : ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0) (t : Test R)
    (hZ : ¬ TwoSidedIdeal.ker H.hom ≤ t.ker) (hZ' : ∀ z ∈ TwoSidedIdeal.ker H.hom, t.π z ≠ 1)
    {c : R} (hc : IsUnit (H.hom c)) : IsUnit (t.π c) := by
  have hs : ∀ x : R, c * x = 0 → x = 0 := (hH c).mp hc
  have hsI (w : R) (hw : w * c ∈ TwoSidedIdeal.ker H.hom) : w ∈ TwoSidedIdeal.ker H.hom := by
    rw [TwoSidedIdeal.mem_ker, map_mul] at hw
    rw [TwoSidedIdeal.mem_ker]
    exact hc.mul_left_eq_zero.mp hw
  obtain ⟨z₀, hz₀, hz₀0⟩ := Set.not_subset.mp hZ
  have hker := ker_eq_bot_of_clears t
    {a | ∃ z ∈ TwoSidedIdeal.ker H.hom, t.π z = a}
    ⟨t.π z₀, ⟨z₀, hz₀, rfl⟩, fun h => hz₀0 ((TwoSidedIdeal.mem_ker _).mpr h)⟩
    (by
      rintro _ ⟨z, hz, rfl⟩ r
      exact ⟨z * r, (TwoSidedIdeal.ker H.hom).mul_mem_right _ _ hz, map_mul _ _ _⟩)
    (t.π c) (by
      rintro _ ⟨b, hb, rfl⟩ v - hv
      by_contra! h
      refine hv (colon_kernel_of_supported h79 t hs _ hsI hZ' hb fun c' hc' => ?_)
      obtain ⟨w, hw⟩ := mem_colon.mp hc'
      exact h c' (t.π w) (by rw [← map_mul, hw, map_mul]))
  exact (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker

/-- The Ore graph at a left order (`BilateralFPF.oreColon_annihilator`). -/
theorem LeftOrder.colon_annihilator (o : LeftOrder R) (h79 : P_79.right R) (b s : R) (hs : s ∈ nonZeroDivisors R)
    (hu : IsUnit (o.f s)) (x : o.A)
    (hx : ∀ c ∈ oreColon (fun _ : Unit => b) (fun _ => s), o.f c * x = 0) : x = 0 :=
  oreColon_annihilator h79 o.f (Or.inl o.clears) _ _ (fun _ => hs) (fun _ => hu) x hx

/-- **Solutions of an Ore equation over a left FPF ring.** For `s` regular, finitely many solutions
`a dᵢ = s bᵢ` have `dᵢ`, `bᵢ` generating the unit left ideal: apply the FPF trace to the faithful
module `R² / R (a, -s)`. -/
theorem exists_denominators (hfpf : P_79.{u}.left R) (a s : R)
    (hs : s ∈ nonZeroDivisors R) :
    ∃ (n : ℕ) (d : Fin n → R), ∃ (b c k : Fin n → R),
      (∀ i, a * d i = s * b i) ∧ (∑ i, (c i * d i + k i * b i)) = 1 := by
  classical
  have hsL := (mem_nonZeroDivisors_iff.mp hs).2
  let K : Submodule R (R × R) := R ∙ ((a, -s) : R × R)
  let q := K.mkQ
  have hinj (r : R) (hr : q (r, 0) = 0) : r = 0 := by
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero K).mp hr)
    have hzs : z * s = 0 := by simpa using congrArg Prod.snd hz
    simpa [hsL z hzs] using (congrArg Prod.fst hz).symm
  have hfaith : FaithfulSMul R ((R × R) ⧸ K) := ⟨fun {r₁ r₂} h => by
    have h' := h (q (1, 0))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at h'
    exact sub_eq_zero.mp (hinj _ (by simpa using h'))⟩
  obtain ⟨n, f, hf⟩ := hfpf _ inferInstance hfaith
  obtain ⟨w, hw⟩ := hf 1
  let F (i : Fin n) : R × R →ₗ[R] R := f.comp ((LinearMap.single R _ i).comp q)
  let d (i : Fin n) := F i (1, 0)
  let b (i : Fin n) := F i (0, 1)
  have hF (i : Fin n) (r t : R) : F i (r, t) = r * d i + t * b i := by
    rw [show (r, t) = r • ((1, 0) : R × R) + t • ((0, 1) : R × R) by simp,
      map_add, map_smul, map_smul]
    rfl
  have hab (i : Fin n) : a * d i = s * b i := by
    have hzero : q (a, -s) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_span_singleton_self _)
    have hi := hF i a (-s)
    have hFi : F i (a, -s) = 0 := by simp [F, hzero]
    rw [hFi, neg_mul, ← sub_eq_add_neg] at hi
    exact sub_eq_zero.mp hi.symm
  choose p hp using fun i => Submodule.mkQ_surjective K (w i)
  refine ⟨n, d, b, fun i => (p i).1, fun i => (p i).2, hab, ?_⟩
  calc
    _ = ∑ i, f (Pi.single i (w i)) := Finset.sum_congr rfl fun i _ => by
      rw [← hF i]
      change f (Pi.single i (q (p i))) = _
      rw [hp i]
    _ = 1 := by rw [← map_sum, Finset.univ_sum_single, hw]

end DartLean.CrossedFPFOre
