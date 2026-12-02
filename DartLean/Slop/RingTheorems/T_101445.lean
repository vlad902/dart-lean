module

public import DartLean.Slop.Distributive.DistribSITwoPrimal
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Injectivity.SelfInjective

@[expose] public section

/-! # Opposite distributivity for semicommutative self-injective rings

Right distributivity and left self-injectivity give right divisibility comparison
on complementary central idempotents. Semicommutativity carries such comparison
over to the right annihilators of two elements. An ordered pair of annihilators
gives a left colon with zero right annihilator by left self-injectivity. On each
central corner, cancellation modulo that colon's annihilator cuts gives one of
the left comparisons. Coset interpolation then makes a comparison exact.

No published source is known.
-/

universe u

namespace DartLean.DistribSI

open FibredChain MulOpposite

variable {R : Type u} [Ring R]

/-! ## Coset interpolation for centrally closed right ideals

Testing by principal right ideals gives a candidate satisfying every principal bound.
On a central corner where a coset misses that candidate, its direction must be
contained in every other direction. Its center then solves the problem on that
corner. Left self-injectivity patches the central solutions.
-/

private theorem mul_mem_right (K : Ideal Rᵐᵒᵖ) {x : R} (hx : op x ∈ K) (r : R) :
    op (x * r) ∈ K := by
  rw [op_mul]; exact K.mul_mem_left _ hx

/-- Membership in a right ideal can be tested on a central join whenever the ideal
is centrally closed. This includes kernels of equations `a x b = 0` in a
semicommutative ring. -/
def IsCentrallyClosed (K : Ideal Rᵐᵒᵖ) : Prop :=
  ∀ (D : Set R) (e x : R), (∀ d ∈ D, IsCI d) → IsCI e →
    (∀ d ∈ D, d * e = d) →
    (∀ y : R, (∀ d ∈ D, y * d = 0) → y * e = 0) →
    (∀ d ∈ D, op (x * d) ∈ K) → op (x * e) ∈ K

private theorem largest_mem (h : Hyp0 R) (K : Ideal Rᵐᵒᵖ) (hK : IsCentrallyClosed K) (x : R) :
    ∃ e, IsCI e ∧ op (x * e) ∈ K ∧
      ∀ f, IsCI f → op (x * f) ∈ K → f * e = f :=
  DistribSITwoPrimal.exists_largest h (fun e => op (x * e) ∈ K)
    (fun e f _ hxe _ => by rw [← mul_assoc]; exact mul_mem_right K hxe f)
    (fun D e hD _ he hde hz => hK D e x (fun d hd => (hD d hd).1) he hde hz
      (fun d hd => (hD d hd).2))

private theorem exists_bad_corner (h : Hyp0 R) (K : Ideal Rᵐᵒᵖ) (hK : IsCentrallyClosed K)
    {x e : R} (he : IsCI e) (hx : op (x * e) ∉ K) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧
      ∀ d, IsCI d → d * f = d → op (x * d) ∈ K → d = 0 := by
  obtain ⟨p, hp, hxp, hpmax⟩ := largest_mem h K hK x
  let f := e * (1 - p)
  have hf : IsCI f := he.mul hp.one_sub
  have hfe : f * e = f := by simp only [f, he.comm (1 - p), mul_assoc, he.mul_self]
  have hfp : f * p = 0 := by rw [show f = e * (1 - p) from rfl, mul_assoc,
    hp.one_sub.comm p, hp.mul_one_sub, mul_zero]
  have hf0 : f ≠ 0 := by
    intro hz
    have hep : e * p = e := by
      change e * (1 - p) = 0 at hz
      rw [mul_sub, mul_one, sub_eq_zero] at hz
      exact hz.symm
    apply hx
    rw [← hep, he.comm p, ← mul_assoc]
    exact mul_mem_right K hxp e
  refine ⟨f, hf, hf0, hfe, fun d hd hdf hxd => ?_⟩
  have hdp := hpmax d hd hxd
  calc d = d * f * p := by rw [hdf, hdp]
    _ = 0 := by rw [mul_assoc, hfp, mul_zero]

private def IsBound {ι : Type u} (K : ι → Ideal Rᵐᵒᵖ) (i : ι) (e a : R) : Prop :=
  ∀ x : R, op x ∈ K i → ∃ t : R, x * e = a * t

private theorem exists_mul_bounds (h : Hyp0 R) {ι : Type u} (K : ι → Ideal Rᵐᵒᵖ) (w : ι → R)
    (hfin : ∀ F : Finset ι, ∃ y : R, ∀ i ∈ F, op (y - w i) ∈ K i) :
    ∃ y : R, ∀ i e a, IsCI e → IsBound K i e a → ∃ t, (y - w i) * e = a * t := by
  classical
  let κ := Σ i : ι, { p : R × R × R // IsCI p.1 ∧ IsBound K i p.1 p.2.1 ∧
    p.2.2 * p.2.1 = 0 }
  let v : κ → R := fun p => p.2.val.2.2 * p.2.val.1
  let b : κ → R := fun p => v p * w p.1
  obtain ⟨y, hy⟩ := baer_mul h.inj v b fun t ht => by
    obtain ⟨z, hz⟩ := hfin (t.support.image Sigma.fst)
    have hval : ∀ p ∈ t.support, b p = v p * z := by
      intro p hp
      obtain ⟨c, hc⟩ := p.2.property.2.1 (z - w p.1) (hz p.1 (Finset.mem_image_of_mem _ hp))
      have hc0 : p.2.val.2.2 * ((z - w p.1) * p.2.val.1) = 0 := by
        rw [hc, ← mul_assoc, p.2.property.2.2, zero_mul]
      change _ * w p.1 = _ * z
      rw [← p.2.property.1.comm (z - w p.1), ← mul_assoc, mul_sub, sub_eq_zero] at hc0
      exact hc0.symm
    rw [Finset.sum_congr rfl (fun p hp => by rw [hval p hp, ← mul_assoc]), ← Finset.sum_mul, ht,
      zero_mul]
  refine ⟨y, fun i e a he hbound => ?_⟩
  obtain ⟨t, ht⟩ := exists_eq_mul_of_leftAnn_le h.inj (a := a) (b := (y - w i) * e)
    fun m hm => by
      have hh := hy ⟨i, ⟨(e, a, m), he, hbound, hm⟩⟩
      change m * e * y = m * e * w i at hh
      rw [← he.comm (y - w i), ← mul_assoc, mul_sub, hh, sub_self]
  exact ⟨t, ht⟩

theorem cosets_of_finitely_solvable (h : Hyp0 R) {ι : Type u} (K : ι → Ideal Rᵐᵒᵖ)
    (hK : ∀ i, IsCentrallyClosed (K i)) (w : ι → R)
    (hfin : ∀ F : Finset ι, ∃ y : R, ∀ i ∈ F, op (y - w i) ∈ K i) :
    ∃ y : R, ∀ i, op (y - w i) ∈ K i := by
  classical
  obtain ⟨y, hy⟩ := exists_mul_bounds h K w hfin
  have hlocal : ∀ e, IsCI e → e ≠ 0 →
      ∃ g, IsCI g ∧ g ≠ 0 ∧ g * e = g ∧ ∃ x, ∀ i, op ((x - w i) * g) ∈ K i := by
    intro e he he0
    by_cases hye : ∀ i, op ((y - w i) * e) ∈ K i
    · exact ⟨e, he, he0, he.mul_self, y, hye⟩
    obtain ⟨i, hi⟩ := not_forall.mp hye
    obtain ⟨f, hf, hf0, hfe, hbad⟩ := exists_bad_corner h (K i) (hK i) he hi
    have hle : ∀ j z, op z ∈ K i → op (z * f) ∈ K j := by
      intro j z hz
      by_contra hn
      obtain ⟨g, hg, hg0, hgf, hg_bad⟩ := exists_bad_corner h (K j) (hK j) hf hn
      have hb : IsBound K j g z := by
        intro x hx
        obtain ⟨p, hp, ⟨t, ht⟩, ⟨s, hs⟩⟩ := compare h x z
        have hpg : p * g = 0 := by
          refine hg_bad _ (hp.mul hg) ?_ ?_
          · rw [mul_assoc, hg.mul_self]
          · rw [← mul_assoc, ht]
            exact mul_mem_right _ (mul_mem_right _ hx t) g
        refine ⟨s * g, ?_⟩
        rw [← mul_assoc, ← hs, mul_assoc, sub_mul, one_mul, hpg, sub_zero]
      obtain ⟨t, ht⟩ := hy j g z hg hb
      obtain ⟨a, ha⟩ := hfin {i, j}
      have hai := ha i (by simp)
      have haj := ha j (by simp)
      obtain ⟨s, hs⟩ := hb _ haj
      have hsum : (y - w i) * g =
          (y - w j) * g - (a - w j) * g + (a - w i) * g := by
        rw [← sub_mul, ← add_mul]; congr 1; abel
      have hm : op ((y - w i) * g) ∈ K i := by
        rw [hsum, op_add, op_sub, ht, hs]
        exact (K i).add_mem ((K i).sub_mem (mul_mem_right _ hz t) (mul_mem_right _ hz s))
          (mul_mem_right _ hai g)
      exact hg0 (hbad g hg hgf hm)
    refine ⟨f, hf, hf0, hfe, w i, fun j => ?_⟩
    obtain ⟨a, ha⟩ := hfin {i, j}
    have hai := ha i (by simp)
    have haj := ha j (by simp)
    rw [show (w i - w j) * f = (a - w j) * f - (a - w i) * f by
      rw [← sub_mul]; congr 1; abel, op_sub]
    exact (K j).sub_mem (mul_mem_right _ haj f) (hle j _ hai)
  let P : R → Prop := fun e => ∃ x, ∀ i, op ((x - w i) * e) ∈ K i
  obtain ⟨e, he, hPe, hemax⟩ := DistribSITwoPrimal.exists_largest h P
    (by
      rintro e f - ⟨x, hx⟩ -
      exact ⟨x, fun i => by rw [← mul_assoc]; exact mul_mem_right _ (hx i) f⟩)
    (by
      intro D e hD hpair he hde hz
      let g : R → R := fun d => if hd : d ∈ D then ((hD d hd).2).choose else 0
      obtain ⟨x, hx⟩ := glue h D (fun d hd => (hD d hd).1) hpair g
      refine ⟨x, fun i => hK i D e (x - w i) (fun d hd => (hD d hd).1) he hde hz
        fun d hd => ?_⟩
      rw [sub_mul, hx d hd, show g d = ((hD d hd).2).choose by simp [g, hd], ← sub_mul]
      exact ((hD d hd).2).choose_spec i)
  have he1 : e = 1 := by
    by_contra hn
    obtain ⟨d, hd, hd0, hde, hPd⟩ := hlocal (1 - e) he.one_sub (sub_ne_zero.mpr (Ne.symm hn))
    have h := hemax d hd hPd
    rw [mul_sub, mul_one, h, sub_self] at hde
    exact hd0 hde.symm
  obtain ⟨x, hx⟩ := hPe
  exact ⟨x, fun i => by simpa [he1] using hx i⟩

end DartLean.DistribSI

namespace DartLean

namespace SemicommDistribSI

open FibredChain DistribSI MulOpposite

variable {R : Type u} [Ring R]

private theorem mul_eq_zero_of_factor (hs : P_32 R) {a b x : R}
    (hab : ∃ t, a = b * t) (hx : b * x = 0) : a * x = 0 := by
  obtain ⟨t, rfl⟩ := hab
  exact hs b x hx t

private theorem mem_two_gen {a b : R} (L : Ideal R) (ha : a ∈ L) (hb : b ∈ L)
    (h : Hyp0 R) : ∃ c ∈ L, (∃ t, a = c * t) ∧ (∃ t, b = c * t) := by
  obtain ⟨e, he, ⟨r, hr⟩, ⟨s, hs⟩⟩ := compare h a b
  let c := a * e + b * (1 - e)
  have hc : c ∈ L := by
    dsimp [c]
    rw [← he.comm a, ← he.one_sub.comm b]
    exact L.add_mem (L.mul_mem_left e ha) (L.mul_mem_left (1 - e) hb)
  have hce : c * e = a * e := by
    dsimp [c]
    rw [add_mul, mul_assoc a e, he.mul_self, mul_assoc b, he.one_sub.comm e,
      he.mul_one_sub, mul_zero, add_zero]
  have hc' : c * (1 - e) = b * (1 - e) := by
    dsimp [c]
    rw [add_mul, mul_assoc a e, he.mul_one_sub, mul_zero,
      mul_assoc b, he.one_sub.mul_self, zero_add]
  refine ⟨c, hc, ⟨e + (1 - e) * s, ?_⟩, ⟨e * r + (1 - e), ?_⟩⟩
  · have hs' : b * (1 - e) * s = a * (1 - e) := by
      rw [mul_assoc, he.one_sub.comm s, ← mul_assoc, ← hs, mul_assoc, he.one_sub.mul_self]
    rw [mul_add, ← mul_assoc, hce, hc', hs', ← mul_add, add_sub_cancel, mul_one]
  · have hr' : a * e * r = b * e := by
      rw [mul_assoc, he.comm r, ← mul_assoc, ← hr, mul_assoc, he.mul_self]
    rw [mul_add, ← mul_assoc, hce, hc', hr', ← mul_add, add_sub_cancel, mul_one]

private theorem mem_finite_gen (h : Hyp0 R) (L : Ideal R) (F : Finset L) :
    ∃ c ∈ L, ∀ b ∈ F, ∃ t : R, (b : R) = c * t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, L.zero_mem, by simp⟩
  | insert b F _ ih =>
    obtain ⟨c, hc, hF⟩ := ih
    obtain ⟨d, hd, hb, ⟨r, rfl⟩⟩ := mem_two_gen L b.property hc h
    refine ⟨d, hd, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hb
    · obtain ⟨t, ht⟩ := hF a ha
      exact ⟨r * t, ht.trans (mul_assoc _ _ _)⟩

private def colon (u v : R) : Ideal R where
  carrier := {b | ∃ c, b * v = c * u}
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [add_mul, hc, hd, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' r b := by
    rintro ⟨c, hc⟩
    exact ⟨r * c, by simpa only [smul_eq_mul, mul_assoc] using congrArg (r * ·) hc⟩

private theorem colon_faithful (h : Hyp0 R) {u v w : R}
    (huv : ∀ x, u * x = 0 → v * x = 0)
    (hw : ∀ b ∈ colon u v, b * w = 0) : w = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_of_leftAnn_le h.inj (a := v) (b := w) fun b hb =>
    hw b ⟨0, by rw [hb, zero_mul]⟩
  obtain ⟨d, e, rfl, hd, he⟩ := exists_add_of_inf_rightAnn h.inj
    (Ideal.span {v}) (Ideal.span {u}) (x := c) (by
      rintro x ⟨hxv, hxu⟩
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hxv
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxu
      rw [mul_assoc]; exact hw b ⟨s, hs.symm⟩)
  rw [mul_add, hd _ (Ideal.mem_span_singleton_self _), zero_add,
    huv e (he _ (Ideal.mem_span_singleton_self _))]

private def mulKernel (hs : P_32 R) (b u : R) : Ideal Rᵐᵒᵖ where
  carrier := {x | b * x.unop * u = 0}
  add_mem' {x y} hx hy := by
    change b * x.unop * u = 0 at hx
    change b * y.unop * u = 0 at hy
    change b * (x + y).unop * u = 0
    rw [unop_add, mul_add, add_mul, hx, hy, zero_add]
  zero_mem' := by change b * unop 0 * u = 0; simp
  smul_mem' c x hx := by
    change b * x.unop * u = 0 at hx
    change b * (c * x).unop * u = 0
    rw [unop_mul, ← mul_assoc b]
    exact hs (b * x.unop) u hx c.unop

private theorem mulKernel_closed (hs : P_32 R) (b u : R) :
    IsCentrallyClosed (mulKernel hs b u) := by
  intro D e x hD he _ hj hx
  change b * (x * e) * u = 0
  rw [mul_assoc b, mul_assoc x, he.comm u, ← mul_assoc, ← mul_assoc]
  refine hj _ (fun d hd => ?_)
  have := hx d hd
  change b * (x * d) * u = 0 at this
  rw [mul_assoc b, mul_assoc x, (hD d hd).comm u, ← mul_assoc, ← mul_assoc] at this
  exact this

private theorem of_all_approx (h : Hyp0 R) (hs : P_32 R) (L : Ideal R)
    (hL : ∀ x, (∀ b ∈ L, b * x = 0) → x = 0) {u v e : R} (he : IsCI e)
    (happrox : ∀ b ∈ L, ∃ t, b * ((t * u - v) * e) = 0) :
    ∃ t, (t * u - v) * e = 0 := by
  classical
  let w : L → R := fun b => (happrox b.val b.property).choose
  have hw (b : L) : b.val * ((w b * u - v) * e) = 0 :=
    (happrox b.val b.property).choose_spec
  let K : L → Ideal Rᵐᵒᵖ := fun b => mulKernel hs (b.val * e) u
  have htransform (b : L) (t : R) :
      op (t - w b) ∈ K b ↔ b.val * ((t * u - v) * e) = 0 := by
    change b.val * e * (t - w b) * u = 0 ↔ _
    have hrew (z : R) : b.val * ((z * u - v) * e) = b.val * e * (z * u - v) := by
      rw [← he.comm, mul_assoc]
    have hwb := hw b
    rw [hrew, mul_sub] at hwb ⊢
    rw [mul_sub, sub_mul, mul_assoc (b.val * e) t, mul_assoc (b.val * e) (w b),
      sub_eq_zero, sub_eq_zero, sub_eq_zero.mp hwb]
  obtain ⟨t, ht⟩ := cosets_of_finitely_solvable h K
    (fun b => mulKernel_closed hs (b.val * e) u) w (by
      intro F
      obtain ⟨c, hc, hF⟩ := mem_finite_gen h L F
      obtain ⟨t, ht⟩ := happrox c hc
      exact ⟨t, fun b hb => (htransform b t).mpr (mul_eq_zero_of_factor hs (hF b hb) ht)⟩)
  exact ⟨t, hL _ (fun b hb => (htransform ⟨b, hb⟩ t).mp (ht ⟨b, hb⟩))⟩

theorem exists_largest_eq (h : Hyp0 R) (b u v : R) :
    ∃ e, IsCI e ∧ (∃ t, (b * (t * u - v)) * e = 0) ∧
      ∀ f, IsCI f → (∃ t, (b * (t * u - v)) * f = 0) → f * e = f := by
  let P : R → Prop := fun e => ∃ t, (b * (t * u - v)) * e = 0
  refine DistribSITwoPrimal.exists_largest h P ?_ ?_
  · rintro e f - ⟨t, ht⟩ -
    exact ⟨t, by rw [← mul_assoc, ht, zero_mul]⟩
  · intro D e hD hpair _ _ hz
    classical
    let g : R → R := fun d => if hd : d ∈ D then ((hD d hd).2).choose else 0
    obtain ⟨x, hx⟩ := glue h D (fun d hd => (hD d hd).1) hpair g
    refine ⟨x, hz _ fun d hd => ?_⟩
    have hc := (hD d hd).1
    have hrew : (b * (x * u - v)) * d = (b * (g d * u - v)) * d := by
      rw [mul_assoc b, sub_mul, mul_assoc x, ← hc.comm u, ← mul_assoc, hx d hd,
        mul_assoc (g d), hc.comm u, ← mul_assoc, ← sub_mul, ← mul_assoc]
    rw [hrew, show g d = ((hD d hd).2).choose by simp [g, hd]]
    exact ((hD d hd).2).choose_spec

private theorem cut_approx {c d u v e r : R} (he : IsCI e)
    (hcv : c * v = d * u) (hd : d * e = c * r * e) :
    c * ((r * u - v) * e) = 0 := by
  rw [← mul_assoc c, mul_sub, sub_mul, hcv, sub_eq_zero, ← mul_assoc c]
  calc c * r * u * e = c * r * e * u := by rw [mul_assoc (c * r) u e, ← he.comm u, ← mul_assoc]
    _ = d * e * u := by rw [← hd]
    _ = d * u * e := by rw [mul_assoc d e u, he.comm u, ← mul_assoc]

private theorem lt_corner_of_no_approx (h : Hyp0 R) {b u v e : R} (he : IsCI e)
    (hn : ¬ ∃ t, (b * (t * u - v)) * e = 0) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧
      ∀ g, IsCI g → g * f = g → (∃ t, (b * (t * u - v)) * g = 0) → g = 0 := by
  obtain ⟨p, hp, ⟨t, ht⟩, hpmax⟩ := exists_largest_eq h b u v
  let f := e * (1 - p)
  have hf : IsCI f := he.mul hp.one_sub
  have hfe : f * e = f := by simp only [f, he.comm (1 - p), mul_assoc, he.mul_self]
  have hfp : f * p = 0 := by rw [show f = e * (1 - p) from rfl, mul_assoc,
    hp.one_sub.comm p, hp.mul_one_sub, mul_zero]
  have hf0 : f ≠ 0 := by
    intro hz
    change e * (1 - p) = 0 at hz
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    exact hn ⟨t, by rw [hz, he.comm p, ← mul_assoc, ht, zero_mul]⟩
  refine ⟨f, hf, hf0, hfe, fun g hg hgf htg => ?_⟩
  calc g = g * f * p := by rw [hgf, hpmax g hg htg]
    _ = 0 := by rw [mul_assoc, hfp, mul_zero]

private theorem local_compare_ordered (h : Hyp0 R) (hs : P_32 R) {u v e : R}
    (huv : ∀ x, u * x = 0 → v * x = 0) (he : IsCI e) (he0 : e ≠ 0) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧
      ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) := by
  by_cases hav : ∀ b ∈ colon u v, ∃ t, b * ((t * u - v) * e) = 0
  · exact ⟨e, he, he0, he.mul_self, Or.inl
      (of_all_approx h hs (colon u v) (fun _ => colon_faithful h huv) he hav)⟩
  push Not at hav
  obtain ⟨b, hb, hbno⟩ := hav
  obtain ⟨f, hf, hf0, hfe, hfno⟩ := lt_corner_of_no_approx h he
    (b := b) (u := u) (v := v) (fun ⟨t, ht⟩ => hbno t (by simpa only [mul_assoc] using ht))
  refine ⟨f, hf, hf0, hfe, Or.inr ?_⟩
  apply of_all_approx h hs (colon u v) (fun _ => colon_faithful h huv) hf
  intro b' hb'
  obtain ⟨c, hc, hbc, hb'c⟩ := mem_two_gen (colon u v) hb hb' h
  obtain ⟨d, hd⟩ := hc
  obtain ⟨p, hp, ⟨r, hr⟩, ⟨s, hs'⟩⟩ := compare h c d
  have hpf : p * f = 0 := by
    refine hfno _ (hp.mul hf) (by rw [mul_assoc, hf.mul_self]) ⟨r, ?_⟩
    rw [mul_assoc b]
    apply mul_eq_zero_of_factor hs hbc
    refine cut_approx (hp.mul hf) hd ?_
    calc d * (p * f) = d * p * f := by rw [mul_assoc]
      _ = c * r * (p * f) := by rw [← hr, mul_assoc d p, mul_assoc d p, ← mul_assoc p p, hp.mul_self]
  have hpf' : (1 - p) * f = f := by rw [sub_mul, one_mul, hpf, sub_zero]
  refine ⟨s, mul_eq_zero_of_factor hs hb'c ?_⟩
  have hcf : c * f = d * (s * f) := by
    calc c * f = c * (1 - p) * f := by rw [mul_assoc, hpf']
      _ = d * (s * f) := by rw [hs', mul_assoc]
  have hzero := cut_approx (c := d) (d := c) (u := v) (v := u) (r := s) hf hd.symm
    (by simpa only [mul_assoc] using hcf)
  have hadd := mul_eq_zero_of_factor hs ⟨s * f, hcf⟩ hzero
  rwa [mul_assoc c, ← mul_assoc f, hf.comm (s * v - u), mul_assoc (s * v - u), hf.mul_self] at hadd

private theorem local_compare_of_factor (h : Hyp0 R) (hs : P_32 R) {u v e : R}
    (he : IsCI e) (he0 : e ≠ 0) (hfac : ∃ t, v * e = u * e * t) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧
      ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) := by
  obtain ⟨f, hf, hf0, hfe, hab⟩ := local_compare_ordered h hs
    (u := u * e) (v := v * e) (fun _ => mul_eq_zero_of_factor hs hfac) he he0
  have heq : ∀ a b t : R, (t * (a * e) - b * e) * f = (t * a - b) * f := by
    intro a b t
    rw [← mul_assoc t a, ← sub_mul, mul_assoc, he.comm f, hfe]
  refine ⟨f, hf, hf0, hfe, ?_⟩
  simpa only [heq] using hab

private theorem local_compare (h : Hyp0 R) (hs : P_32 R) (u v : R) {e : R}
    (he : IsCI e) (he0 : e ≠ 0) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧
      ((∃ t, (t * u - v) * f = 0) ∨ ∃ t, (t * v - u) * f = 0) := by
  obtain ⟨p, hp, ⟨r, hr⟩, ⟨s, hs'⟩⟩ := compare h u v
  by_cases hp0 : p * e = 0
  · have hfac : u * e = v * e * s := by
      conv_lhs =>
        rw [← show (1 - p) * e = e by rw [sub_mul, one_mul, hp0, sub_zero]]
      rw [← mul_assoc, hs', mul_assoc, ← he.comm s, ← mul_assoc]
    obtain ⟨f, hf, hf0, hfe, H⟩ :=
      local_compare_of_factor h hs he he0 ⟨s, hfac⟩
    exact ⟨f, hf, hf0, hfe, H.symm⟩
  · have hfac : v * (p * e) = u * (p * e) * r := by
      calc v * (p * e) = u * r * e := by rw [← mul_assoc, hr]
        _ = u * (p * e) * r := by
          have hrp : u * p * r = u * r := by
            rw [mul_assoc, hp.comm r, ← mul_assoc, ← hr, mul_assoc, hp.mul_self]
          rw [← mul_assoc u p, mul_assoc (u * p) e r, he.comm r, ← mul_assoc, hrp]
    obtain ⟨f, hf, hf0, hfe, H⟩ :=
      local_compare_of_factor h hs (hp.mul he) hp0 ⟨r, hfac⟩
    refine ⟨f, hf, hf0, ?_, H⟩
    rw [← hfe, mul_assoc f, mul_assoc p, he.mul_self]

private theorem compare_left (h : Hyp0 R) (hs : P_32 R) (u v : R) :
    ∃ e, IsCI e ∧ (∃ t, (t * u - v) * e = 0) ∧ (∃ t, (t * v - u) * (1 - e) = 0) := by
  obtain ⟨e, he, hev, he_max⟩ := exists_largest_eq h 1 u v
  obtain ⟨f, hf, hfu, hf_max⟩ := exists_largest_eq h 1 v u
  have hgap : (1 - e) * (1 - f) = 0 := by
    by_contra hn
    obtain ⟨g, hg, hg0, hg_le, hsol⟩ :=
      local_compare h hs u v (he.one_sub.mul hf.one_sub) hn
    have hge : g * e = 0 := by
      rw [← hg_le, mul_assoc, mul_assoc (1 - e), hf.one_sub.comm e,
        ← mul_assoc (1 - e), he.one_sub.comm e, he.mul_one_sub, zero_mul, mul_zero]
    have hgf : g * f = 0 := by
      rw [← hg_le, mul_assoc, mul_assoc (1 - e), hf.one_sub.comm f,
        hf.mul_one_sub, mul_zero, mul_zero]
    rcases hsol with hsol | hsol
    · exact hg0 ((he_max g hg (by simpa only [one_mul] using hsol)).symm.trans hge)
    · exact hg0 ((hf_max g hg (by simpa only [one_mul] using hsol)).symm.trans hgf)
  refine ⟨e, he, by simpa only [one_mul] using hev, ?_⟩
  obtain ⟨t, ht⟩ := hfu
  rw [one_mul] at ht
  have hle : f * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, sub_eq_zero] at hgap
    exact (hf.comm _).trans hgap.symm
  exact ⟨t, by rw [← hle, ← mul_assoc, ht, zero_mul]⟩

private theorem selector (h : Hyp0 R) (hs : P_32 R) (u v : R) :
    ∃ e, IsCI e ∧ (∃ c : R, e * v = c * u) ∧ (∃ c : R, (1 - e) * u = c * v) := by
  obtain ⟨e, he, ⟨t, ht⟩, ⟨s, hs'⟩⟩ := compare_left h hs u v
  rw [sub_mul, sub_eq_zero, mul_assoc, ← he.comm u, ← mul_assoc, ← he.comm v] at ht
  rw [sub_mul, sub_eq_zero, mul_assoc, ← he.one_sub.comm v, ← mul_assoc, ← he.one_sub.comm u] at hs'
  exact ⟨e, he, ⟨t * e, ht.symm⟩, ⟨s * (1 - e), hs'.symm⟩⟩

/-- A central selector for each pair of principal left ideals gives
left distributivity and the left Bézout property. -/
theorem distributive_bezout_of_selector
    (select : ∀ u v : R, ∃ e, IsCI e ∧ (∃ c : R, e * v = c * u) ∧
      (∃ c : R, (1 - e) * u = c * v)) :
    P_104.left R ∧ P_67.left R := by
  constructor
  · intro L J K
    refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
    rintro x ⟨hxL, hxJK⟩
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hxJK
    obtain ⟨e, -, ⟨c, hc⟩, ⟨d, hd⟩⟩ := select j k
    have hJ : e * (j + k) ∈ J := by
      rw [mul_add, hc]; exact J.add_mem (J.mul_mem_left e hj) (J.mul_mem_left c hj)
    have hK : (1 - e) * (j + k) ∈ K := by
      rw [mul_add, hd]
      exact K.add_mem (K.mul_mem_left d hk) (K.mul_mem_left (1 - e) hk)
    have hsum : e * (j + k) + (1 - e) * (j + k) = j + k := by
      rw [← add_mul, add_sub_cancel, one_mul]
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨L.mul_mem_left e hxL, hJ⟩ ⟨L.mul_mem_left (1 - e) hxL, hK⟩
  · refine DistributiveHelpers.isBezout_of_span_pair fun u v => ?_
    obtain ⟨e, he, ⟨c, hc⟩, ⟨d, hd⟩⟩ := select u v
    let a := e * u + (1 - e) * v
    have ha₁ : e * a = e * u := by
      dsimp [a]
      rw [mul_add, ← mul_assoc, he.mul_self, ← mul_assoc, he.mul_one_sub, zero_mul, add_zero]
    have ha₂ : (1 - e) * a = (1 - e) * v := by
      dsimp [a]
      rw [mul_add, ← mul_assoc, he.one_sub.comm e, he.mul_one_sub, zero_mul,
        ← mul_assoc, he.one_sub.mul_self, zero_add]
    refine ⟨a, le_antisymm ?_ ?_⟩
    · rw [sup_le_iff]
      have hsum (x : R) : e * x + (1 - e) * x = x := by rw [← add_mul, add_sub_cancel, one_mul]
      have hdu : (1 - e) * u = d * ((1 - e) * a) := by
        rw [ha₂, ← mul_assoc, ← he.one_sub.comm d, mul_assoc, ← hd, ← mul_assoc,
          he.one_sub.mul_self]
      have hcv : e * v = c * (e * a) := by
        rw [ha₁, ← mul_assoc, ← he.comm c, mul_assoc, ← hc, ← mul_assoc, he.mul_self]
      constructor
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        refine Ideal.mem_span_singleton'.mpr ⟨e + d * (1 - e), ?_⟩
        rw [add_mul, mul_assoc d, ha₁, ← hdu, hsum]
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        refine Ideal.mem_span_singleton'.mpr ⟨c * e + (1 - e), ?_⟩
        rw [add_mul, mul_assoc c, ← hcv, ha₂, hsum]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem distributive_bezout (hd : P_104.right R) (hi : P_80.left R) (hs : P_32 R) :
    P_104.left R ∧ P_67.left R :=
  distributive_bezout_of_selector (selector (hyp0_of hd hi) hs)

end SemicommDistribSI

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101445 : P_104.right R ∧ P_80.left R ∧ P_32 R → P_104.left R ∧ P_67.left R :=
  fun ⟨hd, hi, hs⟩ => SemicommDistribSI.distributive_bezout hd hi hs

theorem T_101445_mirror : P_104.left R ∧ P_80.right R ∧ P_32 R → P_104.right R ∧ P_67.right R :=
  fun ⟨hd, hi, hs⟩ => by
    obtain ⟨hl, hb⟩ := T_101445 (R := Rᵐᵒᵖ)
      ⟨RingProperty.right_op_of_left R hd, hi, P_32.symmetric hs⟩
    exact ⟨hl, hb⟩

end DartLean
