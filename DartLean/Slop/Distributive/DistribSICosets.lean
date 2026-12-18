module

public import DartLean.Slop.Distributive.DistribSITwoPrimal
public import DartLean.Slop.Injectivity.SelfInjective

@[expose] public section

/-! # Coset interpolation over a left self-injective, right distributive ring

For a right distributive, left self-injective ring (`Hyp0`), a family of right ideals that are
*centrally closed* (membership can be tested on central joins of idempotents) and whose
cosets are finitely simultaneously solvable has a common solution
(`cosets_of_finitely_solvable`). Testing by principal right ideals gives a candidate satisfying
every principal bound; on a central corner where a coset misses that candidate, its direction
must be contained in every other direction, so its center solves the problem on that corner,
and left self-injectivity patches the central solutions.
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
