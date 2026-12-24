module

public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

universe u

namespace DartLean

/-! # Abelian self-injective rings with T-nilpotent radical: helpers

Packing lemmas for Abelian self-injective rings with T-nilpotent radical.  Call an idempotent `f`
*good at `n`* if `f J ^ n = 0`.

* `AbelianSITNil.exists_mem_jacobson_mul_eq`: over a left self-injective Abelian ring, prescribed
  radical values `c i ∈ f i J` on pairwise orthogonal idempotents `f i` are realised by one element
  of `J` (Baer's criterion, then a cut-down by the central idempotent of a left CS closure, which
  puts the solution in the left singular ideal, i.e. in `J` by Utumi).
* `AbelianSITNil.core`: in a left self-injective Abelian ring with left T-nilpotent radical there
  is no sequence of pairwise orthogonal idempotents `f k` with `f k J ^ (k + 1) ≠ 0`.
  `core_right` is the same for a right T-nilpotent radical, `core'` for either side.
* `AbelianSITNil.goodAt_of_corner`: a nilpotent corner radical makes a central idempotent good.
-/

namespace AbelianSITNil

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### Products of radical elements -/

omit [Ring R] in
/-- Reversing `List.ofFn`. -/
theorem reverse_ofFn {α : Type*} : ∀ (n : ℕ) (g : Fin n → α),
    (List.ofFn g).reverse = List.ofFn (fun j => g j.rev)
  | 0, _ => rfl
  | n + 1, g => by
    rw [List.ofFn_succ, List.reverse_cons, reverse_ofFn n, List.ofFn_succ']
    simp only [List.concat_eq_append]
    congr 1
    · congr 1
      funext j
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      omega
    · congr 2
      ext
      simp

/-- Products of `n` radical elements lie in `J ^ n`. -/
theorem ofFn_prod_mem_pow {S : Type*} [Ring S] : ∀ (n : ℕ) (g : Fin n → S),
    (∀ j, g j ∈ Ring.jacobson S) → (List.ofFn g).prod ∈ Ring.jacobson S ^ n
  | 0, g, _ => by simp [Submodule.pow_zero, Ideal.one_eq_top]
  | n + 1, g, hg => by
    rw [List.ofFn_succ, List.prod_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hg 0) (ofFn_prod_mem_pow n _ fun j => hg j.succ)

/-- If `c` kills every product of `n` radical elements, it kills `J ^ n`. -/
theorem mul_eq_zero_of_mem_pow : ∀ (n : ℕ) (c : R),
    (∀ g : Fin n → R, (∀ j, g j ∈ Ring.jacobson R) → c * (List.ofFn g).prod = 0) →
    ∀ x ∈ Ring.jacobson R ^ n, c * x = 0
  | 0, c, h, x, _ => by
    have h0 := h Fin.elim0 (fun j => j.elim0)
    simp only [List.ofFn_zero, List.prod_nil, mul_one] at h0
    simp [h0]
  | n + 1, c, h, x, hx => by
    rw [Ideal.IsTwoSided.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [← mul_assoc]
      refine mul_eq_zero_of_mem_pow n (c * a) (fun g hg => ?_) b hb
      have h1 := h (Fin.cons a g) (fun j => Fin.cases ha hg j)
      simpa [List.ofFn_succ, mul_assoc] using h1
    · rw [mul_add, hx, hy, add_zero]

variable (hab : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
include hab

omit hab in
/-- Products in a corner: the value of a corner product of length `m` is `e` times the product of
the values. -/
theorem val_ofFn_prod {e : R} (he : IsIdempotentElem e) : ∀ (m : ℕ) (q : Fin m → he.Corner),
    ((List.ofFn q).prod).val = e * (List.ofFn fun j => (q j).val).prod
  | 0, q => by simp
  | m + 1, q => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    change (q 0).val * ((List.ofFn fun i => q i.succ).prod).val = _
    rw [val_ofFn_prod he m, ← mul_assoc, ← mul_assoc, Corner.val_mul he, Corner.mul_val he]

/-- For a central idempotent `e`, `e * ∏ g` only depends on the values `e * g j`. -/
theorem mul_ofFn_prod_congr {e : R} (he : IsIdempotentElem e) :
    ∀ (n : ℕ) (g g' : Fin n → R), (∀ j, e * g j = e * g' j) →
    e * (List.ofFn g).prod = e * (List.ofFn g').prod
  | 0, g, g', _ => by simp
  | n + 1, g, g', h => by
    have key : ∀ x l : R, e * (x * l) = e * x * (e * l) := fun x l => by
      calc e * (x * l) = e * e * x * l := by rw [he.eq, mul_assoc]
        _ = e * (e * x) * l := by rw [mul_assoc e e x]
        _ = e * (x * e) * l := by rw [hab e he x]
        _ = e * x * (e * l) := by noncomm_ring
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, key, key, h 0,
      mul_ofFn_prod_congr he n _ _ fun j => h j.succ]

/-! ### Good idempotents -/

omit hab in
/-- `f` is *good at `n`*: `f J ^ n = 0`. -/
def GoodAt (n : ℕ) (f : R) : Prop := ∀ x ∈ Ring.jacobson R ^ n, f * x = 0

omit hab in
theorem GoodAt.mono {m n : ℕ} (hmn : m ≤ n) {f : R} (h : GoodAt m f) : GoodAt n f :=
  fun x hx => h x (Ideal.pow_le_pow_right hmn hx)

/-- A nilpotent corner radical makes the (central) idempotent good. -/
theorem goodAt_of_corner {e : R} (he : IsIdempotentElem e) (n : ℕ)
    (hn : Ring.jacobson he.Corner ^ n = ⊥) : GoodAt n e := by
  refine mul_eq_zero_of_mem_pow n e fun g hg => ?_
  have hmem : ∀ j, e * g j ∈ Subsemigroup.corner e := fun j =>
    (Subsemigroup.mem_corner_iff he).mpr ⟨by rw [← mul_assoc, he.eq], by
      rw [mul_assoc, ← hab e he (g j), ← mul_assoc, he.eq]⟩
  let g' : Fin n → he.Corner := fun j => ⟨e * g j, hmem j⟩
  have hg'J : ∀ j, g' j ∈ Ring.jacobson he.Corner := fun j =>
    (mem_corner_jacobson_iff he).mpr (Ideal.mul_mem_left _ _ (hg j))
  have h0 := ofFn_prod_mem_pow n g' hg'J
  rw [hn, Ideal.mem_bot] at h0
  have h1 := congrArg Subtype.val h0
  rw [val_ofFn_prod he] at h1
  rw [mul_ofFn_prod_congr hab he n g (fun j => (g' j).val) fun j => by
    change e * g j = e * (e * g j)
    rw [← mul_assoc, he.eq]]
  exact h1

/-! ### Cutting a Baer solution down into the radical -/

/-- Over a left self-injective Abelian ring, prescribed radical values `c i ∈ f i J` on pairwise
orthogonal idempotents `f i` are realised by one element of `J`. -/
theorem exists_mem_jacobson_mul_eq (hinj : Module.Injective R R) {f c : ℕ → R}
    (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hc : ∀ i, f i * c i = c i) (hcJ : ∀ i, c i ∈ Ring.jacobson R) :
    ∃ y ∈ Ring.jacobson R, ∀ i, f i * y = c i := by
  classical
  obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hinj) horth hc
  obtain ⟨D, ⟨D', hDD'⟩, hND⟩ := isCSRing_of_injective hinj (Ideal.span (Set.range f))
  obtain ⟨g, hg, hgD⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  have hfg : ∀ i, f i * g = f i := fun i =>
    (hgD _).mp (hND.le (Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨g * m, ?_, fun i => by rw [← mul_assoc, hfg, hm]⟩
  refine mem_jacobson_of_isEssential_leftAnnihilator hinj
    (isEssential_of_forall_exists_mul fun x hx => ?_)
  by_cases hx1 : x * (1 - g) = 0
  · have hxg : x * g = x := by
      rw [mul_sub, mul_one, sub_eq_zero] at hx1
      exact hx1.symm
    have hxD : x ∈ D := (hgD x).mpr hxg
    obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn hND hxD hx
    rw [smul_eq_mul] at hr0 hrN
    set z := r * x with hz
    have hzg : z * g = z := by rw [hz, mul_assoc, hxg]
    obtain ⟨b, hb⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hrN
    set w : R := ∑ i ∈ b.support, c i with hw
    have hwJ : w ∈ Ring.jacobson R := Ideal.sum_mem _ fun i _ => hcJ i
    have hfw : ∀ i ∈ b.support, f i * w = f i * m := fun i hi => by
      rw [hw, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji => by
        rw [← hc j, ← mul_assoc, horth i j hji.symm, zero_mul], hc i, hm i]
    have hzw : z * m = z * w := by
      rw [← hb, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_eq_mul, mul_assoc, mul_assoc, hfw i hi]
    have hz0 : z ≠ 0 := hr0
    obtain ⟨s, hs0, hsw⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr (isEssential_leftAnnihilator_of_mem_jacobson hinj hwJ))
      (Submodule.mem_top) hz0
    rw [smul_eq_mul] at hs0 hsw
    refine ⟨s * r, by rwa [mul_assoc], ?_⟩
    rintro _ rfl
    have hsw' : s * z * w = 0 := hsw w rfl
    calc s * r * x * (g * m) = s * (z * g) * m := by rw [hz]; noncomm_ring
      _ = s * z * w := by rw [hzg, mul_assoc, hzw, ← mul_assoc]
      _ = 0 := hsw'
  · refine ⟨1 - g, ?_, ?_⟩
    · rwa [hab _ hg.one_sub]
    · rintro _ rfl
      rw [hab _ hg.one_sub x, mul_assoc, ← mul_assoc (1 - g), sub_mul, one_mul, hg.eq, sub_self,
        zero_mul, mul_zero]

/-! ### No orthogonal sequence with growing corners -/

/-- **Core lemma.**  In a left self-injective Abelian ring with left T-nilpotent radical there is
no sequence of pairwise orthogonal idempotents `f k` with `f k J ^ (k + 1) ≠ 0`. -/
theorem core (hinj : Module.Injective R R) (htn : P_97.left R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False := by
  classical
  have hex : ∀ k, ∃ a : Fin (k + 1) → R, (∀ j, a j ∈ Ring.jacobson R) ∧
      f k * (List.ofFn a).prod ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    exact hbad k (mul_eq_zero_of_mem_pow (k + 1) (f k) hcon)
  choose a haJ ha0 using hex
  let c : ℕ → ℕ → R := fun i n => if h : i < n + 1 then f n * a n ⟨i, h⟩ else 0
  have hy : ∀ i, ∃ y ∈ Ring.jacobson R, ∀ n, f n * y = c i n := fun i =>
    exists_mem_jacobson_mul_eq hab hinj horth (c := c i)
      (fun n => by
        simp only [c]
        split_ifs
        · rw [← mul_assoc, (hf n).eq]
        · rw [mul_zero])
      (fun n => by
        simp only [c]
        split_ifs
        · exact Ideal.mul_mem_left _ _ (haJ n _)
        · exact zero_mem _)
  choose y hyJ hyc using hy
  have htn' : ∀ g : ℕ → R, (∀ i, g i ∈ Ring.jacobson R) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0 := htn
  obtain ⟨n, hn⟩ := htn' y hyJ
  apply ha0 n
  rw [← mul_ofFn_prod_congr hab (hf n) (n + 1) (fun j : Fin (n + 1) => y j) (a n) fun j => by
    have hj : (j : ℕ) < n + 1 := j.isLt
    rw [hyc]
    simp only [c, hj, ↓reduceDIte], hn, mul_zero]

/-- **Core lemma, right T-nilpotent form.** -/
theorem core_right (hinj : Module.Injective R R) (htn : P_97.right R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False := by
  classical
  have hex : ∀ k, ∃ a : Fin (k + 1) → R, (∀ j, a j ∈ Ring.jacobson R) ∧
      f k * (List.ofFn a).prod ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    exact hbad k (mul_eq_zero_of_mem_pow (k + 1) (f k) hcon)
  choose a haJ ha0 using hex
  let c : ℕ → ℕ → R := fun i n => if h : i < n + 1 then f n * a n ⟨n - i, by omega⟩ else 0
  have hy : ∀ i, ∃ y ∈ Ring.jacobson R, ∀ n, f n * y = c i n := fun i =>
    exists_mem_jacobson_mul_eq hab hinj horth (c := c i)
      (fun n => by
        simp only [c]
        split_ifs
        · rw [← mul_assoc, (hf n).eq]
        · rw [mul_zero])
      (fun n => by
        simp only [c]
        split_ifs
        · exact Ideal.mul_mem_left _ _ (haJ n _)
        · exact zero_mem _)
  choose y hyJ hyc using hy
  have htn' : ∀ g : ℕ → Rᵐᵒᵖ, (∀ i, g i ∈ Ring.jacobson Rᵐᵒᵖ) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0 := htn
  obtain ⟨n, hn⟩ := htn' (fun i => op (y i)) fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hyJ i)
  have hn' : (List.ofFn (fun j : Fin (n + 1) => y (j.rev : ℕ))).prod = 0 := by
    have h := congrArg unop hn
    rw [MulOpposite.unop_list_prod, List.map_ofFn, reverse_ofFn] at h
    simpa using h
  apply ha0 n
  rw [← mul_ofFn_prod_congr hab (hf n) (n + 1) (fun j : Fin (n + 1) => y (j.rev : ℕ)) (a n)
    fun j => by
      have hj : ((j.rev : ℕ)) < n + 1 := j.rev.isLt
      rw [hyc]
      simp only [c, hj, ↓reduceDIte]
      congr 2
      ext
      simp only [Fin.val_rev]
      omega, hn', mul_zero]

/-- **Core lemma**, T-nilpotence on either side. -/
theorem core' (hinj : Module.Injective R R) (htn : P_97.left R ∨ P_97.right R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False :=
  htn.elim (fun h => core hab hinj h hf horth hbad) fun h => core_right hab hinj h hf horth hbad

end AbelianSITNil

end DartLean
