module

public import DartLean.Slop.Distributive.DistributiveCorner
public import DartLean.Slop.Distributive.SerialOre
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_94.Def


@[expose] public section

universe u

namespace DartLean

/-! # Chain rings and semiperfect distributive rings are Ore

* `DistributiveOre.exists_mul_mul_eq_zero`: in a local corner `eRe` whose principal left ideals
  are comparable, the *left* zero-divisors are closed under right multiplication.  This is the
  left-handed form of G. Marks and R. Mazurek, *Annelidan rings*, Forum Math. 28 (2016) 923–941,
  Theorem 3.1(ii) (the `xax` / `(1 + xax)⁻¹` argument), specialised to uniserial corners.
* `P_94_left_of_P_76_left`: a ring whose left ideals form a chain is left Ore.
* `isCentral_of_isIdempotentElem_of_distrib`: idempotents of a left distributive ring are central
  (Tuganbaev, *Semidistributive Modules and Rings*, 1998, 5.14(1)).
* `P_94_of_P_25_of_P_104`: semiperfect ∧ left distributive ⟹ left Ore.  `1 = ∑ eᵢ` with central
  local idempotents whose corners are chain rings (`corner_comparable`); the Ore condition is
  solved in each corner and summed.
-/

namespace DistributiveOre

variable {R : Type u} [Ring R] {e : R}

/-- Comparability of principal left ideals inside the corner `eRe`. -/
def CornerChain (e : R) : Prop :=
  ∀ x y : R, e * x = x → x * e = x → e * y = y → y * e = y →
    (∃ u : R, e * u = u ∧ u * e = u ∧ y = u * x) ∨ (∃ u : R, e * u = u ∧ u * e = u ∧ x = u * y)

/-- **Marks–Mazurek, Thm 3.1(ii), corner form.**  Let `e` be a local idempotent whose corner is a
(left) chain ring.  If `a, x ∈ eRe` and `a b = 0` for some `0 ≠ b ∈ eR`, then `a x` is again a left
zero-divisor of the corner: `a x c = 0` for some `0 ≠ c ∈ eR`. -/
theorem exists_mul_mul_eq_zero (he : IsLocalIdempotent e) (hcmp : CornerChain e)
    {a x b : R} (hea : e * a = a) (hae : a * e = a) (hex : e * x = x) (hxe : x * e = x)
    (heb : e * b = b) (hab : a * b = 0) (hb : b ≠ 0) :
    ∃ c : R, e * c = c ∧ c ≠ 0 ∧ a * x * c = 0 := by
  have hee : e * e = e := he.isIdempotentElem
  set y : R := x * a * x with hy
  have hey : e * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hex]
  have hye : y * e = y := by rw [hy, mul_assoc, hxe]
  -- a nonzero `c ∈ eR` with `a c = 0` and `a y c = 0`
  obtain ⟨c, hec, hc0, hac, hayc⟩ : ∃ c : R, e * c = c ∧ c ≠ 0 ∧ a * c = 0 ∧ a * y * c = 0 := by
    rcases he.mem_jacobson_or_isUnit y hey hye with hJ | ⟨w, hew, hwe, hyw, hwy⟩
    · have hny : -y ∈ Ring.jacobson R := neg_mem hJ
      obtain ⟨w, hew, hwe, hvw, hwv⟩ := exists_corner_inv_sub_of_mem_jacobson he.isIdempotentElem
        (a := -y) (by rw [mul_neg, hey]) (by rw [neg_mul, hye]) hny
      rw [sub_neg_eq_add] at hvw hwv
      set v : R := e + y with hv
      have heav : e * (a * v) = a * v := by rw [← mul_assoc, hea]
      have hav_e : a * v * e = a * v := by rw [hv, mul_assoc, add_mul, hee, hye]
      have hayv : ∀ z : R, a * y * z = a * v * z - a * z := by
        intro z; rw [hv, mul_add, add_mul, hae]; abel
      rcases hcmp a (a * v) hea hae heav hav_e with ⟨u, -, -, hu⟩ | ⟨u, -, -, hu⟩
      · refine ⟨b, heb, hb, hab, ?_⟩
        rw [hayv, hu, mul_assoc, hab, mul_zero, sub_zero]
      · have hvwb : v * (w * b) = b := by rw [← mul_assoc, hvw, heb]
        have h1 : a * v * (w * b) = 0 := by rw [mul_assoc, hvwb, hab]
        have h2 : a * (w * b) = 0 := by
          conv_lhs => rw [hu]
          rw [mul_assoc, h1, mul_zero]
        refine ⟨w * b, by rw [← mul_assoc, hew], ?_, h2, ?_⟩
        · intro h0; apply hb; rw [← hvwb, h0, mul_zero]
        · rw [hayv, h1, h2, sub_zero]
    · exfalso
      -- `y` invertible in the corner forces `a` left invertible in the corner
      have hp : x * (a * x * w) = e := by rw [← hyw, hy]; noncomm_ring
      have hq : (w * x * a) * x = e := by rw [← hwy, hy]; noncomm_ring
      have hqp : w * x * a = a * x * w := by
        calc w * x * a = (w * x * a) * e := by rw [mul_assoc (w * x) a e, hae]
          _ = (w * x * a) * (x * (a * x * w)) := by rw [hp]
          _ = ((w * x * a) * x) * (a * x * w) := by noncomm_ring
          _ = e * (a * x * w) := by rw [hq]
          _ = a * x * w := by rw [← mul_assoc, ← mul_assoc, hea]
      have hta : (x * w * x) * a = e := by
        calc (x * w * x) * a = x * (w * x * a) := by noncomm_ring
          _ = e := by rw [hqp, hp]
      apply hb
      rw [← heb, ← hta, mul_assoc, hab, mul_zero]
  by_cases hxc : a * x * c = 0
  · exact ⟨c, hec, hc0, hxc⟩
  · refine ⟨a * x * c, by rw [← mul_assoc, ← mul_assoc, hea], hxc, ?_⟩
    rw [← hayc, hy]; noncomm_ring

/-- **The Ore step in a central local chain corner.**  For a central local idempotent `e` with a
chain corner, and `s` regular, there are `s', r' ∈ eR` with `s' r = r' s`, where `s'` is regular in
the corner. -/
theorem exists_corner_ore (he : IsLocalIdempotent e) (hc : ∀ z : R, e * z = z * e)
    (hcmp : CornerChain e) (r : R) {s : R} (hs : s ∈ nonZeroDivisors R) :
    ∃ s' r' : R, e * s' = s' ∧ s' * r = r' * s ∧ (∀ c, c * s' = 0 → c * e = 0) ∧
      (∀ c, e * c = c → s' * c = 0 → c = 0) := by
  have hee : e * e = e := he.isIdempotentElem
  have hsl : ∀ c, c * s = 0 → c = 0 := fun c h => (mem_nonZeroDivisors_iff.mp hs).2 c h
  have hsr : ∀ c, s * c = 0 → c = 0 := fun c h => (mem_nonZeroDivisors_iff.mp hs).1 c h
  have hx1 : e * (e * r) = e * r := by rw [← mul_assoc, hee]
  have hx2 : e * r * e = e * r := by rw [mul_assoc, ← hc, ← mul_assoc, hee]
  have hy1 : e * (e * s) = e * s := by rw [← mul_assoc, hee]
  have hy2 : e * s * e = e * s := by rw [mul_assoc, ← hc, ← mul_assoc, hee]
  rcases hcmp (e * r) (e * s) hx1 hx2 hy1 hy2 with ⟨u, heu, hue, hu⟩ | ⟨u, heu, hue, hu⟩
  · -- `e s = u (e r)`: take `s' = u`, `r' = e`
    refine ⟨u, e, heu, ?_, ?_, ?_⟩
    · rw [hu, ← mul_assoc, hue]
    · intro c hcu
      apply hsl
      calc c * e * s = c * (e * s) := mul_assoc _ _ _
        _ = c * u * (e * r) := by rw [hu, mul_assoc]
        _ = 0 := by rw [hcu, zero_mul]
    · intro c hec hcu
      by_contra hc0
      obtain ⟨c', hec', hc'0, hc'⟩ :=
        exists_mul_mul_eq_zero he hcmp heu hue hx1 hx2 hec hcu hc0
      apply hc'0
      apply hsr
      calc s * c' = s * (e * c') := by rw [hec']
        _ = e * s * c' := by rw [← mul_assoc, ← hc]
        _ = u * (e * r) * c' := by rw [hu]
        _ = 0 := hc'
  · -- `e r = u (e s)`: take `s' = e`, `r' = u`
    refine ⟨e, u, hee, ?_, ?_, ?_⟩
    · rw [hu, ← mul_assoc, hue]
    · intro c h; exact h
    · intro c hec h; rw [← hec, h]

/-- **Assembly**: a complete family of orthogonal central local idempotents with chain corners
makes the ring left Ore. -/
theorem P_94_left_of_family {n : ℕ} (e : Fin n → R) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (hc : ∀ i (z : R), e i * z = z * e i)
    (hloc : ∀ i, IsLocalIdempotent (e i)) (hcmp : ∀ i, CornerChain (e i)) : P_94.left R := by
  refine SerialOre.P_94_left_of_forall_exists fun r s hs => ?_
  choose s' r' hes' hore hl hr using fun i => exists_corner_ore (hloc i) (hc i) (hcmp i) r hs
  have hproj : ∀ i, e i * ∑ j, s' j = s' i := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hes' i
    · intro j _ hji
      rw [← hes' j, ← mul_assoc, horth i j (Ne.symm hji), zero_mul]
    · simp
  refine ⟨∑ i, s' i, ?_, ∑ i, r' i, ?_⟩
  · rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    swap
    · have : ∀ i, x * e i = 0 := fun i => hl i x (by rw [← hproj i, hc, ← mul_assoc, hx,
        zero_mul])
      rw [← mul_one x, ← hsum, Finset.mul_sum]; simp [this]
    · have : ∀ i, e i * x = 0 := by
        intro i
        refine hr i _ (by rw [← mul_assoc, (hloc i).isIdempotentElem.eq]) ?_
        rw [← mul_assoc, ← hc, hes', ← hproj i, mul_assoc, hx, mul_zero]
      rw [← one_mul x, ← hsum, Finset.sum_mul]; simp [this]
  · rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hore i

end DistributiveOre

open DistributiveOre

/-- **A ring whose left ideals form a chain is left Ore** (left-handed form of
Bessenrodt–Brungs–Törner, *Right chain rings, Part 1* (1985), Lemma 1.15; Marks–Mazurek, Forum
Math. 28 (2016), Thm 3.1). -/
theorem P_94_left_of_P_76_left {R : Type u} [Ring R] (h : P_76.left R) : P_94.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact SerialOre.P_94_left_of_forall_exists fun r s hs => ⟨s, hs, r, Subsingleton.elim _ _⟩
  have hspan : ∀ x y : R, (∃ u, y = u * x) ∨ (∃ u, x = u * y) := by
    intro x y
    rcases h (Ideal.span {y}) (Ideal.span {x}) with hle | hle
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self y))
      exact Or.inl ⟨u, hu.symm⟩
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self x))
      exact Or.inr ⟨u, hu.symm⟩
  have hloc : IsLocalIdempotent (1 : R) :=
    isLocalIdempotent_of_chain IsIdempotentElem.one one_ne_zero fun J K _ _ => h J K
  have hcmp : CornerChain (1 : R) := by
    intro x y _ _ _ _
    rcases hspan x y with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨u, one_mul u, mul_one u, hu⟩
    · exact Or.inr ⟨u, one_mul u, mul_one u, hu⟩
  refine P_94_left_of_family (n := 1) (fun _ => 1) (by simp) (fun i j hij => absurd
    (Subsingleton.elim i j) hij) (fun _ z => by simp) (fun _ => hloc) (fun _ => hcmp)

/-- Right-handed version: a ring whose right ideals form a chain is right Ore. -/
theorem P_94_right_of_P_76_right {R : Type u} [Ring R] (h : P_76.right R) : P_94.right R :=
  P_94_left_of_P_76_left (R := Rᵐᵒᵖ) h

/-- **Idempotents of a left distributive ring are central** (Tuganbaev 1998, 5.14(1)): for
`x = e r (1 - e)`, distributivity applied to `Re`, `R(e + x)`, `R(1 - e)` forces `e = c (e + x)`
with `c x = 0`, whence `x = e x = c e x = 0`. -/
theorem isCentral_of_isIdempotentElem_of_distrib {R : Type u} [Ring R]
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) {e : R}
    (he : IsIdempotentElem e) (z : R) : e * z = z * e := by
  -- `e R (1 - e) = 0` for every idempotent `e`
  have key : ∀ f : R, IsIdempotentElem f → ∀ r : R, f * r * (1 - f) = 0 := by
    intro f hf r
    have hff : f * f = f := hf.eq
    set x := f * r * (1 - f) with hx
    have hxe : x * f = 0 := by rw [hx, mul_assoc, sub_mul, one_mul, hff, sub_self, mul_zero]
    have hfx : f * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hff]
    have hx1 : x * (1 - f) = x := by
      rw [hx, mul_assoc, hf.one_sub.eq]
    have hle : Ideal.span {f} ≤ Ideal.span {f + x} ⊔ Ideal.span {1 - f} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have hm : (f + x) - (f * r) * (1 - f) ∈ Ideal.span {f + x} ⊔ Ideal.span {1 - f} :=
        Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      rwa [← hx, add_sub_cancel_right] at hm
    have hmem : f ∈ (Ideal.span {f} ⊓ Ideal.span {f + x}) ⊔ (Ideal.span {f} ⊓ Ideal.span {1 - f}) := by
      rw [← hd, inf_eq_left.mpr hle]; exact Ideal.mem_span_singleton_self f
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hh.1
    obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp hh.2
    have hh0 : h = 0 := by
      have h1 : h * f = h := by rw [← ht, mul_assoc, hff]
      have h2 : h * f = 0 := by rw [← ht', mul_assoc, sub_mul, one_mul, hff, sub_self, mul_zero]
      rw [← h1, h2]
    rw [hh0, add_zero] at hgh
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hg.2
    rw [hgh] at hc
    -- `hc : c * (f + x) = f`
    have hcf : c * f = f := by
      have := congrArg (· * f) hc
      simp only [mul_assoc, add_mul, hxe, add_zero, hff] at this
      exact this
    have hcx : c * x = 0 := by
      have := congrArg (· * (1 - f)) hc
      simp only [add_mul, mul_assoc, hx1] at this
      rw [show f * (1 - f) = 0 by rw [mul_sub, mul_one, hff, sub_self], zero_add] at this
      exact this
    calc x = f * x := hfx.symm
      _ = c * f * x := by rw [hcf]
      _ = c * x := by rw [mul_assoc, hfx]
      _ = 0 := hcx
  have h1 := key e he z
  have h2 := key (1 - e) he.one_sub z
  have h2' : (1 - e) * z * e = 0 := by simpa using h2
  calc e * z = e * z * e + e * z * (1 - e) := by noncomm_ring
    _ = e * z * e + (1 - e) * z * e := by rw [h1, h2']
    _ = z * e := by noncomm_ring

/-- **Semiperfect ∧ left distributive ⟹ left Ore.** -/
theorem P_94_of_P_25_of_P_104 {R : Type u} [Ring R] (h25 : P_25 R) (h104 : P_104.toPred R) :
    P_94.toPred R := by
  have hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := h104
  have hI0 := isSemipotentRing_of_p25 h25
  obtain ⟨l, hprim, hpw, -, hlsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_isArtinianRing_quotient h25.1)
  have hloc : ∀ i : Fin l.length, IsLocalIdempotent l[i] := fun i =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim _ (List.getElem_mem _))
  refine P_94_left_of_family (fun i : Fin l.length => l[i]) ?_ ?_ ?_ hloc ?_
  · change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((List.pairwise_iff_get.mp hpw) i j h).1
    · exact ((List.pairwise_iff_get.mp hpw) j i h).2
  · exact fun i z => isCentral_of_isIdempotentElem_of_distrib hd (hloc i).isIdempotentElem z
  · intro i x y hex _ hey _
    exact corner_comparable hd (hloc i) hex hey

end DartLean
