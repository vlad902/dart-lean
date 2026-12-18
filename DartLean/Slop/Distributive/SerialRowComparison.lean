module

public import DartLean.Slop.RingTheorems.T_101234
public import DartLean.Slop.Distributive.BezoutPInjSerial
public import DartLean.Slop.Divisibility.PIRSerial

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Comparison of principal right ideals in the rows of a column-uniserial ring

**Citation.**  The comparison argument (`core`) and the bottom-ideal permutation (`exists_perm`)
are this project's own argument, written for `T_102249` (left serial ∧ right FPF ⟹ right
serial).  The hypotheses bundled in `Hyp` are the elementwise consequences of right FPF for a
basic semiperfect ring proved by V. Camillo, *How injective is a semiperfect f.p.f ring?*,
Comm. Algebra 17 (1989) 1951–1954, **Theorem** (conditions 1, 2, 4, 5), building on S. S. Page,
*Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401, Thm 2.1, and C. Faith and S. Page,
*FPF Ring Theory*, LMS Lecture Note Series 88 (1984), 1.3E.  The row assembly (`hom_cmp`,
`right_chain`, `P_77_right`) follows `SerialFPF` in `T_101234`.  No FPF is used in this file.

**Setting.**  `1 = Σ eₘ` with orthogonal nonzero idempotents and every column `R eₘ` uniserial.
Rows are `eᵢ R`.  `Hyp` assumes:
* (U) rows are uniform: nonzero `x, y ∈ eᵢ R` have `x r = y s ≠ 0`;
* (B) strong boundedness: every `0 ≠ k ∈ eᵢ R` has `y ≠ 0` with `R y ⊆ k R`;
* (E) extension: for `u, v ∈ eᵢ R`, `u ≠ 0`, if `u r + v s = 0 ⟹ w s = 0` then some `d` has
  `d u = 0`, `d v = w`.

**Bottom ideals** (`exists_perm`).  `Wⱼ = {t | R t ⊆ eⱼ R}` is the largest two-sided ideal in
`eⱼ R`, nonzero by (B).  Two nonzero elements of `Wⱼ eₘ`, `W_{j'} eₘ` compare in `R eₘ`, so one
lies in `Wⱼ ∩ W_{j'} ⊆ eⱼ R ∩ e_{j'} R = 0` when `j ≠ j'`.  Hence the column supports of the `Wⱼ`
are disjoint and nonempty; a choice `π j` in each is a permutation and `Wⱼ = Wⱼ e_{π j}`.

**Comparison** (`core`).  Let `u ∈ eᵢ R e_h`, `v ∈ eᵢ R e_k` be nonzero with `l(u) ⊆ l(v)`.
* With `C = {c | v c ∈ u R}`, `w C = 0` forces `w = 0`: (E) gives `d u = 0`, `d v = w`, and
  `l(u) ⊆ l(v)`.
* By (U), `K = u r₀ = v s₀ ≠ 0`; by (B), `H = {t | R t ⊆ K R}` is a nonzero two-sided set
  inside `u R ∩ v R` and inside `Wᵢ`.
* Pick a two-sided `X ∋ w ≠ 0` with `w = w e_k` and `X ∩ eᵢ R ⊆ H`: `X = H` if `π i = k`, else
  `X = Wⱼ` with `π j = k` (then `X ∩ eᵢ R = 0`).
* Some `c₀ ∈ C` has `w c₀ ≠ 0`, so some `b = e_k c₀ e_l` has `w b ≠ 0` and `v b = u c`,
  `c ∈ e_h R e_l`.  Compare `R b`, `R c` in column `l`:
  - `c = t b` (`t ∈ e_h R e_k`): `y' = v - u t` kills `b`; comparing `R w`, `R y'` in column `k`
    gives `y' ∈ R w ⊆ X`, so `y' ∈ H ⊆ u R` and `v ∈ u R`;
  - `b = t c` (`t ∈ e_k R e_h`): `y' = v t - u` kills `c`; comparing `R (w t)`, `R y'` in column
    `h` gives `y' ∈ X`, so `y' ∈ H ⊆ v R` and `u ∈ v R`.

**Rows.**  Since left annihilators in a row compare (`SerialFPF.lann_total`), homogeneous
elements of a row generate comparable right ideals, and so do arbitrary elements
(`SerialFPF.exists_max_right`); hence `R` is right serial. -/

namespace SerialRowCmp

open PIRSerial SerialFPF

variable {R : Type u} [Ring R] {n : ℕ} {e : Fin n → R}

/-- Elementwise right-FPF consequences on a column-uniserial decomposition. -/
structure Hyp (e : Fin n → R) : Prop where
  hc : CompleteOrthogonalIdempotents e
  he0 : ∀ m, e m ≠ 0
  hch : ∀ m, LChain (e m)
  huni : ∀ i x y, e i * x = x → e i * y = y → x ≠ 0 → y ≠ 0 → ∃ r s, x * r = y * s ∧ x * r ≠ 0
  hbdd : ∀ i k, k ≠ 0 → e i * k = k → ∃ y, y ≠ 0 ∧ ∀ x, ∃ r, x * y = k * r
  hext : ∀ i u v w, e i * u = u → e i * v = v → u ≠ 0 →
    (∀ r s, u * r + v * s = 0 → w * s = 0) → ∃ d, d * u = 0 ∧ d * v = w

/-- `R t ⊆ K R`: membership in the largest two-sided ideal inside `K R`. -/
def InI (K t : R) : Prop := ∀ x : R, ∃ r : R, x * t = K * r

/-- Membership in the largest two-sided ideal inside the row `e j R`. -/
abbrev InW (e : Fin n → R) (j : Fin n) (t : R) : Prop := InI (e j) t

theorem inI_mul_left {K t : R} (s : R) (ht : InI K t) : InI K (s * t) := fun x => by
  obtain ⟨r, hr⟩ := ht (x * s)
  exact ⟨r, by rw [← mul_assoc, hr]⟩

theorem inI_mul_right {K t : R} (s : R) (ht : InI K t) : InI K (t * s) := fun x => by
  obtain ⟨r, hr⟩ := ht x
  exact ⟨r * s, by rw [← mul_assoc, hr, mul_assoc]⟩

theorem inI_mem {K t : R} (ht : InI K t) : ∃ r, t = K * r := by
  obtain ⟨r, hr⟩ := ht 1
  exact ⟨r, by rw [← hr, one_mul]⟩

theorem inW_mul_left {j : Fin n} {t : R} (s : R) (ht : InW e j t) : InW e j (s * t) :=
  inI_mul_left s ht

theorem inW_mul_right {j : Fin n} {t : R} (s : R) (ht : InW e j t) : InW e j (t * s) :=
  inI_mul_right s ht

theorem inW_eq (hc : CompleteOrthogonalIdempotents e) {j : Fin n} {t : R} (ht : InW e j t) :
    e j * t = t := by
  obtain ⟨r, hr⟩ := inI_mem ht
  rw [hr, ← mul_assoc, (hc.idem j).eq]

/-- Nonzero row cores occupy a permutation of the columns when each column is uniserial. -/
theorem exists_perm_of_chain (hc : CompleteOrthogonalIdempotents e) (hch : ∀ i, LChain (e i))
    (hW : ∀ j, ∃ t, InW e j t ∧ t ≠ 0) : ∃ π : Fin n → Fin n, Function.Bijective π ∧
    (∀ j t, InW e j t → t * e (π j) = t) ∧ ∀ j, ∃ t, InW e j t ∧ t ≠ 0 := by
  classical
  have hsupp : ∀ j, ∃ m t, InW e j t ∧ t * e m ≠ 0 := fun j => by
    obtain ⟨t, ht, ht0⟩ := hW j
    by_contra hcon
    push Not at hcon
    apply ht0
    calc t = t * ∑ m, e m := by rw [hc.complete, mul_one]
      _ = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun m _ => hcon m t ht
  -- an element of `W_{j'}` that is a left multiple of an element of `Wⱼ` vanishes
  have key : ∀ (j j' : Fin n) (a b : R), j ≠ j' → InW e j a → InW e j' b → b ≠ 0 →
      ∀ s, b = s * a → False := by
    intro j j' a b hjj ha hb hb0 s hs
    have h1 : InW e j b := hs ▸ inW_mul_left s ha
    apply hb0
    calc b = e j' * b := (inW_eq hc hb).symm
      _ = e j' * (e j * b) := by rw [inW_eq hc h1]
      _ = 0 := by rw [← mul_assoc, hc.ortho hjj.symm, zero_mul]
  have hdisj : ∀ (j j' m : Fin n) (t t' : R), j ≠ j' → InW e j t → InW e j' t' →
      t * e m ≠ 0 → t' * e m ≠ 0 → False := by
    intro j j' m t t' hjj ht ht' h0 h0'
    have hme : ∀ x : R, x * e m * e m = x * e m := fun x => by
      rw [mul_assoc, (hc.idem m).eq]
    rcases lchain_elem (hch m) (t * e m) (t' * e m) with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hme, hme] at hs
      exact key j j' _ _ hjj (inW_mul_right _ ht) (inW_mul_right _ ht') h0' s hs
    · rw [hme, hme] at hs
      exact key j' j _ _ (Ne.symm hjj) (inW_mul_right _ ht') (inW_mul_right _ ht) h0 s hs
  choose π t hπW hπ0 using hsupp
  have hinj : Function.Injective π := by
    intro j j' hjj
    by_contra hne
    exact hdisj j j' (π j) (t j) (t j') hne (hπW j) (hπW j') (hπ0 j) (hjj ▸ hπ0 j')
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hinj
  refine ⟨π, hbij, fun j x hx => ?_, hW⟩
  calc x * e (π j) = ∑ m, x * e m := by
        refine (Finset.sum_eq_single (f := fun m => x * e m) (π j) (fun m _ hm => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).symm
        by_contra h0
        obtain ⟨j', rfl⟩ := hbij.2 m
        have hjj : j ≠ j' := fun h => hm (h ▸ rfl)
        exact hdisj j j' (π j') x (t j') hjj hx (hπW j') h0 (hπ0 j')
    _ = x := by rw [← Finset.mul_sum, hc.complete, mul_one]

/-- Bottom ideals occupy a permutation of the columns. -/
theorem exists_perm (H : Hyp e) : ∃ π : Fin n → Fin n, Function.Bijective π ∧
    (∀ j t, InW e j t → t * e (π j) = t) ∧ ∀ j, ∃ t, InW e j t ∧ t ≠ 0 :=
  exists_perm_of_chain H.hc H.hch fun j => by
    obtain ⟨y, hy0, hy⟩ := H.hbdd j (e j) (H.he0 j) (H.hc.idem j).eq
    exact ⟨y, hy, hy0⟩

/-- **The comparison core.**  If `u ∈ eᵢ R e_h`, `v ∈ eᵢ R e_k` and `l(u) ⊆ l(v)`, then `u R`
and `v R` are comparable. -/
theorem core (H : Hyp e) {i h k : Fin n} {u v : R} (hu1 : e i * u = u) (hv1 : e i * v = v)
    (hu : u * e h = u) (hv : v * e k = v) (huv : ∀ z, z * u = 0 → z * v = 0) :
    (∃ t, v = u * t) ∨ (∃ t, u = v * t) := by
  classical
  by_cases hu0 : u = 0
  · exact Or.inr ⟨0, by rw [mul_zero]; exact hu0⟩
  by_cases hv0 : v = 0
  · exact Or.inl ⟨0, by rw [mul_zero]; exact hv0⟩
  obtain ⟨π, hπb, hπ, hW⟩ := exists_perm H
  have hidem : ∀ m, e m * e m = e m := fun m => (H.hc.idem m).eq
  -- `w C = 0 ⟹ w = 0`, where `C = {c | v c ∈ u R}`
  have hC : ∀ w, (∀ c, (∃ r, v * c = u * r) → w * c = 0) → w = 0 := by
    intro w hw
    obtain ⟨d, hdu, hdv⟩ := H.hext i u v w hu1 hv1 hu0 fun r s hrs =>
      hw s ⟨-r, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hrs⟩
    rw [← hdv]
    exact huv d hdu
  -- the two-sided set `H = {t | R t ⊆ K R}` with `K = u r₀ = v s₀ ≠ 0`
  obtain ⟨r₀, s₀, hK, hK0⟩ := H.huni i u v hu1 hv1 hu0 hv0
  obtain ⟨y, hy0, hy⟩ := H.hbdd i (u * r₀) hK0 (by rw [← mul_assoc, hu1])
  have hHW : ∀ t, InI (u * r₀) t → InW e i t := fun t ht x => by
    obtain ⟨r, hr⟩ := ht x
    exact ⟨u * r₀ * r, by rw [hr, ← mul_assoc, ← mul_assoc, hu1]⟩
  have hHu : ∀ t, InI (u * r₀) t → ∃ r, t = u * r := fun t ht => by
    obtain ⟨r, hr⟩ := inI_mem ht
    exact ⟨r₀ * r, by rw [hr, mul_assoc]⟩
  have hHv : ∀ t, InI (u * r₀) t → ∃ r, t = v * r := fun t ht => by
    obtain ⟨r, hr⟩ := inI_mem ht
    exact ⟨s₀ * r, by rw [hr, hK, mul_assoc]⟩
  -- a two-sided `X ∋ w ≠ 0`, `w = w e_k`, with `X ∩ eᵢ R ⊆ H`
  obtain ⟨X, w, hXl, hXr, hXH, hXw, hw0, hwk⟩ : ∃ (X : R → Prop) (w : R),
      (∀ s t, X t → X (s * t)) ∧ (∀ s t, X t → X (t * s)) ∧
      (∀ t, X t → e i * t = t → InI (u * r₀) t) ∧ X w ∧ w ≠ 0 ∧ w * e k = w := by
    by_cases hik : π i = k
    · refine ⟨InI (u * r₀), y, fun s t ht => inI_mul_left s ht, fun s t ht => inI_mul_right s ht,
        fun t ht _ => ht, hy, hy0, ?_⟩
      rw [← hik]
      exact hπ i y (hHW y hy)
    · obtain ⟨j, hj⟩ := hπb.2 k
      have hji : j ≠ i := fun hji => hik (hji ▸ hj)
      obtain ⟨w, hwW, hw0⟩ := hW j
      refine ⟨InW e j, w, fun s t ht => inW_mul_left s ht, fun s t ht => inW_mul_right s ht,
        fun t ht hit => ?_, hwW, hw0, ?_⟩
      · have ht0 : t = 0 := by
          calc t = e i * t := hit.symm
            _ = e i * (e j * t) := by rw [inW_eq H.hc ht]
            _ = 0 := by rw [← mul_assoc, H.hc.ortho hji.symm, zero_mul]
        intro x
        exact ⟨0, by rw [ht0, mul_zero, mul_zero]⟩
      · rw [← hj]
        exact hπ j w hwW
  -- `c₀ ∈ C` with `w c₀ ≠ 0`, then a homogeneous `b = e_k c₀ e_l`
  obtain ⟨c₀, ⟨r, hr⟩, hwc₀⟩ : ∃ c₀, (∃ r, v * c₀ = u * r) ∧ w * c₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (hC w hcon)
  obtain ⟨l, hl⟩ : ∃ l, w * (e k * c₀ * e l) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hwc₀
    calc w * c₀ = w * e k * c₀ * ∑ l, e l := by rw [H.hc.complete, mul_one, hwk]
      _ = ∑ l, w * (e k * c₀ * e l) := by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun l _ => hcon l
  obtain ⟨b, c, hbk, hbl, hch', hcl, hvb, hwb⟩ : ∃ b c : R, e k * b = b ∧ b * e l = b ∧
      e h * c = c ∧ c * e l = c ∧ v * b = u * c ∧ w * b ≠ 0 := by
    refine ⟨e k * c₀ * e l, e h * r * e l, ?_, ?_, ?_, ?_, ?_, hl⟩
    · rw [← mul_assoc, ← mul_assoc, hidem]
    · rw [mul_assoc, hidem]
    · rw [← mul_assoc, ← mul_assoc, hidem]
    · rw [mul_assoc, hidem]
    · simp only [← mul_assoc]
      rw [hv, hr, hu]
  rcases lchain_elem (H.hch l) b c with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
  · -- branch A: `c = t b`, `t ∈ e_h R e_k`
    rw [hcl, hbl] at ht₀
    left
    set t := e h * t₀ * e k with htdef
    have htb : t * b = c := by
      rw [htdef, mul_assoc, hbk, mul_assoc, ← ht₀, hch']
    have htk : t * e k = t := by rw [htdef, mul_assoc, hidem]
    set y' := v - u * t with hy'
    have hy'b : y' * b = 0 := by
      rw [hy', sub_mul, mul_assoc, htb, hvb, sub_self]
    have hy'k : y' * e k = y' := by rw [hy', sub_mul, hv, mul_assoc, htk]
    have hy'i : e i * y' = y' := by rw [hy', mul_sub, hv1, ← mul_assoc, hu1]
    rcases lchain_elem (H.hch k) w y' with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hy'k, hwk] at hs
      obtain ⟨r', hr'⟩ := hHu y' (hXH y' (hs ▸ hXl s w hXw) hy'i)
      exact ⟨t + r', by rw [mul_add, ← hr', hy', add_sub_cancel]⟩
    · rw [hy'k, hwk] at hs
      exact absurd (by rw [hs, mul_assoc, hy'b, mul_zero]) hwb
  · -- branch B: `b = t c`, `t ∈ e_k R e_h`
    rw [hcl, hbl] at ht₀
    right
    set t := e k * t₀ * e h with htdef
    have htc : t * c = b := by
      rw [htdef, mul_assoc, hch', mul_assoc, ← ht₀, hbk]
    have hth : t * e h = t := by rw [htdef, mul_assoc, hidem]
    set y' := v * t - u with hy'
    have hy'c : y' * c = 0 := by
      rw [hy', sub_mul, mul_assoc, htc, hvb, sub_self]
    have hy'h : y' * e h = y' := by rw [hy', sub_mul, mul_assoc, hth, hu]
    have hy'i : e i * y' = y' := by rw [hy', mul_sub, ← mul_assoc, hv1, hu1]
    have hwth : w * t * e h = w * t := by rw [mul_assoc, hth]
    have hwtc : w * t * c = w * b := by rw [mul_assoc, htc]
    rcases lchain_elem (H.hch h) (w * t) y' with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hy'h, hwth] at hs
      obtain ⟨r', hr'⟩ := hHv y' (hXH y' (hs ▸ hXl s _ (hXr t w hXw)) hy'i)
      exact ⟨t - r', by rw [mul_sub, ← hr', hy', sub_sub_cancel]⟩
    · rw [hy'h, hwth] at hs
      exact absurd (by rw [← hwtc, hs, mul_assoc, hy'c, mul_zero]) hwb

/-- Homogeneous elements of `eᵢ R` generate comparable right ideals. -/
theorem hom_cmp (H : Hyp e) (i : Fin n) {c d : R} (hc1 : e i * c = c) (hd1 : e i * d = d)
    (hc2 : c = 0 ∨ ∃ k, c * e k = c) (hd2 : d = 0 ∨ ∃ l, d * e l = d) :
    (∃ t, c = d * t) ∨ (∃ t, d = c * t) := by
  rcases hc2 with rfl | ⟨k, hk⟩
  · exact Or.inl ⟨0, by rw [mul_zero]⟩
  rcases hd2 with rfl | ⟨l, hl⟩
  · exact Or.inr ⟨0, by rw [mul_zero]⟩
  rcases lann_total (H.hch i) hc1 hd1 with h | h
  · exact core H hd1 hc1 hl hk h
  · exact (core H hc1 hd1 hk hl h).symm

/-- **Right chain.**  The principal right ideals inside each row `eᵢ R` form a chain. -/
theorem right_chain (H : Hyp e) (i : Fin n) (x y : R) :
    (∃ t, e i * y = e i * x * t) ∨ (∃ t, e i * x = e i * y * t) := by
  classical
  have hei : e i * e i = e i := (H.hc.idem i).eq
  -- every `X ∈ eᵢ R` has `X R = q R` with `q ∈ {0} ∪ {X e_k}`
  have hgen : ∀ X : R, e i * X = X → ∃ q, e i * q = q ∧ (q = 0 ∨ ∃ k, q * e k = q) ∧
      (∃ s, q = X * s) ∧ ∃ t, X = q * t := by
    intro X hX
    set F : Finset R := insert 0 (Finset.univ.image fun k => X * e k) with hF
    have hFm : ∀ q ∈ F, e i * q = q ∧ (q = 0 ∨ ∃ k, q * e k = q) ∧ ∃ s, q = X * s := by
      intro q hq
      simp only [hF, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hq
      rcases hq with rfl | ⟨k, rfl⟩
      · exact ⟨mul_zero _, Or.inl rfl, 0, (mul_zero _).symm⟩
      · exact ⟨by rw [← mul_assoc, hX], Or.inr ⟨k, by rw [mul_assoc, (H.hc.idem k).eq]⟩, e k,
          rfl⟩
    obtain ⟨q, hqF, hq⟩ := exists_max_right F ⟨0, Finset.mem_insert_self _ _⟩
      fun c hcF d hdF => hom_cmp H i (hFm c hcF).1 (hFm d hdF).1 (hFm c hcF).2.1
        (hFm d hdF).2.1
    refine ⟨q, (hFm q hqF).1, (hFm q hqF).2.1, (hFm q hqF).2.2, ?_⟩
    choose t ht using fun k => hq (X * e k) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    refine ⟨∑ k, t k, ?_⟩
    calc X = X * ∑ k, e k := by rw [H.hc.complete, mul_one]
      _ = q * ∑ k, t k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => ht k
  obtain ⟨q, hq1, hq2, ⟨s, hs⟩, t, ht⟩ := hgen (e i * x) (by rw [← mul_assoc, hei])
  obtain ⟨q', hq1', hq2', ⟨s', hs'⟩, t', ht'⟩ := hgen (e i * y) (by rw [← mul_assoc, hei])
  rcases hom_cmp H i hq1 hq1' hq2 hq2' with ⟨w, hw⟩ | ⟨w, hw⟩
  · right
    exact ⟨s' * w * t, by rw [ht, hw, hs']; simp only [mul_assoc]⟩
  · left
    exact ⟨s * w * t', by rw [ht', hw, hs]; simp only [mul_assoc]⟩

/-- Under `Hyp`, `R` is right serial. -/
theorem P_77_right (H : Hyp e) : P_77.right R := by
  have hchain : ∀ i (x y : Rᵐᵒᵖ), (∃ t, y * op (e i) = t * (x * op (e i))) ∨
      (∃ t, x * op (e i) = t * (y * op (e i))) := by
    intro i x y
    rcases right_chain H i x.unop y.unop with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
    · exact Or.inr ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
  have hcop := BezoutPInjSerial.completeOrthogonalIdempotents_op H.hc
  exact P_77_left_of_completeOrthogonalIdempotents (R := Rᵐᵒᵖ) hcop fun i =>
    BezoutPInjSerial.chain_of_principal_chain (hcop.idem i) (hchain i)

end SerialRowCmp

end DartLean
