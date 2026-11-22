module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_24.Coords
public import DartLean.Slop.Polynomial.CoeffVanishTwisted

@[expose] public section

namespace DartLean

/-! # `RING_000024` is Armendariz (`PROP_000155`)

Work with the word coordinates `co k` (`Coords.lean`; `0 ↦ 1`,
`1,2,3 ↦ x,y,z`, `4..9 ↦ xy,yx,yz,zy,zx,xz`, `10,11,12 ↦ xzy,yxz,zyx`) and their product formulas.
Let `f g = 0` in `R_24[t]` with coefficients `Fᵢ`, `Gⱼ`; every step below is an instance of the
leading-coefficient lemma `McCoy.coeff_vanish_twisted` (or its mirror) over the domain `𝔽₂`.

* If some `Gⱼ` has nonzero constant term, the augmentation kills every `Fᵢ`, and then, layer by
  layer (letters, length-`2` words, length-`3` words, using `co_w(u s) = co_w(u)·co₀(s)` once the
  shorter coordinates of `u` vanish), every coordinate of every `Fᵢ` vanishes: `f = 0`.
  Symmetrically if some `Fᵢ` has nonzero constant term, `g = 0`.
* Otherwise all coefficients lie in the radical.  For letters `u ≠ v`, `co_{uv}(r s) =
  co_u(r) co_v(s)`, so `co_u` vanishes on `f` or `co_v` vanishes on `g`.  For the length-`3`
  words, e.g. `co_{xzy}(r s) = co_x(r) co_{zy}(s) + co_{xz}(r) co_y(s)`: if `co_y ≡ 0` on `g` the
  first summand alone is a product, forcing `co_x ≡ 0` on `f` or `co_{zy} ≡ 0` on `g`; if
  `co_x ≡ 0` on `f` the second summand alone is, forcing `co_{xz} ≡ 0` on `f` or `co_y ≡ 0` on `g`.
  Together these make every coordinate of every `Fᵢ Gⱼ` vanish. -/

section

namespace McCoy

open Polynomial

/-- **Mirror image of `McCoy.coeff_vanish_twisted`.**

Let `c, d, e : R →+ A` be additive maps into a commutative ring without zero divisors with
`c (u s) = d u · e s` whenever `u` satisfies `P` and `s` satisfies `Q`.  If `f g = 0` with all
coefficients of `f` in `P` and of `g` in `Q`, and `d` does not kill some coefficient of `f`, then
`e` kills every coefficient of `g`. -/
theorem coeff_vanish_twisted_right {R : Type*} [Ring R] {A : Type*} [CommRing A]
    [NoZeroDivisors A] (c d e : R →+ A) (P Q : R → Prop)
    (hmul : ∀ u s : R, P u → Q s → c (u * s) = d u * e s)
    {f g : Polynomial R} (hfP : ∀ i, P (f.coeff i)) (hgQ : ∀ j, Q (g.coeff j))
    (hfg : f * g = 0) {i₁ : ℕ} (hi₁ : d (f.coeff i₁) ≠ 0) :
    ∀ j, e (g.coeff j) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁⟩ := hcon
  set S := g.support.filter (fun j => e (g.coeff j) ≠ 0) with hSdef
  set T := f.support.filter (fun i => d (f.coeff i) ≠ 0) with hTdef
  have hj₁S : j₁ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hj₁ (by rw [h, map_zero])), hj₁⟩
  have hi₁T : i₁ ∈ T := by
    rw [hTdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hi₁ (by rw [h, map_zero])), hi₁⟩
  set j₀ := S.max' ⟨j₁, hj₁S⟩ with hj₀
  set i₀ := T.max' ⟨i₁, hi₁T⟩ with hi₀
  have hj₀S : j₀ ∈ S := S.max'_mem _
  have hi₀T : i₀ ∈ T := T.max'_mem _
  have hcS : ∀ j, j₀ < j → e (g.coeff j) = 0 := by
    intro j hlt
    by_contra hne
    have hmem : j ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := S.le_max' j hmem
    omega
  have hcT : ∀ i, i₀ < i → d (f.coeff i) = 0 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ T := by
      rw [hTdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := T.le_max' i hmem
    omega
  have hzero : c ((f * g).coeff (i₀ + j₀)) = 0 := by rw [hfg]; simp
  rw [Polynomial.coeff_mul, map_sum] at hzero
  rw [Finset.sum_eq_single_of_mem ((i₀, j₀) : ℕ × ℕ) (Finset.mem_antidiagonal.mpr rfl)] at hzero
  · rw [hmul _ _ (hfP i₀) (hgQ j₀)] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Finset.mem_filter.mp hi₀T).2 h
    · exact (Finset.mem_filter.mp hj₀S).2 h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [hmul _ _ (hfP i) (hgQ j)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcS j (by omega), mul_zero]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hcT i h, zero_mul]

end McCoy

end

namespace R_24

open R_24 Polynomial

theorem nzd : NoZeroDivisors (ZMod 2) := ⟨fun {a b} => by revert a b; decide⟩

attribute [local instance] nzd

end R_24

open R_24 Polynomial R_24 in
/-- **`PROP_000155` (Armendariz) holds for `RING_000024`.** -/
@[dart_ring_property]
theorem P_155_R_24 : P_155 R_24 := by
  intro f g hfg i j
  -- the generic step
  have T : ∀ (c d e : Fin 13) (P Q : R_24 → Prop), (∀ i, P (f.coeff i)) →
      (∀ j, Q (g.coeff j)) → (∀ u s, P u → Q s → co c (u * s) = co d s * co e u) →
      (∀ i, co e (f.coeff i) = 0) ∨ (∀ j, co d (g.coeff j) = 0) := by
    intro c d e P Q hP hQ hm
    by_cases h : ∀ j, co d (g.coeff j) = 0
    · exact Or.inr h
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      exact Or.inl (McCoy.coeff_vanish_twisted (co c) (co d) (co e) P Q hm hP hQ hfg hj₁)
  by_cases hG0 : ∀ j, co 0 (g.coeff j) = 0
  · by_cases hF0 : ∀ i, co 0 (f.coeff i) = 0
    · -- both factors have coefficients in the radical
      set P0 : R_24 → Prop := fun u => co 0 u = 0
      have p1 := T 4 2 1 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_4]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      have p2 := T 5 1 2 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_5]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      have p3 := T 6 3 2 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_6]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      have p4 := T 7 2 3 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_7]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      have p5 := T 8 1 3 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_8]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      have p6 := T 9 3 1 P0 P0 hF0 hG0 (fun u s hu hs => by
        rw [co_mul_9]; simp only [P0] at hu hs; rw [hu, hs]; ring)
      -- the three length-3 words
      have q10 : (∀ i, co 1 (f.coeff i) = 0 ∧ co 9 (f.coeff i) = 0) ∨
          (∀ i, co 1 (f.coeff i) = 0) ∧ (∀ j, co 2 (g.coeff j) = 0) ∨
          (∀ j, co 2 (g.coeff j) = 0 ∧ co 7 (g.coeff j) = 0) := by
        rcases p1 with h1 | h2
        · rcases T 10 2 9 (fun u => co 0 u = 0 ∧ co 1 u = 0) P0 (fun i => ⟨hF0 i, h1 i⟩) hG0
            (fun u s hu hs => by
              rw [co_mul_10]; simp only [P0] at hs; rw [hu.1, hu.2, hs]; ring) with h | h
          · exact Or.inl fun i => ⟨h1 i, h i⟩
          · exact Or.inr (Or.inl ⟨h1, h⟩)
        · rcases T 10 7 1 P0 (fun s => co 0 s = 0 ∧ co 2 s = 0) hF0 (fun j => ⟨hG0 j, h2 j⟩)
            (fun u s hu hs => by
              rw [co_mul_10]; simp only [P0] at hu; rw [hu, hs.1, hs.2]; ring) with h | h
          · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact Or.inr (Or.inr fun j => ⟨h2 j, h j⟩)
      have q11 : (∀ i, co 2 (f.coeff i) = 0 ∧ co 5 (f.coeff i) = 0) ∨
          (∀ i, co 2 (f.coeff i) = 0) ∧ (∀ j, co 3 (g.coeff j) = 0) ∨
          (∀ j, co 3 (g.coeff j) = 0 ∧ co 9 (g.coeff j) = 0) := by
        rcases p3 with h1 | h2
        · rcases T 11 3 5 (fun u => co 0 u = 0 ∧ co 2 u = 0) P0 (fun i => ⟨hF0 i, h1 i⟩) hG0
            (fun u s hu hs => by
              rw [co_mul_11]; simp only [P0] at hs; rw [hu.1, hu.2, hs]; ring) with h | h
          · exact Or.inl fun i => ⟨h1 i, h i⟩
          · exact Or.inr (Or.inl ⟨h1, h⟩)
        · rcases T 11 9 2 P0 (fun s => co 0 s = 0 ∧ co 3 s = 0) hF0 (fun j => ⟨hG0 j, h2 j⟩)
            (fun u s hu hs => by
              rw [co_mul_11]; simp only [P0] at hu; rw [hu, hs.1, hs.2]; ring) with h | h
          · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact Or.inr (Or.inr fun j => ⟨h2 j, h j⟩)
      have q12 : (∀ i, co 3 (f.coeff i) = 0 ∧ co 7 (f.coeff i) = 0) ∨
          (∀ i, co 3 (f.coeff i) = 0) ∧ (∀ j, co 1 (g.coeff j) = 0) ∨
          (∀ j, co 1 (g.coeff j) = 0 ∧ co 5 (g.coeff j) = 0) := by
        rcases p5 with h1 | h2
        · rcases T 12 1 7 (fun u => co 0 u = 0 ∧ co 3 u = 0) P0 (fun i => ⟨hF0 i, h1 i⟩) hG0
            (fun u s hu hs => by
              rw [co_mul_12]; simp only [P0] at hs; rw [hu.1, hu.2, hs]; ring) with h | h
          · exact Or.inl fun i => ⟨h1 i, h i⟩
          · exact Or.inr (Or.inl ⟨h1, h⟩)
        · rcases T 12 5 3 P0 (fun s => co 0 s = 0 ∧ co 1 s = 0) hF0 (fun j => ⟨hG0 j, h2 j⟩)
            (fun u s hu hs => by
              rw [co_mul_12]; simp only [P0] at hu; rw [hu, hs.1, hs.2]; ring) with h | h
          · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact Or.inr (Or.inr fun j => ⟨h2 j, h j⟩)
      rw [eq_zero_iff_co]
      intro k
      have a0 := hF0 i
      have b0 := hG0 j
      fin_cases k
      · simp [co_mul_0, a0]
      · simp [co_mul_1, a0, b0]
      · simp [co_mul_2, a0, b0]
      · simp [co_mul_3, a0, b0]
      · rcases p1 with h | h <;> simp [co_mul_4, a0, b0, h]
      · rcases p2 with h | h <;> simp [co_mul_5, a0, b0, h]
      · rcases p3 with h | h <;> simp [co_mul_6, a0, b0, h]
      · rcases p4 with h | h <;> simp [co_mul_7, a0, b0, h]
      · rcases p5 with h | h <;> simp [co_mul_8, a0, b0, h]
      · rcases p6 with h | h <;> simp [co_mul_9, a0, b0, h]
      · rcases q10 with h | ⟨h, h'⟩ | h
        · simp [co_mul_10, a0, b0, (h i).1, (h i).2]
        · simp [co_mul_10, a0, b0, h i, h' j]
        · simp [co_mul_10, a0, b0, (h j).1, (h j).2]
      · rcases q11 with h | ⟨h, h'⟩ | h
        · simp [co_mul_11, a0, b0, (h i).1, (h i).2]
        · simp [co_mul_11, a0, b0, h i, h' j]
        · simp [co_mul_11, a0, b0, (h j).1, (h j).2]
      · rcases q12 with h | ⟨h, h'⟩ | h
        · simp [co_mul_12, a0, b0, (h i).1, (h i).2]
        · simp [co_mul_12, a0, b0, h i, h' j]
        · simp [co_mul_12, a0, b0, (h j).1, (h j).2]
    · -- some `Fᵢ` is a unit: then `g = 0`
      push Not at hF0
      obtain ⟨i₁, hi₁⟩ := hF0
      have b0 := hG0
      have L1 : ∀ k : Fin 13, (∀ u s : R_24, co 0 s = 0 → co k (u * s) = co 0 u * co k s) →
          ∀ j, co k (g.coeff j) = 0 := fun k hk =>
        McCoy.coeff_vanish_twisted_right (co k) (co 0) (co k) (fun _ => True)
          (fun s => co 0 s = 0) (fun u s _ hs => hk u s hs) (fun _ => trivial) b0 hfg hi₁
      have b1 := L1 1 fun u s hs => by rw [co_mul_1, hs]; ring
      have b2 := L1 2 fun u s hs => by rw [co_mul_2, hs]; ring
      have b3 := L1 3 fun u s hs => by rw [co_mul_3, hs]; ring
      have L2 : ∀ k : Fin 13, (∀ u s : R_24, co 0 s = 0 → co 1 s = 0 → co 2 s = 0 → co 3 s = 0 →
          co k (u * s) = co 0 u * co k s) → ∀ j, co k (g.coeff j) = 0 := fun k hk =>
        McCoy.coeff_vanish_twisted_right (co k) (co 0) (co k) (fun _ => True)
          (fun s => co 0 s = 0 ∧ co 1 s = 0 ∧ co 2 s = 0 ∧ co 3 s = 0)
          (fun u s _ hs => hk u s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
          (fun _ => trivial) (fun j => ⟨b0 j, b1 j, b2 j, b3 j⟩) hfg hi₁
      have b4 := L2 4 fun u s h0 _ h2 _ => by rw [co_mul_4, h0, h2]; ring
      have b5 := L2 5 fun u s h0 h1 _ _ => by rw [co_mul_5, h0, h1]; ring
      have b6 := L2 6 fun u s h0 _ _ h3 => by rw [co_mul_6, h0, h3]; ring
      have b7 := L2 7 fun u s h0 _ h2 _ => by rw [co_mul_7, h0, h2]; ring
      have b8 := L2 8 fun u s h0 h1 _ _ => by rw [co_mul_8, h0, h1]; ring
      have b9 := L2 9 fun u s h0 _ _ h3 => by rw [co_mul_9, h0, h3]; ring
      have L3 : ∀ k : Fin 13, (∀ u s : R_24, co 0 s = 0 → co 1 s = 0 → co 2 s = 0 → co 3 s = 0 →
          co 5 s = 0 → co 7 s = 0 → co 9 s = 0 → co k (u * s) = co 0 u * co k s) →
          ∀ j, co k (g.coeff j) = 0 := fun k hk =>
        McCoy.coeff_vanish_twisted_right (co k) (co 0) (co k) (fun _ => True)
          (fun s => co 0 s = 0 ∧ co 1 s = 0 ∧ co 2 s = 0 ∧ co 3 s = 0 ∧ co 5 s = 0 ∧ co 7 s = 0 ∧
            co 9 s = 0)
          (fun u s _ hs => hk u s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
            hs.2.2.2.2.2.2)
          (fun _ => trivial) (fun j => ⟨b0 j, b1 j, b2 j, b3 j, b5 j, b7 j, b9 j⟩) hfg hi₁
      have b10 := L3 10 fun u s h0 _ h2 _ _ h7 _ => by rw [co_mul_10, h0, h2, h7]; ring
      have b11 := L3 11 fun u s h0 _ _ h3 _ _ h9 => by rw [co_mul_11, h0, h3, h9]; ring
      have b12 := L3 12 fun u s h0 h1 _ _ h5 _ _ => by rw [co_mul_12, h0, h1, h5]; ring
      have hg0 : g.coeff j = 0 := by
        rw [eq_zero_iff_co]
        intro k
        fin_cases k
        exacts [b0 j, b1 j, b2 j, b3 j, b4 j, b5 j, b6 j, b7 j, b8 j, b9 j, b10 j, b11 j, b12 j]
      rw [hg0, mul_zero]
  · -- some `Gⱼ` is a unit: then `f = 0`
    push Not at hG0
    obtain ⟨j₁, hj₁⟩ := hG0
    have a0 : ∀ i, co 0 (f.coeff i) = 0 :=
      McCoy.coeff_vanish_twisted (co 0) (co 0) (co 0) _ _
        (fun u s (_ : True) (_ : True) => by rw [co_mul_0, mul_comm]) (fun _ => trivial)
        (fun _ => trivial) hfg hj₁
    have L1 : ∀ k : Fin 13, (∀ u s : R_24, co 0 u = 0 → co k (u * s) = co 0 s * co k u) →
        ∀ i, co k (f.coeff i) = 0 := fun k hk =>
      McCoy.coeff_vanish_twisted (co k) (co 0) (co k) (fun u => co 0 u = 0) (fun _ => True)
        (fun u s hu _ => hk u s hu) a0 (fun _ => trivial) hfg hj₁
    have a1 := L1 1 fun u s hu => by rw [co_mul_1, hu]; ring
    have a2 := L1 2 fun u s hu => by rw [co_mul_2, hu]; ring
    have a3 := L1 3 fun u s hu => by rw [co_mul_3, hu]; ring
    have L2 : ∀ k : Fin 13, (∀ u s : R_24, co 0 u = 0 → co 1 u = 0 → co 2 u = 0 → co 3 u = 0 →
        co k (u * s) = co 0 s * co k u) → ∀ i, co k (f.coeff i) = 0 := fun k hk =>
      McCoy.coeff_vanish_twisted (co k) (co 0) (co k)
        (fun u => co 0 u = 0 ∧ co 1 u = 0 ∧ co 2 u = 0 ∧ co 3 u = 0) (fun _ => True)
        (fun u s hu _ => hk u s hu.1 hu.2.1 hu.2.2.1 hu.2.2.2)
        (fun i => ⟨a0 i, a1 i, a2 i, a3 i⟩) (fun _ => trivial) hfg hj₁
    have a4 := L2 4 fun u s h0 h1 _ _ => by rw [co_mul_4, h0, h1]; ring
    have a5 := L2 5 fun u s h0 _ h2 _ => by rw [co_mul_5, h0, h2]; ring
    have a6 := L2 6 fun u s h0 _ h2 _ => by rw [co_mul_6, h0, h2]; ring
    have a7 := L2 7 fun u s h0 _ _ h3 => by rw [co_mul_7, h0, h3]; ring
    have a8 := L2 8 fun u s h0 _ _ h3 => by rw [co_mul_8, h0, h3]; ring
    have a9 := L2 9 fun u s h0 h1 _ _ => by rw [co_mul_9, h0, h1]; ring
    have L3 : ∀ k : Fin 13, (∀ u s : R_24, co 0 u = 0 → co 1 u = 0 → co 2 u = 0 → co 3 u = 0 →
        co 5 u = 0 → co 7 u = 0 → co 9 u = 0 → co k (u * s) = co 0 s * co k u) →
        ∀ i, co k (f.coeff i) = 0 := fun k hk =>
      McCoy.coeff_vanish_twisted (co k) (co 0) (co k)
        (fun u => co 0 u = 0 ∧ co 1 u = 0 ∧ co 2 u = 0 ∧ co 3 u = 0 ∧ co 5 u = 0 ∧ co 7 u = 0 ∧
          co 9 u = 0) (fun _ => True)
        (fun u s hu _ => hk u s hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1
          hu.2.2.2.2.2.2)
        (fun i => ⟨a0 i, a1 i, a2 i, a3 i, a5 i, a7 i, a9 i⟩) (fun _ => trivial) hfg hj₁
    have a10 := L3 10 fun u s h0 h1 _ _ _ _ h9 => by rw [co_mul_10, h0, h1, h9]; ring
    have a11 := L3 11 fun u s h0 _ h2 _ h5 _ _ => by rw [co_mul_11, h0, h2, h5]; ring
    have a12 := L3 12 fun u s h0 _ _ h3 _ h7 _ => by rw [co_mul_12, h0, h3, h7]; ring
    have hf0 : f.coeff i = 0 := by
      rw [eq_zero_iff_co]
      intro k
      fin_cases k
      exacts [a0 i, a1 i, a2 i, a3 i, a4 i, a5 i, a6 i, a7 i, a8 i, a9 i, a10 i, a11 i, a12 i]
    rw [hf0, zero_mul]

end DartLean
