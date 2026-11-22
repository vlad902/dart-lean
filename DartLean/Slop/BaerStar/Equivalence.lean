module

public import DartLean.Slop.BaerStar.Basic

@[expose] public section

/-! # Orthogonal additivity of \*-equivalence (Berberian 6.6–6.8, 18.5; Kaplansky 1951, 3.1)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), **6.6–6.8, pp. 32–34**
and **18.5, p. 88**; I. Kaplansky, *Projections in Banach algebras*, Ann. of Math. (2) **53**
(1951), **Lemma 3.1, pp. 238–239**.

* `exists_bisecting` / `sequiv_of_bisecting` — **Berberian 6.7**: for orthogonal projections
  `e, f`, `e ~ f` iff there is a projection `g` with `e = 2ege`, `f = 2fgf`, `g = 2geg = 2gfg`
  (no `1/2` needed: `g = RP(e + x)`).
* `sequiv_of_isPSup_of_mul_eq_zero` — **axiom F** (Berberian 6.8): orthogonal families
  `eᵢ ~ fᵢ` with `(sup eᵢ)(sup fᵢ) = 0` have `sup eᵢ ~ sup fᵢ`.  We follow Kaplansky's Lemma 3.1
  (bisecting projections `gᵢ ≤ eᵢ + fᵢ`, `g = sup gᵢ`) with Berberian's 6.7 in place of
  Kaplansky's `2gᵢ = eᵢ + xᵢ + xᵢ* + fᵢ`, instead of Berberian's reduction to a commutant.
* `SEquiv.isPSup_conj` — **axiom C** (Berberian 6.6): an equivalence `e ~ f` carries an
  orthogonal decomposition `e = sup eᵢ` to `f = sup (w* eᵢ w)`.
* `sequiv_of_sle_one_sub` — **Berberian 18.5**: if `sup eᵢ ≾ 1 - sup fᵢ` the equivalences
  `eᵢ ~ fᵢ` are addable.
-/

namespace DartLean

namespace BaerStar

variable {A : Type*} [Ring A] [StarRing A] (hB : IsBaerStarRing A)
include hB

/-- **Berberian 6.7 (⇒)**: for orthogonal projections `e ~ f` (via `x x* = e`, `x* x = f`) the
projection `g = RP(e + x)` satisfies `g ≤ e + f`, `e = 2ege`, `f = 2fgf`, `g = 2geg = 2gfg`. -/
theorem exists_bisecting {e f x : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hef : e * f = 0) (hx1 : x * star x = e) (hx2 : star x * x = f) :
    ∃ g : A, IsStarProjection g ∧ g ≤ₚ e + f ∧ e = 2 * (e * g * e) ∧ f = 2 * (f * g * f) ∧
      g = 2 * (g * e * g) ∧ g = 2 * (g * f * g) := by
  have ee := proj_mul_self he
  have ff := proj_mul_self hf
  have hfe : f * e = 0 := (mul_eq_zero_comm he hf).1 hef
  have hex : e * x = x := hB.mul_eq_of_mul_star he hx1
  have hxf : x * f = x := hB.mul_eq_of_star_mul hf hx2
  have hsxe : star x * e = star x := by simpa [star_mul, proj_star he] using congrArg star hex
  have hfsx : f * star x = star x := by simpa [star_mul, proj_star hf] using congrArg star hxf
  have hxe : x * e = 0 := by rw [← hxf, mul_assoc, hfe, mul_zero]
  have hesx : e * star x = 0 := by simpa [star_mul, proj_star he] using congrArg star hxe
  have hfx : f * x = 0 := by rw [← hex, ← mul_assoc, hfe, zero_mul]
  have hsxf : star x * f = 0 := by simpa [star_mul, proj_star hf] using congrArg star hfx
  have hxx : x * x = 0 := by
    calc x * x = (x * f) * (e * x) := by rw [hxf, hex]
      _ = x * (f * e) * x := by simp only [mul_assoc]
      _ = 0 := by rw [hfe, mul_zero, zero_mul]
  obtain ⟨g, hg, hg1, hg2⟩ := hB.exists_isRP (e + x)
  have gg := proj_mul_self hg
  have hef' : IsStarProjection (e + f) := he.add hf hef
  have hgle : g ≤ₚ e + f := IsRP.le_of_mul_eq ⟨hg, hg1, hg2⟩ hef' (by
    rw [add_mul, mul_add, mul_add, ee, hef, hxe, hxf, add_zero, zero_add])
  have hgef : g * (e + f) = g := PLE.mul_left hg hef' hgle
  -- (iii): `g x* = g e`, hence `x g = e g`
  have h3 : g * star x = g * e := by
    have := hg2 (e - star x) (by
      rw [add_mul, mul_sub, mul_sub, ee, hesx, hxe, hx1]; abel)
    rw [mul_sub, sub_eq_zero] at this; exact this.symm
  have h3' : x * g = e * g := by
    simpa [star_mul, proj_star hg, proj_star he] using congrArg star h3
  -- (iv): `e + x = 2 e g`
  have h4 : e + x = 2 * (e * g) := by rw [← hg1, add_mul, h3', two_mul]
  -- (vi): `g x = g f`
  have h6 : g * x = g * f := by
    have := hg2 (x - f) (by
      rw [add_mul, mul_sub, mul_sub, hex, hef, hxx, hxf]; abel)
    rw [mul_sub, sub_eq_zero] at this; exact this
  -- (viii): `x* + f = 2 f g`
  have h8 : star x + f = 2 * (f * g) := by
    have h : e + x = 2 * (x * g) := by rw [← hg1, add_mul, h3', two_mul]
    have := congrArg (star x * ·) h
    simp only [mul_add] at this
    rw [hsxe, hx2] at this
    rw [this, ← hx2]; simp only [two_mul, mul_add, mul_assoc]
  refine ⟨g, hg, hgle, ?_, ?_, ?_, ?_⟩
  · have := congrArg (· * e) h4
    simp only [add_mul, ee, hxe, add_zero] at this
    exact this.trans (by simp only [mul_assoc])
  · have := congrArg (· * f) h8
    simp only [add_mul, ff, hsxf, zero_add] at this
    exact this.trans (by simp only [mul_assoc])
  · have := congrArg (g * ·) h4
    simp only [mul_add, h6] at this
    rw [← mul_add, hgef] at this
    exact this.trans (by simp only [two_mul, mul_add, mul_assoc])
  · have := congrArg (g * ·) h8
    simp only [mul_add, h3] at this
    rw [← mul_add, hgef] at this
    exact this.trans (by simp only [two_mul, mul_add, mul_assoc])

omit hB in
/-- **Berberian 6.7 (⇐)**: a bisecting projection `g` makes `x = 2 e g f` a partial isometry
from `f` to `e`. -/
theorem sequiv_of_bisecting {e f g : A} (hf : IsStarProjection f) (hg : IsStarProjection g)
    (he : IsStarProjection e) (h1 : e = 2 * (e * g * e)) (h2 : f = 2 * (f * g * f))
    (h3 : g = 2 * (g * e * g)) (h4 : g = 2 * (g * f * g)) : SEquiv e f := by
  have ff := proj_mul_self hf
  have ee := proj_mul_self he
  have hs : star (2 * (e * g * f)) = 2 * (f * g * e) := by
    rw [star_mul, star_mul, star_mul, proj_star he, proj_star hg, proj_star hf, star_ofNat]
    simp only [two_mul, mul_two, mul_assoc]
  have ff' : ∀ y, f * (f * y) = f * y := fun y => by rw [← mul_assoc, ff]
  have ee' : ∀ y, e * (e * y) = e * y := fun y => by rw [← mul_assoc, ee]
  refine ⟨2 * (e * g * f), ?_, ?_⟩
  · rw [hs]
    have key : e = 2 * (e * (2 * (g * f * g)) * e) := by rw [← h4]; exact h1
    conv_rhs => rw [key]
    simp only [two_mul, add_mul, mul_add, mul_assoc, ff']
  · rw [hs]
    have key : f = 2 * (f * (2 * (g * e * g)) * f) := by rw [← h3]; exact h2
    conv_rhs => rw [key]
    simp only [two_mul, add_mul, mul_add, mul_assoc, ee']

/-- **Axiom F** (Berberian 6.8, Kaplansky Lemma 3.1): if `(eᵢ)`, `(fᵢ)` are orthogonal families
of projections with `eᵢ ~ fᵢ`, `E = sup eᵢ`, `F = sup fᵢ` and `E F = 0`, then `E ~ F`. -/
theorem sequiv_of_isPSup_of_mul_eq_zero {ι : Type*} {e f : ι → A}
    (he : ∀ i, IsStarProjection (e i)) (hf : ∀ i, IsStarProjection (f i))
    (heo : ∀ i j, i ≠ j → e i * e j = 0) (hfo : ∀ i j, i ≠ j → f i * f j = 0)
    (hef : ∀ i, SEquiv (e i) (f i)) {E F : A} (hE : IsPSup (Set.range e) E)
    (hF : IsPSup (Set.range f) F) (hEF : E * F = 0) : SEquiv E F := by
  have hEp := hE.1
  have hFp := hF.1
  have heP : ∀ p ∈ Set.range e, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact he i
  have hfP : ∀ p ∈ Set.range f, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hf i
  have hEe : ∀ i, E * e i = e i := fun i => hE.2.1 _ ⟨i, rfl⟩
  have hFf : ∀ i, F * f i = f i := fun i => hF.2.1 _ ⟨i, rfl⟩
  have heE : ∀ i, e i * E = e i := fun i => PLE.mul_left (he i) hEp (hE.2.1 _ ⟨i, rfl⟩)
  have hfF : ∀ i, f i * F = f i := fun i => PLE.mul_left (hf i) hFp (hF.2.1 _ ⟨i, rfl⟩)
  have hFE : F * E = 0 := (mul_eq_zero_comm hEp hFp).1 hEF
  have hEf : ∀ i, E * f i = 0 := fun i => by rw [← hFf i, ← mul_assoc, hEF, zero_mul]
  have hFe : ∀ i, F * e i = 0 := fun i => by rw [← hEe i, ← mul_assoc, hFE, zero_mul]
  have hef0 : ∀ i j, e i * f j = 0 := fun i j => by rw [← heE i, mul_assoc, hEf, mul_zero]
  have hfe0 : ∀ i j, f i * e j = 0 := fun i j => by rw [← hfF i, mul_assoc, hFe, mul_zero]
  -- bisecting projections
  have hg : ∀ i, ∃ g : A, IsStarProjection g ∧ g ≤ₚ e i + f i ∧
      e i = 2 * (e i * g * e i) ∧ f i = 2 * (f i * g * f i) ∧
      g = 2 * (g * e i * g) ∧ g = 2 * (g * f i * g) := fun i => by
    obtain ⟨x, hx1, hx2⟩ := hef i
    exact exists_bisecting hB (he i) (hf i) (hef0 i i) hx1 hx2
  choose g hgp hgu hge hgf hgge hggf using hg
  set u : ι → A := fun i => e i + f i with hu
  have hup : ∀ i, IsStarProjection (u i) := fun i => (he i).add (hf i) (hef0 i i)
  have hgu' : ∀ i, u i * g i = g i := hgu
  have hgu'' : ∀ i, g i * u i = g i := fun i => PLE.mul_left (hgp i) (hup i) (hgu i)
  have huu : ∀ i j, i ≠ j → u i * u j = 0 := fun i j hij => by
    simp only [hu, add_mul, mul_add, heo i j hij, hfo i j hij, hef0, hfe0, add_zero]
  have hug : ∀ i j, i ≠ j → u i * g j = 0 := fun i j hij => by
    rw [← hgu' j, ← mul_assoc, huu i j hij, zero_mul]
  have hgu0 : ∀ i j, i ≠ j → g j * u i = 0 := fun i j hij => by
    rw [← hgu'' j, mul_assoc, huu j i (Ne.symm hij), mul_zero]
  have hgg : ∀ i j, i ≠ j → g i * g j = 0 := fun i j hij => by
    rw [← hgu'' i, mul_assoc, hug i j hij, mul_zero]
  have hgP : ∀ p ∈ Set.range g, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hgp i
  obtain ⟨G, hG⟩ := hB.exists_isPSup (Set.range g) hgP
  have hGp := hG.1
  have hGg : ∀ i, G * g i = g i := fun i => hG.2.1 _ ⟨i, rfl⟩
  have hgG : ∀ i, g i * G = g i := fun i => PLE.mul_left (hgp i) hGp (hG.2.1 _ ⟨i, rfl⟩)
  -- `u i` commutes with `G`, and `G u i = g i`
  have hcomm : ∀ i, Commute (u i) G := fun i => by
    have hc : ∀ p ∈ Set.range g, Commute (u i) p := by
      rintro _ ⟨j, rfl⟩
      by_cases hij : i = j
      · subst hij; change u i * g i = g i * u i; rw [hgu', hgu'']
      · change u i * g j = g j * u i; rw [hug i j hij, hgu0 i j hij]
    exact hG.commute hB hgP (by simpa [proj_star (hup i)] using hc) (by
      simpa [proj_star (hup i)] using hc)
  have hGu : ∀ i, G * u i = g i := fun i => by
    have hGup : IsStarProjection (G * u i) := hGp.mul (hup i) (hcomm i).symm
    have hle : g i ≤ₚ G * u i := by
      change G * u i * g i = g i; rw [mul_assoc, hgu', hGg]
    have hq := isStarProjection_sub (hgp i) hGup hle
    have := hG.eq_zero_of_ple hB hgP (q := G * u i - g i) (by
      change G * (G * u i - g i) = G * u i - g i
      rw [mul_sub, ← mul_assoc, proj_mul_self hGp, hGg]) (by
      rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij; rw [mul_sub, ← mul_assoc, hgG, hgu'', proj_mul_self (hgp j), sub_self]
      · rw [mul_sub, ← mul_assoc, hgG, hgu0 i j (Ne.symm hij), hgg j i hij, sub_self])
    exact sub_eq_zero.1 this
  have hue : ∀ i, u i * e i = e i := fun i => by
    simp only [hu, add_mul, proj_mul_self (he i), hfe0, add_zero]
  have huf : ∀ i, u i * f i = f i := fun i => by
    simp only [hu, add_mul, proj_mul_self (hf i), hef0, zero_add]
  have hGe : ∀ i, G * e i = g i * e i := fun i => by
    conv_lhs => rw [← hue i]
    rw [← mul_assoc, hGu]
  have hGf : ∀ i, G * f i = g i * f i := fun i => by
    conv_lhs => rw [← huf i]
    rw [← mul_assoc, hGu]
  have hEu : ∀ i, E * u i = e i := fun i => by simp only [hu, mul_add, hEe, hEf, add_zero]
  have hFu : ∀ i, F * u i = f i := fun i => by simp only [hu, mul_add, hFf, hFe, zero_add]
  have hEg : ∀ i, E * g i = e i * g i := fun i => by
    conv_lhs => rw [← hgu' i]
    rw [← mul_assoc, hEu]
  have hFg : ∀ i, F * g i = f i * g i := fun i => by
    conv_lhs => rw [← hgu' i]
    rw [← mul_assoc, hFu]
  refine sequiv_of_bisecting hFp hGp hEp ?_ ?_ ?_ ?_
  · have := hE.mul_eq_zero_right hB heP (y := 2 * (E * G) - 1) (by
      rintro _ ⟨i, rfl⟩
      have hy : (2 * (E * G) - 1) * e i = 2 * (E * (G * e i)) - e i := by
        rw [sub_mul, one_mul, mul_assoc, mul_assoc]
      rw [hy, hGe, ← mul_assoc E, hEg, sub_eq_zero]; exact (hge i).symm)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm.trans (by simp only [mul_assoc])
  · have := hF.mul_eq_zero_right hB hfP (y := 2 * (F * G) - 1) (by
      rintro _ ⟨i, rfl⟩
      have hy : (2 * (F * G) - 1) * f i = 2 * (F * (G * f i)) - f i := by
        rw [sub_mul, one_mul, mul_assoc, mul_assoc]
      rw [hy, hGf, ← mul_assoc F, hFg, sub_eq_zero]; exact (hgf i).symm)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm.trans (by simp only [mul_assoc])
  · have := hG.mul_eq_zero_right hB hgP (y := 2 * (G * E) - 1) (by
      rintro _ ⟨i, rfl⟩
      have hy : (2 * (G * E) - 1) * g i = 2 * (G * (E * g i)) - g i := by
        rw [sub_mul, one_mul, mul_assoc, mul_assoc]
      rw [hy, hEg, ← mul_assoc G, hGe, sub_eq_zero]; exact (hgge i).symm)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm.trans (by simp only [mul_assoc])
  · have := hG.mul_eq_zero_right hB hgP (y := 2 * (G * F) - 1) (by
      rintro _ ⟨i, rfl⟩
      have hy : (2 * (G * F) - 1) * g i = 2 * (G * (F * g i)) - g i := by
        rw [sub_mul, one_mul, mul_assoc, mul_assoc]
      rw [hy, hFg, ← mul_assoc G, hGf, sub_eq_zero]; exact (hggf i).symm)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm.trans (by simp only [mul_assoc])

/-- **Axiom C** (Berberian 6.6): if `w w* = E`, `w* w = F` and `E = sup eᵢ`, then
`F = sup (w* eᵢ w)`, with `eᵢ ~ w* eᵢ w`. -/
theorem isPSup_conj {ι : Type*} {e : ι → A} (he : ∀ i, IsStarProjection (e i)) {E F w : A}
    (hEp : IsStarProjection E) (hw1 : w * star w = E) (hw2 : star w * w = F)
    (hE : IsPSup (Set.range e) E) :
    IsPSup (Set.range fun i => star w * e i * w) F ∧
      (∀ i, IsStarProjection (star w * e i * w)) ∧ (∀ i, SEquiv (e i) (star w * e i * w)) := by
  have heP : ∀ p ∈ Set.range e, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact he i
  have hEw : E * w = w := hB.mul_eq_of_mul_star hEp hw1
  have hFp : IsStarProjection F := hw2 ▸ hB.isStarProjection_star_mul hEp hw1
  have hEe : ∀ i, E * e i = e i := fun i => hE.2.1 _ ⟨i, rfl⟩
  have heE : ∀ i, e i * E = e i := fun i => PLE.mul_left (he i) hEp (hE.2.1 _ ⟨i, rfl⟩)
  have hequiv : ∀ i, SEquiv (e i) (star w * e i * w) := fun i =>
    ⟨e i * w, by rw [proj_mul_mul_star (he i), hw1, heE, proj_mul_self (he i)],
      star_mul_proj_mul (he i)⟩
  have hproj : ∀ i, IsStarProjection (star w * e i * w) := fun i =>
    (hequiv i).isStarProjection_right hB (he i)
  refine ⟨⟨hFp, ?_, fun q hq hub => ?_⟩, hproj, hequiv⟩
  · rintro _ ⟨i, rfl⟩
    change F * (star w * e i * w) = star w * e i * w
    rw [← hw2]
    calc star w * w * (star w * e i * w) = star w * ((w * star w) * e i) * w := by
          simp only [mul_assoc]
      _ = star w * e i * w := by rw [hw1, hEe]
  · -- `eᵢ w (1 - q) = 0` for all `i`, hence `E w (1 - q) = 0`
    have h0 : E * (w * (1 - q)) = 0 := hE.mul_eq_zero hB heP (by
      rintro _ ⟨i, rfl⟩
      have h1 := (ple_iff_mul_one_sub_eq_zero (hproj i) hq).1 (hub _ ⟨i, rfl⟩)
      calc e i * (w * (1 - q)) = (w * star w) * e i * (w * (1 - q)) := by rw [hw1, hEe]
        _ = w * (star w * e i * w * (1 - q)) := by simp only [mul_assoc]
        _ = 0 := by rw [h1, mul_zero])
    rw [← mul_assoc, hEw] at h0
    rw [ple_iff_mul_one_sub_eq_zero hFp hq, ← hw2, mul_assoc, h0, mul_zero]

/-- **Berberian 18.5**: if `E = sup eᵢ ≾ 1 - F` with `F = sup fᵢ`, orthogonal families and
`eᵢ ~ fᵢ`, then `E ~ F`. -/
theorem sequiv_of_sle_one_sub {ι : Type*} {e f : ι → A}
    (he : ∀ i, IsStarProjection (e i)) (hf : ∀ i, IsStarProjection (f i))
    (heo : ∀ i j, i ≠ j → e i * e j = 0) (hfo : ∀ i j, i ≠ j → f i * f j = 0)
    (hef : ∀ i, SEquiv (e i) (f i)) {E F : A} (hE : IsPSup (Set.range e) E)
    (hF : IsPSup (Set.range f) F) (h : SLE E (1 - F)) : SEquiv E F := by
  obtain ⟨F', hF'p, hF'le, w, hw1, hw2⟩ := h
  obtain ⟨hsup, hproj, hequiv⟩ := isPSup_conj hB he hE.1 hw1 hw2 hE
  have hF'F : F' * F = 0 := by
    have := PLE.mul_left hF'p hF.1.one_sub hF'le
    rw [mul_sub, mul_one, sub_eq_self] at this; exact this
  have hF'eq : SEquiv F' F := sequiv_of_isPSup_of_mul_eq_zero hB hproj hf
    (fun i j hij => by
      calc star w * e i * w * (star w * e j * w)
          = star w * (e i * (w * star w) * e j) * w := by simp only [mul_assoc]
        _ = 0 := by
          rw [hw1, PLE.mul_left (he i) hE.1 (hE.2.1 _ ⟨i, rfl⟩), heo i j hij, mul_zero,
            zero_mul])
    hfo (fun i => ((hequiv i).symm.trans hB (hproj i) (hef i))) hsup hF hF'F
  exact SEquiv.trans hB hE.1 ⟨w, hw1, hw2⟩ hF'eq

end BaerStar

end DartLean
