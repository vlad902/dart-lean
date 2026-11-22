module

public import DartLean.Slop.RingProperties.P_53.Def
import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

namespace P53

/-! # Weakly clean elements and corner rings, elementwise

Two lemmas of J. Šter, *Weakly clean rings*, J. Algebra **401** (2014) 1–12, stated for
elements of a ring `R` (no corner-ring type), so that they can be chained inside a single
ambient ring:

* `exists_corner_of_weaklyClean` — the note after Šter's Proposition 2.5 (from the proof of
  J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra **40** (2012)
  1595–1604, Proposition 3.3(ii)): an element `A ∈ eRe` which is weakly clean in `R` is weakly
  clean in `eRe`.  The witnesses are returned as elements of `R` lying in `eRe`; the unit of
  `eRe` comes with its `eRe`-inverse.  `MP_7_P_53` is this lemma applied to each `A ∈ eRe`.
* `weaklyClean_of_corner_elem` — Šter's Lemma 2.6: if `1 - f ∈ Ra` is idempotent and `f a f` is
  weakly clean in `fRf`, then `a` is weakly clean in `R`.
-/

variable {R : Type*} [Ring R]

/-- **Šter, the note after Prop. 2.5** (*Weakly clean rings*, 2014; from the proof of *Corner
rings of a clean ring need not be clean*, Prop. 3.3(ii)): if `A ∈ eRe` is weakly clean in `R`,
then it is weakly clean in the corner `eRe`.  Elementwise: there are an idempotent `g ∈ eRe`, a
unit `v` of `eRe` with `eRe`-inverse `vi`, and `s` with `A - g - v = (e - g) s A`. -/
theorem exists_corner_of_weaklyClean {e A : R} (he : IsIdempotentElem e) (heA : e * A = A)
    (hAe : A * e = A) (h : WeaklyClean A) :
    ∃ g v vi s : R, g * g = g ∧ e * g = g ∧ g * e = g ∧ e * v = v ∧ v * e = v ∧
      e * vi = vi ∧ vi * e = vi ∧ v * vi = e ∧ vi * v = e ∧ A - g - v = (e - g) * s * A := by
  -- ## Peirce data for `e`
  have hee : e * e = e := he.eq
  obtain ⟨f, hf_def⟩ : ∃ f : R, f = 1 - e := ⟨_, rfl⟩
  have hef : e * f = 0 := by rw [hf_def, mul_sub, mul_one, hee, sub_self]
  have hfe : f * e = 0 := by rw [hf_def, sub_mul, one_mul, hee, sub_self]
  have hff : f * f = f := by rw [hf_def]; exact he.one_sub.eq
  have hAf : A * f = 0 := by rw [hf_def, mul_sub, mul_one, hAe, sub_self]
  -- ## Weak cleanness of `A` in `R`
  obtain ⟨g, u, r, hg, hu, heq0⟩ := h
  obtain ⟨w, huw, hwu⟩ : ∃ w : R, u * w = 1 ∧ w * u = 1 := by
    obtain ⟨U, hU⟩ := hu
    exact ⟨((U⁻¹ : Rˣ) : R), by rw [← hU]; exact U.mul_inv, by rw [← hU]; exact U.inv_mul⟩
  have hgg : g * g = g := hg.eq
  obtain ⟨k, hk_def⟩ : ∃ k : R, k = 1 - g := ⟨_, rfl⟩
  have hgk : g * k = 0 := by rw [hk_def, mul_sub, mul_one, hgg, sub_self]
  have hkg : k * g = 0 := by rw [hk_def, sub_mul, one_mul, hgg, sub_self]
  have hgk1 : g + k = 1 := by rw [hk_def]; abel
  have hg1k : g = 1 - k := by rw [hk_def]; abel
  have heq : A - g - u = k * r * A := by rw [hk_def]; exact heq0
  -- ## `g f + u f = 0`
  have hzero : (A - g - u) * f = 0 := by rw [heq, mul_assoc, hAf, mul_zero]
  have hgf : g * f + u * f = 0 := by
    have h1 : g * f + u * f = A * f - (A - g - u) * f := by noncomm_ring
    rw [hAf, hzero, sub_zero] at h1
    exact h1
  have hufg : u * f = -(g * f) := by
    have h1 : u * f = g * f + u * f - g * f := by abel
    rw [hgf, zero_sub] at h1; exact h1
  have hgfu : g * f = -(u * f) := by
    have h1 : g * f = g * f + u * f - u * f := by abel
    rw [hgf, zero_sub] at h1; exact h1
  -- ## `e w g ∈ eRe`
  have hwgf : w * (g * f) = -f := by
    rw [hgfu]
    calc w * -(u * f) = -(w * u * f) := by noncomm_ring
      _ = -((1 : R) * f) := by rw [hwu]
      _ = -f := by rw [one_mul]
  have hewgf : e * w * g * f = 0 := by
    calc e * w * g * f = e * (w * (g * f)) := by noncomm_ring
      _ = e * -f := by rw [hwgf]
      _ = -(e * f) := by noncomm_ring
      _ = 0 := by rw [hef, neg_zero]
  have hewge : e * w * g * e = e * w * g := by
    have h1 : e * w * g * e = e * w * g - e * w * g * f := by rw [hf_def]; noncomm_ring
    rw [hewgf, sub_zero] at h1
    exact h1
  -- ## `u e = u + g f`, and the swap identity `(e w g)(e u e) = e w g u`
  have hue : u * e = u + g * f := by
    have h1 : u * e = u - u * f := by rw [hf_def]; noncomm_ring
    rw [h1, hufg]; abel
  have hswap : e * w * g * (e * u * e) = e * w * g * u := by
    calc e * w * g * (e * u * e) = e * w * g * e * u * e := by noncomm_ring
      _ = e * w * g * u * e := by rw [hewge]
      _ = e * w * g * (u * e) := by noncomm_ring
      _ = e * w * g * (u + g * f) := by rw [hue]
      _ = e * w * g * u + e * w * (g * g) * f := by noncomm_ring
      _ = e * w * g * u + e * w * g * f := by rw [hgg]
      _ = e * w * g * u := by rw [hewgf, add_zero]
  -- ## The idempotent `ε = e u e w g` of `eRe`
  have hEval : e * (u * e * w * g) * e = e * u * e * w * g := by
    calc e * (u * e * w * g) * e = e * u * (e * w * g * e) := by noncomm_ring
      _ = e * u * (e * w * g) := by rw [hewge]
      _ = e * u * e * w * g := by noncomm_ring
  have hepsidem : e * u * e * w * g * (e * u * e * w * g) = e * u * e * w * g := by
    calc e * u * e * w * g * (e * u * e * w * g)
        = e * u * (e * w * g * (e * u * e)) * w * g := by noncomm_ring
      _ = e * u * (e * w * g * u) * w * g := by rw [hswap]
      _ = e * u * e * w * g * (u * w) * g := by noncomm_ring
      _ = e * u * e * w * g * (1 : R) * g := by rw [huw]
      _ = e * u * e * w * (g * g) := by noncomm_ring
      _ = e * u * e * w * g := by rw [hgg]
  have hepse : e * u * e * w * g * e = e * u * e * w * g := by
    calc e * u * e * w * g * e = e * u * (e * w * g * e) := by noncomm_ring
      _ = e * u * (e * w * g) := by rw [hewge]
      _ = e * u * e * w * g := by noncomm_ring
  -- ## The square-zero element `n = k f w g` and the unit `v = (1 - n) u`
  obtain ⟨n, hn_def⟩ : ∃ n : R, n = k * f * w * g := ⟨_, rfl⟩
  have hnn : n * n = 0 := by
    rw [hn_def]
    calc k * f * w * g * (k * f * w * g) = k * f * w * (g * k) * f * w * g := by noncomm_ring
      _ = k * f * w * (0 : R) * f * w * g := by rw [hgk]
      _ = 0 := by noncomm_ring
  have hgn : g * n = 0 := by
    rw [hn_def]
    calc g * (k * f * w * g) = g * k * f * w * g := by noncomm_ring
      _ = (0 : R) * f * w * g := by rw [hgk]
      _ = 0 := by noncomm_ring
  have hngf : n * (g * f) = -(k * f) := by
    rw [hn_def]
    calc k * f * w * g * (g * f) = k * f * (w * (g * g * f)) := by noncomm_ring
      _ = k * f * (w * (g * f)) := by rw [hgg]
      _ = k * f * -f := by rw [hwgf]
      _ = -(k * (f * f)) := by noncomm_ring
      _ = -(k * f) := by rw [hff]
  obtain ⟨v, hv_def⟩ : ∃ v : R, v = (1 - n) * u := ⟨_, rfl⟩
  obtain ⟨vi, hvi_def⟩ : ∃ vi : R, vi = w * (1 + n) := ⟨_, rfl⟩
  have hvvi : v * vi = 1 := by
    rw [hv_def, hvi_def]
    calc (1 - n) * u * (w * (1 + n)) = (1 - n) * (u * w) * (1 + n) := by noncomm_ring
      _ = (1 - n) * (1 : R) * (1 + n) := by rw [huw]
      _ = 1 - n * n := by noncomm_ring
      _ = 1 := by rw [hnn, sub_zero]
  have hviv : vi * v = 1 := by
    rw [hv_def, hvi_def]
    calc w * (1 + n) * ((1 - n) * u) = w * (1 - n * n) * u := by noncomm_ring
      _ = w * (1 - (0 : R)) * u := by rw [hnn]
      _ = w * u := by noncomm_ring
      _ = 1 := hwu
  -- ## `v f = -f` and `v⁻¹ f = -f`
  have hvf : v * f = -f := by
    rw [hv_def]
    calc (1 - n) * u * f = (1 - n) * (u * f) := by noncomm_ring
      _ = (1 - n) * -(g * f) := by rw [hufg]
      _ = -(g * f) + n * (g * f) := by noncomm_ring
      _ = -(g * f) + -(k * f) := by rw [hngf]
      _ = -((g + k) * f) := by noncomm_ring
      _ = -((1 : R) * f) := by rw [hgk1]
      _ = -f := by rw [one_mul]
  have hvif : vi * f = -f := by
    have h1 : vi * (v * f) = f := by rw [← mul_assoc, hviv, one_mul]
    rw [hvf, mul_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hve : v * e = v + f := by
    have h1 : v * e = v - v * f := by rw [hf_def]; noncomm_ring
    rw [h1, hvf]; abel
  have hvie : vi * e = vi + f := by
    have h1 : vi * e = vi - vi * f := by rw [hf_def]; noncomm_ring
    rw [h1, hvif]; abel
  -- ## `e v e` is a unit of `eRe`
  have hVV : e * v * e * (e * vi * e) = e := by
      calc e * v * e * (e * vi * e) = e * v * (e * e) * vi * e := by noncomm_ring
        _ = e * v * e * vi * e := by rw [hee]
        _ = e * (v + f) * vi * e := by rw [← hve]; noncomm_ring
        _ = e * (v * vi) * e + e * f * vi * e := by noncomm_ring
        _ = e * (1 : R) * e + e * f * (vi * e) := by rw [hvvi]; noncomm_ring
        _ = e * (1 : R) * e + (0 : R) * (vi * e) := by rw [hef]
        _ = e * e := by noncomm_ring
        _ = e := hee
  have hVV' : e * vi * e * (e * v * e) = e := by
      calc e * vi * e * (e * v * e) = e * vi * (e * e) * v * e := by noncomm_ring
        _ = e * vi * e * v * e := by rw [hee]
        _ = e * (vi + f) * v * e := by rw [← hvie]; noncomm_ring
        _ = e * (vi * v) * e + e * f * v * e := by noncomm_ring
        _ = e * (1 : R) * e + e * f * (v * e) := by rw [hviv]; noncomm_ring
        _ = e * (1 : R) * e + (0 : R) * (v * e) := by rw [hef]
        _ = e * e := by noncomm_ring
        _ = e := hee
  -- ## `g A = g + g u`
  have hgA : g * A = g + g * u := by
    have h1 : g * (A - g - u) = 0 := by
      rw [heq]
      calc g * (k * r * A) = g * k * r * A := by noncomm_ring
        _ = (0 : R) * r * A := by rw [hgk]
        _ = 0 := by noncomm_ring
    have h2 : g * A = g * (A - g - u) + g * g + g * u := by noncomm_ring
    rw [h1, hgg, zero_add] at h2
    exact h2
  -- ## `ε (A - ε - e v e) = 0`
  have huf_eq : u - u * e = u * f := by rw [hf_def]; noncomm_ring
  have hEA : e * u * e * w * g * A = e * u * e * w * (g + g * u) := by
    calc e * u * e * w * g * A = e * u * e * w * (g * A) := by noncomm_ring
      _ = e * u * e * w * (g + g * u) := by rw [hgA]
  have hEV : e * u * e * w * g * (e * v * e) = e * u * e * w * g * u * e := by
    calc e * u * e * w * g * (e * v * e) = e * u * e * w * g * e * v * e := by noncomm_ring
      _ = e * u * e * w * g * v * e := by rw [hepse]
      _ = e * u * e * w * g * ((1 - n) * u) * e := by rw [hv_def]
      _ = e * u * e * w * g * u * e - e * u * e * w * (g * n) * u * e := by noncomm_ring
      _ = e * u * e * w * g * u * e - e * u * e * w * (0 : R) * u * e := by rw [hgn]
      _ = e * u * e * w * g * u * e := by noncomm_ring
  have hkeyzero : e * u * e * w * g * (A - e * u * e * w * g - e * v * e) = 0 := by
    have hexp : e * u * e * w * g * (A - e * u * e * w * g - e * v * e)
        = e * u * e * w * g * A - e * u * e * w * g * (e * u * e * w * g)
          - e * u * e * w * g * (e * v * e) := by noncomm_ring
    rw [hexp, hEA, hEV, hepsidem]
    calc e * u * e * w * (g + g * u) - e * u * e * w * g - e * u * e * w * g * u * e
        = e * u * e * w * g * (u - u * e) := by noncomm_ring
      _ = e * u * e * w * g * (u * f) := by rw [huf_eq]
      _ = e * u * e * w * g * -(g * f) := by rw [hufg]
      _ = -(e * u * (e * w * (g * g) * f)) := by noncomm_ring
      _ = -(e * u * (e * w * g * f)) := by rw [hgg]
      _ = -(e * u * (0 : R)) := by rw [hewgf]
      _ = 0 := by noncomm_ring
  -- ## `ε + e v e = (e u e w + e u f w k)(g + u) ∈ Ra`
  have hen : e * n = e * u * f * w * g := by
    rw [hn_def, hk_def]
    calc e * ((1 - g) * f * w * g) = e * f * w * g - e * (g * f) * w * g := by noncomm_ring
      _ = (0 : R) * w * g - e * (g * f) * w * g := by rw [hef]
      _ = -(e * (g * f) * w * g) := by noncomm_ring
      _ = -(e * -(u * f) * w * g) := by rw [hgfu]
      _ = e * u * f * w * g := by noncomm_ring
  have hVval : e * v * e = e * u * e + e * u * f * w * k * u * e := by
    rw [hv_def]
    calc e * ((1 - n) * u) * e = e * u * e - e * n * u * e := by noncomm_ring
      _ = e * u * e - e * u * f * w * g * u * e := by rw [hen]
      _ = e * u * e - e * u * f * w * (1 - k) * u * e := by rw [← hg1k]
      _ = e * u * e - e * u * f * (w * u) * e + e * u * f * w * k * u * e := by noncomm_ring
      _ = e * u * e - e * u * f * (1 : R) * e + e * u * f * w * k * u * e := by rw [hwu]
      _ = e * u * e - e * u * (f * e) + e * u * f * w * k * u * e := by noncomm_ring
      _ = e * u * e - e * u * (0 : R) + e * u * f * w * k * u * e := by rw [hfe]
      _ = e * u * e + e * u * f * w * k * u * e := by noncomm_ring
  have hguA : g + u = (1 - k * r) * A := by
    have h1 : (1 - k * r) * A = A - k * r * A := by noncomm_ring
    rw [h1, ← heq]; abel
  have hgue : (g + u) * e = g + u := by
    rw [hguA]
    calc (1 - k * r) * A * e = (1 - k * r) * (A * e) := by noncomm_ring
      _ = (1 - k * r) * A := by rw [hAe]
  have hA1 : e * u * e = e * u * e * w * u := by
    calc e * u * e = e * u * e * (1 : R) := by rw [mul_one]
      _ = e * u * e * (w * u) := by rw [hwu]
      _ = e * u * e * w * u := by noncomm_ring
  have hA2 : k * (u * e) = k * (g + u) := by
    calc k * (u * e) = k * g * e + k * (u * e) := by rw [hkg]; noncomm_ring
      _ = k * ((g + u) * e) := by noncomm_ring
      _ = k * (g + u) := by rw [hgue]
  have hsum : e * u * e * w * g + e * v * e
      = (e * u * e * w + e * u * f * w * k) * (g + u) := by
    rw [hVval]
    calc e * u * e * w * g + (e * u * e + e * u * f * w * k * u * e)
        = e * u * e * w * g + e * u * e * w * u + e * u * f * w * (k * (u * e)) := by
          rw [← hA1]; noncomm_ring
      _ = e * u * e * w * g + e * u * e * w * u + e * u * f * w * (k * (g + u)) := by rw [hA2]
      _ = (e * u * e * w + e * u * f * w * k) * (g + u) := by noncomm_ring
  obtain ⟨s, hsA⟩ : ∃ s : R, A - e * u * e * w * g - e * v * e = s * A := by
    refine ⟨1 - (e * u * e * w + e * u * f * w * k) * (1 - k * r), ?_⟩
    have h1 : e * u * e * w * g + e * v * e
        = (e * u * e * w + e * u * f * w * k) * ((1 - k * r) * A) := by
      rw [hsum, hguA]
    calc A - e * u * e * w * g - e * v * e
        = A - (e * u * e * w * g + e * v * e) := by abel
      _ = A - (e * u * e * w + e * u * f * w * k) * ((1 - k * r) * A) := by rw [h1]
      _ = (1 - (e * u * e * w + e * u * f * w * k) * (1 - k * r)) * A := by noncomm_ring  -- ## Assembling the weakly clean decomposition in `eRe`
  have heX : e * (A - e * u * e * w * g - e * v * e)
      = A - e * u * e * w * g - e * v * e := by
    calc e * (A - e * u * e * w * g - e * v * e)
        = e * A - e * e * u * e * w * g - e * e * v * e := by noncomm_ring
      _ = A - e * u * e * w * g - e * v * e := by rw [heA, hee]
  have hfin : A - e * u * e * w * g - e * v * e = (e - e * u * e * w * g) * s * A := by
    calc A - e * u * e * w * g - e * v * e
        = e * (A - e * u * e * w * g - e * v * e)
          - e * u * e * w * g * (A - e * u * e * w * g - e * v * e) := by
          rw [heX, hkeyzero, sub_zero]
      _ = (e - e * u * e * w * g) * (A - e * u * e * w * g - e * v * e) := by noncomm_ring
      _ = (e - e * u * e * w * g) * (s * A) := by rw [hsA]
      _ = (e - e * u * e * w * g) * s * A := by noncomm_ring
  have hle : ∀ x : R, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hre : ∀ x : R, x * e * e = x * e := fun x => by rw [mul_assoc, hee]
  refine ⟨e * u * e * w * g, e * v * e, e * vi * e, s, hepsidem, ?_, hepse, ?_, hre _, ?_,
    hre _, hVV, hVV', hfin⟩
  · calc e * (e * u * e * w * g) = e * (e * (u * e * w * g)) := by noncomm_ring
      _ = e * u * e * w * g := by rw [hle]; noncomm_ring
  · calc e * (e * v * e) = e * (e * (v * e)) := by noncomm_ring
      _ = e * v * e := by rw [hle]; noncomm_ring
  · calc e * (e * vi * e) = e * (e * (vi * e)) := by noncomm_ring
      _ = e * vi * e := by rw [hle]; noncomm_ring

/-- **Šter, Lemma 2.6** (*Weakly clean rings*, J. Algebra 401 (2014)): let `f` be an idempotent
with `1 - f = t a ∈ Ra`, and suppose `f a f` is weakly clean in the corner `fRf`, i.e.
`f a f - g - u = (f - g) x (f a f)` with `g` an idempotent with `g f = g` and `u` a unit of `fRf`
(inverse `ui`).  Then `a` is weakly clean in `R`, with idempotent `g` and unit
`α = e + u + f a e` (`e = 1 - f`), which is `(1 + f a e)(e + u)`. -/
theorem weaklyClean_of_corner_elem {a t f g u ui x : R} (hf : IsIdempotentElem f)
    (ht : 1 - f = t * a) (hg : g * g = g) (hgf : g * f = g)
    (hfu : f * u = u) (huf : u * f = u) (hfui : f * ui = ui) (huif : ui * f = ui)
    (huui : u * ui = f) (huiu : ui * u = f)
    (heq : f * a * f - g - u = (f - g) * x * (f * a * f)) : WeaklyClean a := by
  have hff : f * f = f := hf.eq
  set e : R := 1 - f with he_def
  have hef : e * f = 0 := by rw [he_def, sub_mul, one_mul, hff, sub_self]
  have hfe : f * e = 0 := by rw [he_def, mul_sub, mul_one, hff, sub_self]
  have hee : e * e = e := hf.one_sub.eq
  have heu : e * u = 0 := by rw [← hfu, ← mul_assoc, hef, zero_mul]
  have heui : e * ui = 0 := by rw [← hfui, ← mul_assoc, hef, zero_mul]
  have hue : u * e = 0 := by rw [← huf, mul_assoc, hfe, mul_zero]
  have huie : ui * e = 0 := by rw [← huif, mul_assoc, hfe, mul_zero]
  have hge : g * e = 0 := by rw [← hgf, mul_assoc, hfe, mul_zero]
  -- `α = e + u + f a e` is a unit
  have hsq : f * a * e * (f * a * e) = 0 := by
    calc f * a * e * (f * a * e) = f * a * (e * f) * a * e := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hu1 : IsUnit (1 + f * a * e) := by
    have h1 : (1 + f * a * e) * (1 - f * a * e) = 1 := by
      calc (1 + f * a * e) * (1 - f * a * e) = 1 - f * a * e * (f * a * e) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
    have h2 : (1 - f * a * e) * (1 + f * a * e) = 1 := by
      calc (1 - f * a * e) * (1 + f * a * e) = 1 - f * a * e * (f * a * e) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  have hu2 : IsUnit (e + u) := by
    have h1 : (e + u) * (e + ui) = 1 := by
      calc (e + u) * (e + ui) = e * e + e * ui + u * e + u * ui := by noncomm_ring
        _ = 1 := by rw [hee, heui, hue, huui, he_def]; abel
    have h2 : (e + ui) * (e + u) = 1 := by
      calc (e + ui) * (e + u) = e * e + e * u + ui * e + ui * u := by noncomm_ring
        _ = 1 := by rw [hee, heu, huie, huiu, he_def]; abel
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  have hα : (1 + f * a * e) * (e + u) = e + u + f * a * e := by
    calc (1 + f * a * e) * (e + u) = e + u + f * a * (e * e) + f * a * (e * u) := by noncomm_ring
      _ = e + u + f * a * e := by rw [hee, heu]; noncomm_ring
  have hunit : IsUnit (e + u + f * a * e) := hα ▸ hu1.mul hu2
  -- `g a f = g + g u`
  have hgfaf : g * (f * a * f) = g + g * u := by
    have h0 : g * ((f - g) * x * (f * a * f)) = 0 := by
      calc g * ((f - g) * x * (f * a * f)) = (g * f - g * g) * x * (f * a * f) := by noncomm_ring
        _ = 0 := by rw [hgf, hg, sub_self]; noncomm_ring
    have h1 : g * (f * a * f) = g * (f * a * f - g - u) + g * g + g * u := by noncomm_ring
    rw [h1, heq, h0, hg, zero_add]
  -- `g α = g a - g`
  have hgα : g * (e + u + f * a * e) = g * a - g := by
    have h1 : g * (f * a * f) = g * a * f := by rw [← mul_assoc, ← mul_assoc, hgf]
    have h2 : g * (e + u + f * a * e) = g * e + g * u + g * f * a * e := by noncomm_ring
    have h3 : g * a * e = g * a - g * a * f := by rw [he_def]; noncomm_ring
    rw [h2, hge, hgf, zero_add, h3, ← h1, hgfaf]; abel
  have hgz : g * (a - g - (e + u + f * a * e)) = 0 := by
    have h1 : g * (a - g - (e + u + f * a * e)) = g * a - g * g - g * (e + u + f * a * e) := by
      noncomm_ring
    rw [h1, hgα, hg]; abel
  -- `g + α ∈ Ra`
  have hfaf : f * a * f = f * (1 - a * t) * a := by
    calc f * a * f = f * a * (1 - e) := by rw [he_def, sub_sub_cancel]
      _ = f * a - f * a * e := by noncomm_ring
      _ = f * a - f * a * (t * a) := by rw [ht]
      _ = f * (1 - a * t) * a := by noncomm_ring
  set m : R := (1 - (f - g) * x) * (f * (1 - a * t)) + t + f * a * t with hm
  have hgu : g + u = (1 - (f - g) * x) * (f * a * f) := by
    have : g + u = f * a * f - (f - g) * x * (f * a * f) := by rw [← heq]; abel
    rw [this]; noncomm_ring
  have hgα' : g + (e + u + f * a * e) = m * a := by
    have h1 : g + (e + u + f * a * e) = (g + u) + e + f * a * e := by abel
    rw [h1, hgu, hfaf, ht, hm]; noncomm_ring
  refine ⟨g, e + u + f * a * e, 1 - m, hg, hunit, ?_⟩
  have h1 : a - g - (e + u + f * a * e) = (1 - m) * a := by
    have : a - g - (e + u + f * a * e) = a - (g + (e + u + f * a * e)) := by abel
    rw [this, hgα']; noncomm_ring
  calc a - g - (e + u + f * a * e)
      = (a - g - (e + u + f * a * e)) - g * (a - g - (e + u + f * a * e)) := by
        rw [hgz, sub_zero]
    _ = (1 - g) * (a - g - (e + u + f * a * e)) := by noncomm_ring
    _ = (1 - g) * (1 - m) * a := by rw [h1]; noncomm_ring

end P53

end DartLean
