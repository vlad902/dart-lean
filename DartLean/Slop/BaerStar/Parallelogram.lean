module

public import DartLean.Slop.BaerStar.Basic

@[expose] public section

/-! # The parallelogram law from square roots (Berberian §12: 12.4, 12.12–12.13, S. Maeda)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), **§10 (SR), p. 50**,
**12.1–12.4, pp. 54–55**, **12.10–12.13, pp. 55–57** (S. Maeda, 1955).

* `SRAxiom A` — Berberian's **(SR)** (§10, p. 50), literally: every `x` has `r ∈ {x*x}''` with
  `r* = r`, `r² = x* x`.
* `AxiomH A` — **axiom H** for \*-equivalence in Berberian's equivalent form **12.4 (b)**:
  `LP(e f) ~ RP(e f)` for all projections `e, f`.  (By 1.15, `LP(e(1-f)) = e - e ∩ f` and
  `RP(e(1-f)) = e ∪ f - f`, so this is the parallelogram law `e ∪ f - f ~ e - e ∩ f` of 12.1;
  12.4 (a) ⇔ (b).)
* `exists_symmetry_of_srAxiom` — **12.12** (SR ⇒ (ES)): for projections `e, f` there is a
  symmetry `s` (`s* = s`, `s² = 1`) with `s (e f) s = f e`.
* `axiomH_of_exists_symmetry` / `axiomH_of_srAxiom` — **12.13 (Maeda)**: (ES) ⇒ axiom H, hence
  (SR) ⇒ axiom H for `~*`.
-/

namespace DartLean

namespace BaerStar

variable {A : Type*} [Ring A] [StarRing A]

/-- Berberian's **square-root axiom (SR)** (§10, p. 50): for every `x` there is a self-adjoint
`r` in the bicommutant `{x* x}''` with `r² = x* x`. -/
def SRAxiom (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x : A, ∃ r : A, star r = r ∧ r * r = star x * x ∧ ∀ b : A, Commute b (star x * x) → Commute b r

/-- **Axiom H** (parallelogram law) for \*-equivalence, in the form **12.4 (b)**:
`LP(e f) ~ RP(e f)` for all projections `e, f`. -/
def AxiomH (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ e f : A, IsStarProjection e → IsStarProjection f → ∀ p q : A, IsLP (e * f) p →
    IsRP (e * f) q → SEquiv p q

/-- **Berberian 12.12** (S. Maeda, Th. 1): (SR) gives, for any projections `e, f`, a symmetry
`s` with `s (e f) s = f e`.  With `x = e + f - 1`, `r² = x²`, `g = RP(r + x)`, `s = 1 - 2g`. -/
theorem exists_symmetry_of_srAxiom (hB : IsBaerStarRing A) (hSR : SRAxiom A) {e f : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    ∃ s : A, star s = s ∧ s * s = 1 ∧ s * (e * f) * s = f * e := by
  have ee := proj_mul_self he
  have ff := proj_mul_self hf
  have ff' : ∀ y, f * (f * y) = f * y := fun y => by rw [← mul_assoc, ff]
  obtain ⟨x, hx⟩ : ∃ x : A, x = e + f - 1 := ⟨_, rfl⟩
  have hxs : star x = x := by rw [hx, star_sub, star_add, proj_star he, proj_star hf, star_one]
  obtain ⟨r, hrs, hrr, hrc⟩ := hSR x
  rw [hxs] at hrr hrc
  -- `f` commutes with `x²` (so with `r`)
  have hxx : x * x = e * f + f * e - e - f + 1 := by
    rw [hx]; simp only [sub_mul, mul_sub, add_mul, mul_add, ee, ff, one_mul, mul_one]; abel
  have hfc : Commute f (x * x) := by
    change f * (x * x) = x * x * f
    rw [hxx]; simp only [sub_mul, mul_sub, add_mul, mul_add, ff, ff', one_mul, mul_one, mul_assoc]
    abel
  have hrf : Commute f r := hrc f hfc
  have hxr : Commute x r := hrc x ((Commute.refl x).mul_right (Commute.refl x))
  obtain ⟨g, hg, hg1, hg2⟩ := hB.exists_isRP (r + x)
  have gg := proj_mul_self hg
  -- `(r + x)(r - x) = 0`, so `g r = g x`, and `r g = x g`
  have hgr : g * r = g * x := by
    have := hg2 (r - x) (by
      rw [add_mul, mul_sub, mul_sub, hrr, ← hxr.eq]; abel)
    rw [mul_sub, sub_eq_zero] at this; exact this
  have hrg : r * g = x * g := by
    simpa [star_mul, proj_star hg, hrs, hxs] using congrArg star hgr
  have h2 : r + x = 2 * (r * g) := by rw [← hg1, add_mul, ← hrg, two_mul]
  set s : A := 1 - 2 * g with hs
  have hss : star s = s := by
    rw [hs, star_sub, star_one, star_mul, proj_star hg, star_ofNat]; simp [two_mul, mul_two]
  have hs2 : s * s = 1 := by
    rw [hs]; simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, gg, one_mul, mul_one]; abel
  have hrs' : r * s = -x := by
    rw [hs, mul_sub, mul_one]
    have : r * (2 * g) = 2 * (r * g) := by simp only [two_mul, mul_add]
    rw [this, ← h2]; abel
  have hsr : s * r = -x := by
    simpa [star_mul, hss, hrs, hxs] using congrArg star hrs'
  have hsx : s * x = -r := by
    have : s * (s * r) = r := by rw [← mul_assoc, hs2, one_mul]
    rw [hsr, mul_neg] at this
    rw [← this, neg_neg]
  refine ⟨s, hss, hs2, ?_⟩
  have hexf : e * f = x * f := by rw [hx]; simp only [sub_mul, add_mul, ff, one_mul]; abel
  calc s * (e * f) * s = s * x * f * s := by rw [hexf]; simp only [mul_assoc]
    _ = -(f * (r * s)) := by rw [hsx, neg_mul, neg_mul, ← hrf.eq]; simp only [mul_assoc]
    _ = f * x := by rw [hrs', mul_neg, neg_neg]
    _ = f * e := by rw [hx]; simp only [mul_sub, mul_add, ff, mul_one]; abel

/-- **Berberian 12.13 (iii)** (S. Maeda, Th. 2): if a symmetry exchanges `e f` and `f e` for all
projections, then axiom H holds for `~*`: `RP(e f) = s LP(e f) s`, implemented by `LP(e f) s`. -/
theorem axiomH_of_exists_symmetry
    (hES : ∀ e f : A, IsStarProjection e → IsStarProjection f →
      ∃ s : A, star s = s ∧ s * s = 1 ∧ s * (e * f) * s = f * e) : AxiomH A := by
  intro e f he hf p q hp hq
  obtain ⟨s, hss, hs2, hsef⟩ := hES e f he hf
  have hpp := hp.1
  have hef : e * f = s * (f * e) * s := by
    rw [← hsef]; simp only [← mul_assoc, hs2, one_mul]; rw [mul_assoc, hs2, mul_one]
  -- `s p s` is a right projection of `e f`
  have hsps : IsRP (e * f) (s * p * s) := by
    refine ⟨⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
    · change s * p * s * (s * p * s) = s * p * s
      calc s * p * s * (s * p * s) = s * (p * (s * s) * p) * s := by simp only [mul_assoc]
        _ = s * p * s := by rw [hs2, mul_one, proj_mul_self hpp]
    · change star (s * p * s) = s * p * s
      rw [star_mul, star_mul, hss, proj_star hpp, mul_assoc]
    · -- `(f e) p = f e` since `p (e f) = e f`
      have hfep : f * e * p = f * e := by
        have := congrArg star hp.mul_eq
        simpa [star_mul, proj_star he, proj_star hf, proj_star hpp, mul_assoc] using this
      calc e * f * (s * p * s) = s * (f * e * p) * s := by
            rw [hef]; simp only [mul_assoc]; rw [← mul_assoc s s, hs2, one_mul]
        _ = e * f := by rw [hfep, hef]
    · have h1 : f * e * (s * y) = 0 := by
        have : s * (f * e * (s * y)) = 0 := by
          rw [← hy, hef]; simp only [mul_assoc]
        have := congrArg (s * ·) this
        simpa [← mul_assoc, hs2] using this
      have h2 : p * (s * y) = 0 := hp.2.2 _ (by
        simpa [star_mul, proj_star he, proj_star hf] using h1)
      rw [mul_assoc, mul_assoc, h2, mul_zero]
  rw [hq.unique hsps]
  refine ⟨p * s, ?_, ?_⟩
  · rw [star_mul, hss, proj_star hpp, mul_assoc, ← mul_assoc s s, hs2, one_mul,
      proj_mul_self hpp]
  · rw [star_mul, hss, proj_star hpp, mul_assoc, ← mul_assoc p p, proj_mul_self hpp,
      ← mul_assoc]

/-- **Berberian 12.13 (S. Maeda)**: in a Baer \*-ring, (SR) implies axiom H for
\*-equivalence. -/
theorem axiomH_of_srAxiom (hB : IsBaerStarRing A) (hSR : SRAxiom A) : AxiomH A :=
  axiomH_of_exists_symmetry fun _ _ he hf => exists_symmetry_of_srAxiom hB hSR he hf

end BaerStar

end DartLean
