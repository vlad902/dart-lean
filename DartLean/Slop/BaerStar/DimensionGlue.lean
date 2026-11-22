module

public import DartLean.Slop.BaerStar.Dimension
public import DartLean.Slop.BaerStar.LPRP

@[expose] public section

/-! # Discharging `DimensionAxioms` from the Baer \*-ring axioms

Glue between `DartLean.Slop.BaerStar.Dimension` (Berberian §19, hypotheses bundled as
`DimensionAxioms`) and the Stage-E steps 1–4 development (`Parallelogram`, `Comparability`,
`LPRP`).  From a Baer \*-ring with

* axiom H (`AxiomH`, Berberian 12.4 (b): `LP(ef) ~* RP(ef)`; from SR by `axiomH_of_srAxiom`),
* no abelian projections (`NoAbelianProj`, "continuous" = type II when finite),
* every projection finite, and
* only the central projections `0, 1` (a factor),

all fields of `DimensionAxioms` follow:
`comparable` by GC (`hasGC_of_axiomH`, Berberian 13.9–13.10) in a factor (`comparable_of_hasGC`),
`halving` by `exists_halving` (17.4), `addable` by `sequiv_of_isPSup_of_hasGC` (18.7), and
`parallelogram` from H: with `x = (1 - f) e`, `p = LP x ~ RP x ≤ e`, and `e ∨ f - f ≤ p` because
`f + p` is a projection majorizing `e` and `f` (`p ≤ 1 - f`, `p e = e - f e`).
-/

namespace DartLean

namespace BaerStar

variable {A : Type*} [Ring A] [StarRing A]

/-- The consequence `(e ∨ f) - f ≾ e` of axiom H (Berberian 12.4, 12.13). -/
theorem sle_sup_sub_of_axiomH (hB : IsBaerStarRing A) (hH : AxiomH A) {e f u : A}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hu : IsPSup {e, f} u) :
    SLE (u - f) e := by
  set x := (1 - f) * e with hx
  obtain ⟨p, hp⟩ := hB.exists_isLP x
  obtain ⟨q, hq⟩ := hB.exists_isRP x
  have hpq : SEquiv p q := hH (1 - f) e hf.one_sub he p q hp hq
  have hqe : q ≤ₚ e := hq.le_of_mul_eq he (by rw [hx, mul_assoc, proj_mul_self he])
  have hpf : p ≤ₚ 1 - f := hp.le_of_mul_eq hf.one_sub (by
    rw [hx, ← mul_assoc, proj_mul_self hf.one_sub])
  have hpf0 : p * f = 0 := by
    have := (ple_iff_mul_left hp.1 hf.one_sub).1 hpf
    rw [mul_sub, mul_one] at this
    exact sub_eq_self.1 this
  have hfp0 : f * p = 0 := (mul_eq_zero_comm hp.1 hf).1 hpf0
  have hpe : p * e = e - f * e := by
    have := hp.mul_eq
    rw [hx, ← mul_assoc, mul_sub, mul_one, hpf0, sub_zero] at this
    rw [this, sub_mul, one_mul]
  have hg : IsStarProjection (f + p) := hf.add hp.1 hfp0
  have hug : u ≤ₚ f + p := hu.2.2 _ hg (by
    rintro r (rfl | rfl)
    · change (f + p) * r = r
      rw [add_mul, hpe]; abel
    · exact ple_add_left hf hp.1 hfp0)
  have hfu : f ≤ₚ u := hu.2.1 f (Set.mem_insert_of_mem _ rfl)
  have hup : u - f ≤ₚ p := by
    change p * (u - f) = u - f
    have h1 : (f + p) * u = u := hug
    have h2 : f * u = f := PLE.mul_left hf hu.1 hfu
    rw [add_mul, h2] at h1
    have h3 : p * u = u - f := by rw [eq_sub_iff_add_eq, add_comm]; exact h1
    rw [mul_sub, hpf0, sub_zero, h3]
  exact SLE.trans hB (isStarProjection_sub hf hu.1 hfu)
    (SLE.of_ple (isStarProjection_sub hf hu.1 hfu) hup)
    (SLE.trans_ple hB hp.1 (hq.1) (SLE.of_sequiv hq.1 hpq) hqe)

/-- **`DimensionAxioms` from the Baer \*-ring axioms** (factor case): Baer, axiom H, no abelian
projections, every projection finite, and `0, 1` the only central projections. -/
theorem DimensionAxioms.of_axiomH (hB : IsBaerStarRing A) (hH : AxiomH A)
    (hC : NoAbelianProj A)
    (hfin : ∀ e f : A, IsStarProjection e → IsStarProjection f → f ≤ₚ e → SEquiv f e → f = e)
    (hF : ∀ u : A, IsStarProjection u → IsCentral u → u = 0 ∨ u = 1) : DimensionAxioms A where
  baer := hB
  finite := hfin
  comparable := comparable_of_hasGC (hasGC_of_axiomH hB hH) hF
  halving e he := by
    obtain ⟨e₁, e₂, h₁, h₂, h12, hsum, heq⟩ := exists_halving hB (axiomE_of_axiomH hB hH) hC he
    refine ⟨e₁, h₁, hsum ▸ ple_add_left h₁ h₂ h12, ?_⟩
    rw [← hsum, add_sub_cancel_left]
    exact heq
  addable e f E F he hf heo hfo hef hE hF' :=
    sequiv_of_isPSup_of_hasGC hB (hasGC_of_axiomH hB hH) (axiomE_of_axiomH hB hH) hC he hf heo hfo
      hef hE hF'
  parallelogram _ _ _ he hf hu := sle_sup_sub_of_axiomH hB hH he hf hu

end BaerStar

end DartLean
