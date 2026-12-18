module

public import DartLean.Slop.FPF.FPFHullDimension
public import DartLean.Slop.RingProperties.P_29.Def
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Left FPF rings with simple top have finite left uniform dimension

Let `R` be left FPF with `R / J(R)` simple. If `I₀, I₁` are disjoint nonzero two-sided
ideals, the FPF separator `c` (`x c = x` on `I₀`, `x c = 0` on `I₁`) gives
`1 - c ∈ r(I₀)` and `c ∈ r(I₁)`. For a nonzero two-sided ideal `K`, the right annihilator
`r(K)` is a two-sided ideal contained in `J(R)` (otherwise its image in the simple ring
`R / J(R)` is everything, so `r(K)` contains a unit and `K = 0`). Hence
`1 = (1 - c) + c ∈ J(R)`, which is absurd. So no independent family of nonzero two-sided
ideals exists, and `FPFHullDimension.P_85_left_of_no_indep_bilateral` applies.

No published source is known; the proof is this project's own.
-/

namespace DartLean

namespace T_102243

variable {R : Type*} [Ring R]

/-- If `R / J(R)` is simple, the right annihilator of a nonzero two-sided ideal lies in `J(R)`. -/
theorem rAnn_le_jacobson (h : IsSimpleRing (R ⧸ Ring.jacobson R)) {K : Ideal R}
    (hK : FPFSocle.RightClosed K) (h0 : K ≠ ⊥) {y : R} (hy : ∀ z ∈ K, z * y = 0) :
    y ∈ Ring.jacobson R := by
  classical
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let T : TwoSidedIdeal (R ⧸ Ring.jacobson R) :=
    TwoSidedIdeal.mk' {q | ∃ y : R, (∀ z ∈ K, z * y = 0) ∧ π y = q}
      ⟨0, fun z _ => mul_zero z, map_zero _⟩
      (by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, fun z hz => by rw [mul_add, ha z hz, hb z hz, add_zero], map_add _ _ _⟩)
      (by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨-a, fun z hz => by rw [mul_neg, ha z hz, neg_zero], map_neg _ _⟩)
      (by
        rintro r _ ⟨a, ha, rfl⟩
        obtain ⟨s, rfl⟩ := hπ r
        refine ⟨s * a, fun z hz => ?_, map_mul _ _ _⟩
        rw [← mul_assoc]
        exact ha _ (hK z hz s))
      (by
        rintro _ r ⟨a, ha, rfl⟩
        obtain ⟨s, rfl⟩ := hπ r
        exact ⟨a * s, fun z hz => by rw [← mul_assoc, ha z hz, zero_mul], map_mul _ _ _⟩)
  have hmem : ∀ q, q ∈ T ↔ ∃ y : R, (∀ z ∈ K, z * y = 0) ∧ π y = q := fun q => by
    simp [T, TwoSidedIdeal.mem_mk']
  rcases IsSimpleRing.simple.eq_bot_or_eq_top T with hT | hT
  · have : π y ∈ T := (hmem _).2 ⟨y, hy, rfl⟩
    rw [hT, TwoSidedIdeal.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · exfalso
    have h1 : (1 : R ⧸ Ring.jacobson R) ∈ T := by rw [hT]; exact trivial
    obtain ⟨u, hu, hu1⟩ := (hmem _).1 h1
    have hj : u - 1 ∈ Ring.jacobson R :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hu1, map_one, sub_self])
    have hvu : IsUnit u := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem hj) (-1)
    obtain ⟨v, hv⟩ := hvu
    apply h0
    rw [eq_bot_iff]
    intro z hz
    have := hu z hz
    have hz0 : z = 0 := by
      calc z = z * u * ↑(v⁻¹) := by rw [← hv]; simp
        _ = 0 := by rw [this, zero_mul]
    simp [hz0]

end T_102243

@[dart_ring_theorem]
theorem T_102243 {R : Type*} [Ring R] : P_79.left R ∧ P_29 R → P_85.left R := by
  rintro ⟨h79, h29⟩
  refine FPFHullDimension.P_85_left_of_no_indep_bilateral h79 fun I hI h0 hind => ?_
  have hdisj : Disjoint (I 0) (I 1) := hind.pairwiseDisjoint (by simp)
  obtain ⟨c, hc0, hc1⟩ := FPFBilateralDimension.exists_separator h79 (hI 0) (hI 1) hdisj
  have hJ : (1 : R) ∈ Ring.jacobson R := by
    have a : (1 - c) ∈ Ring.jacobson R :=
      T_102243.rAnn_le_jacobson h29 (hI 0) (h0 0) fun z hz => by rw [mul_sub, mul_one, hc0 z hz, sub_self]
    have b : c ∈ Ring.jacobson R := T_102243.rAnn_le_jacobson h29 (hI 1) (h0 1) hc1
    simpa using add_mem a b
  have htop : Ring.jacobson R = ⊤ := (Ideal.eq_top_iff_one _).2 hJ
  have h29' : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hsub : Subsingleton (R ⧸ Ring.jacobson R) := by
    rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
  exact bot_ne_top (α := TwoSidedIdeal (R ⧸ Ring.jacobson R))
    (TwoSidedIdeal.ext fun x => by rw [Subsingleton.elim x 0]; simp)

end DartLean
