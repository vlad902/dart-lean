module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_135.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_135.Dimension

@[expose] public section

/-! # `R_135`: ring-property facts

Proofs of `P_m` facts about `R_135` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000135`.** -/
@[dart_ring_property]
theorem P_1_R_135 (prm : R_135.Param) : P_1 (R_135 prm) := by
  dsimp [P_1]
  infer_instance

end

section

universe u

namespace R_135

variable (prm : R_135.Param.{u})

/-- An element `c + r` of `A = k + rad(B)` with `c ≠ 0` is a unit of `A`: it lies in neither
maximal ideal of `B`, and its inverse in `B` is `c⁻¹ − c⁻¹·v·r ∈ k + rad(B)`. -/
theorem isUnit_of_ne_zero {a : A_135 prm} {c : R_135k prm} (hc : c ≠ 0) {r : B_135 prm}
    (hr : r ∈ Ring.jacobson (B_135 prm)) (hcr : (a : B_135 prm) = kToB_135 prm c + r) :
    IsUnit a := by
  rw [jacobson_eq] at hr
  have hcu : IsUnit (kToB_135 prm c) := (IsUnit.mk0 c hc).map (kToB_135 prm)
  have hu : IsUnit (kToB_135 prm c + r) := by
    by_contra hnu
    obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
    have hcM : ∀ I : Ideal (B_135 prm), I ≠ ⊤ → r ∈ I → kToB_135 prm c + r ∈ I → False :=
      fun I hI hrI hI' => hI (Ideal.eq_top_of_isUnit_mem _ (by simpa using I.sub_mem hI' hrI) hcu)
    rcases isMaximal_eq prm M with rfl | rfl
    · exact hcM _ hM.ne_top hr.1 hmem
    · exact hcM _ hM.ne_top hr.2 hmem
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hvA : v ∈ A_135 prm := by
    refine ⟨c⁻¹, v - kToB_135 prm c⁻¹, ?_, by ring⟩
    have hrw : v - kToB_135 prm c⁻¹ = -(kToB_135 prm c⁻¹ * v) * r := by
      have hcc : kToB_135 prm c⁻¹ * kToB_135 prm c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      linear_combination kToB_135 prm c⁻¹ * hv - v * hcc
    rw [hrw, jacobson_eq]
    exact ⟨(mB prm).mul_mem_left _ hr.1, (nB prm).mul_mem_left _ hr.2⟩
  have hav : a * ⟨v, hvA⟩ = 1 := Subtype.ext (by
    change (a : B_135 prm) * v = 1
    rw [hcr]; exact hv)
  exact ⟨⟨a, ⟨v, hvA⟩, hav, (mul_comm _ _).trans hav⟩, rfl⟩

/-- **`A = k + rad(B)` is local**, with maximal ideal `rad(B)`. -/
theorem isLocalRing_A : IsLocalRing (A_135 prm) where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    obtain ⟨c, r, hr, hcr⟩ := a.property
    obtain ⟨c', r', hr', hcr'⟩ := b.property
    by_cases hc : c = 0
    · by_cases hc' : c' = 0
      · exfalso
        have h1 : (a : B_135 prm) + b = 1 := congrArg Subtype.val hab
        rw [hcr, hcr', hc, hc', map_zero, zero_add, zero_add] at h1
        rw [jacobson_eq] at hr hr'
        have h2 : r + r' ∈ mB prm := (mB prm).add_mem hr.1 hr'.1
        rw [h1] at h2
        exact (mB_isPrime prm).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
      · exact Or.inr (isUnit_of_ne_zero prm hc' hr' hcr')
    · exact Or.inl (isUnit_of_ne_zero prm hc hr hcr)

end R_135

/-- **`PROP_000023` (local) holds for `RING_000135`**: `A = k + rad(B)` is local, since
`c + r` with `c ∈ kˣ`, `r ∈ rad(B)` is invertible in `B` with inverse again in `k + rad(B)`
(`R_135.isUnit_of_ne_zero`), while the elements of `rad(B)` sum to non-units. -/
@[dart_ring_property]
theorem P_23_R_135 (prm : R_135.Param.{u}) : P_23 (R_135 prm) := by
  dsimp [P_23]
  exact R_135.isLocalRing_A prm

end

end DartLean
