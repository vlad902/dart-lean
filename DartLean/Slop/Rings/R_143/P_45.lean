module

public import DartLean.Slop.Rings.R_142.P_13
public import DartLean.Slop.Rings.R_143.Radical
public import DartLean.Slop.Regular.ArtinianStronglyPiRegular
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

/-! # `RING_000143` is strongly π-regular (`PROP_000045`)

* `R_142Local.stronglyPiRegular`: every `x ∈ R_142 = R_93 ⊗ R_93` lies in the image of
  `φ ⊗ φ` for a `ℚ`-algebra map `φ : Mₙ(ℚ) × ℚ → R_93` (`R_93.exists_algHom`, the local
  matricial structure behind `P_13_R_142`), whose domain is finite-dimensional, hence Artinian, so
  strongly π-regular; the witness maps forward.  (This is `P_45 R_142`; it is stated under a
  helper name here since `P_45_R_142` is a separate cell.)
* `R_143 → A × ℚ` has square-zero kernel and `A × ℚ` is strongly π-regular, so `R_143` is
  (`MarkovMaxPICore.P_45_of_lift`). -/

namespace R_142Local

/-- Every element of `R_142` is strongly π-regular. -/
theorem stronglyPiRegular (x : R_142) :
    ∃ (n : ℕ) (y : R_142), 0 < n ∧ x ^ n = x ^ (n + 1) * y := by
  obtain ⟨s, hs⟩ := exists_finset x
  obtain ⟨n, φ, hφ⟩ := R_93.exists_algHom s
  obtain ⟨b, rfl⟩ := hs _ φ hφ
  obtain ⟨m, y, hm, hy⟩ := isStronglyPiRegular_of_isArtinian ℚ b
  refine ⟨m, Algebra.TensorProduct.map φ φ y, hm, ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← map_pow, ← map_pow, ← map_mul, hy]

end R_142Local

namespace R_143

/-- The diagonal `A × ℚ` is strongly π-regular. -/
theorem stronglyPiRegular_diag (p : R_142 × ℚ) :
    ∃ (n : ℕ) (y : R_142 × ℚ), 0 < n ∧ p ^ n = p ^ (n + 1) * y := by
  obtain ⟨n, y, hn, hy⟩ := R_142Local.stronglyPiRegular p.1
  refine ⟨n, (y, p.2⁻¹), hn, Prod.ext hy ?_⟩
  change p.2 ^ n = p.2 ^ (n + 1) * p.2⁻¹
  by_cases h : p.2 = 0
  · rw [h, zero_pow hn.ne', zero_pow (Nat.succ_ne_zero n), zero_mul]
  · rw [pow_succ, mul_assoc, mul_inv_cancel₀ h, mul_one]

end R_143

/-- **`PROP_000045` (strongly π-regular) for `RING_000143`.** -/
@[dart_ring_property]
theorem P_45_R_143 : P_45 (R_143 prm) := by
  refine MarkovMaxPICore.P_45_of_lift (TwoSidedIdeal.ker (R_143.diagProj prm)) 2 ?_ ?_
  · intro l hl hlen
    match l, hl, hlen with
    | [x, y], hl, _ =>
      have hx : x.fst = 0 := (TwoSidedIdeal.mem_ker _).mp (hl x (by simp))
      have hy : y.fst = 0 := (TwoSidedIdeal.mem_ker _).mp (hl y (by simp))
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact R_143.mul_eq_zero_of_fst_eq_zero prm hx hy
  · intro a
    obtain ⟨n, y, hn, hy⟩ := R_143.stronglyPiRegular_diag a.fst
    refine ⟨n, R_143.diag prm y, hn, (TwoSidedIdeal.mem_ker _).mpr ?_⟩
    rw [map_sub, map_mul, map_pow, map_pow, R_143.diagProj_diag prm, R_143.diagProj_apply prm, ← hy,
      sub_self]

end DartLean
