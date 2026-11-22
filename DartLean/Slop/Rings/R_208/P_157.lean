module

public import DartLean.Slop.Rings.R_208.Components
public import DartLean.Slop.Rings.R_208.Properties
public import DartLean.Slop.RingProperties.P_157.Meta

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000208` is a UGP ring (`PROP_000157`)

Each factor `Rₙ = ℚ[x, y₁, …, yₙ]/(xy₁, …, xyₙ)` is UGP: `Rₙ` is reduced with the two components
`ℚ[x]` and `ℚ[y₁, …, yₙ]`, both domains whose units are the nonzero scalars.  If `a = rb`, `b = sa`
and `c = r(0)`, then on each component either `b` vanishes or `r` is the constant `c`, so `a - c·b =
(r - c)b` vanishes on both components, hence is `0`; if `c = 0` then `b` vanishes on both
components, so `a = b = 0`.  Products of UGP rings are UGP (`MP_6_P_157`). -/

namespace R_208

variable {n : ℕ}

theorem isUnit_of_domain {D : Type*} [CommRing D] [IsDomain D] {a b r s : D}
    (hr : a = r * b) (hs : b = s * a) (hb : b ≠ 0) : IsUnit r := by
  have h : (s * r - 1) * b = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← hr, ← hs, sub_self]
  exact IsUnit.of_mul_eq_one_right s (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb))

theorem phiB_eq_of {a b r s : Factor208 n} (hr : a = r * b) (hs : b = s * a)
    (hb : phiB n b ≠ 0) : phiB n r = Polynomial.C (ev0 n r) := by
  have hu := isUnit_of_domain (congrArg (phiB n) hr |>.trans (map_mul _ _ _))
    (congrArg (phiB n) hs |>.trans (map_mul _ _ _)) hb
  obtain ⟨k, -, hk⟩ := Polynomial.isUnit_iff.mp hu
  have : ev0 n r = k := by
    change Polynomial.eval 0 (phiB n r) = k
    rw [← hk, Polynomial.eval_C]
  rw [this, hk]

theorem phiA_eq_of {a b r s : Factor208 n} (hr : a = r * b) (hs : b = s * a)
    (hb : phiA n b ≠ 0) : phiA n r = MvPolynomial.C (ev0 n r) := by
  have hu := isUnit_of_domain (congrArg (phiA n) hr |>.trans (map_mul _ _ _))
    (congrArg (phiA n) hs |>.trans (map_mul _ _ _)) hb
  obtain ⟨k, -, hk⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have : ev0 n r = k := by
    rw [← constantCoeff_phiA, hk, MvPolynomial.constantCoeff_C]
  rw [this, hk]

theorem ugp (a b : Factor208 n)
    (hab : {x : Factor208 n | ∃ r, x = r * a} = {x : Factor208 n | ∃ r, x = r * b}) :
    ∃ u : Factor208 n, IsUnit u ∧ a = u * b := by
  obtain ⟨r, hr⟩ : ∃ r, a = r * b := by
    have : a ∈ {x : Factor208 n | ∃ r, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this; exact this
  obtain ⟨s, hs⟩ : ∃ s, b = s * a := by
    have : b ∈ {x : Factor208 n | ∃ r, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this; exact this
  by_cases hc : ev0 n r = 0
  · -- `b` vanishes on both components
    have hA : phiA n b = 0 := by
      by_contra h
      have := phiA_eq_of hr hs h
      rw [hc, map_zero] at this
      have hu := isUnit_of_domain (congrArg (phiA n) hr |>.trans (map_mul _ _ _))
        (congrArg (phiA n) hs |>.trans (map_mul _ _ _)) h
      rw [this] at hu; exact not_isUnit_zero hu
    have hB : phiB n b = 0 := by
      by_contra h
      have := phiB_eq_of hr hs h
      rw [hc, map_zero] at this
      have hu := isUnit_of_domain (congrArg (phiB n) hr |>.trans (map_mul _ _ _))
        (congrArg (phiB n) hs |>.trans (map_mul _ _ _)) h
      rw [this] at hu; exact not_isUnit_zero hu
    have hb0 : b = 0 := eq_zero_of_phi hA hB
    exact ⟨1, isUnit_one, by rw [hr, hb0, mul_zero, mul_zero]⟩
  · refine ⟨κ n (ev0 n r), (isUnit_iff_ne_zero.mpr hc).map (κ n), ?_⟩
    rw [← sub_eq_zero]
    have hkey : a - κ n (ev0 n r) * b = (r - κ n (ev0 n r)) * b := by rw [hr]; ring
    rw [hkey]
    refine eq_zero_of_phi ?_ ?_
    · by_cases hb : phiA n b = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul, map_sub, phiA_eq_of hr hs hb, phiA_κ, sub_self, zero_mul]
    · by_cases hb : phiB n b = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul, map_sub, phiB_eq_of hr hs hb, phiB_κ, sub_self, zero_mul]

end R_208

/-- `RING_000208` is a (left) UGP ring. -/
@[dart_ring_property]
theorem P_157_left_R_208 : P_157.left R_208 :=
  MP_6_P_157 (fun n : ℕ => Factor208 (n + 1)) fun _ => R_208.ugp

/-- **`RING_000208` is a UGP ring** on the right; it is commutative. -/
@[dart_ring_property]
theorem P_157_right_R_208 : P_157.right R_208 :=
  RingProperty.right_of_isMulCommutative P_1_R_208 P_157_left_R_208

end DartLean
