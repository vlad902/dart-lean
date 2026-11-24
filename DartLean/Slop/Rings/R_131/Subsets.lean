module

public import DartLean.Slop.Rings.R_131.Def
public import DartLean.Ring

@[expose] public section

/-! # The subsets of `RING_000131`

The units of `R_131 = T S⁻¹` are the fractions `a / s` whose numerator `a` also lies in `S_131`. -/

open MvPolynomial

namespace DartLean

namespace R_131

/-- A fraction `a / s` of `R_131` is a unit iff its numerator lies in `S_131`: if `(a/s)(b/t) = 1`
then `a b = s t ∈ S_131`, and no `xᵢ` divides `a b`, hence none divides `a`. -/
theorem isUnit_mk_iff (a : T131sub) (s : S_131) :
    IsUnit (Localization.mk a s : R_131) ↔ a ∈ S_131 := by
  have hmk : (Localization.mk a s : R_131) =
      IsLocalization.mk' (Localization S_131) a s := congrFun (congrFun Localization.mk_eq_mk' a) s
  rw [hmk]
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq S_131 y
    have h1 : (IsLocalization.mk' (Localization S_131) (a * b) ((s * t : S_131)) :
        Localization S_131) = 1 := by
      rw [IsLocalization.mk'_mul]; exact hy
    rw [eq_comm, IsLocalization.eq_mk'_iff_mul_eq, one_mul] at h1
    have h2 : ((s * t : S_131) : T131sub) = a * b :=
      IsLocalization.injective (Localization S_131) S_131_le_nonZeroDivisors h1
    intro i hdvd
    have hst : ((s * t : S_131) : T131sub) ∈ S_131 := (s * t).property
    rw [h2] at hst
    refine mem_S_131.mp hst i ?_
    push_cast
    exact Dvd.dvd.mul_right hdvd _
  · intro ha
    refine IsUnit.of_mul_eq_one (IsLocalization.mk' (Localization S_131) (s : T131sub) ⟨a, ha⟩) ?_
    rw [← IsLocalization.mk'_mul, eq_comm, IsLocalization.eq_mk'_iff_mul_eq, one_mul]
    congr 1
    exact mul_comm _ _

end R_131

/-- **Units of `R_131`**: the fractions `a / s` with numerator `a` in the denominator monoid. -/
@[dart_ring_fact]
theorem R_131_units_eq :
    units R_131 = Set.range (fun z : S_131 × S_131 =>
      (Localization.mk (z.1 : T131sub) z.2 : R_131)) := by
  ext x
  obtain ⟨a, s, rfl⟩ : ∃ (a : T131sub) (s : S_131), (Localization.mk a s : R_131) = x :=
    Localization.ind (fun y => ⟨y.1, y.2, rfl⟩) x
  constructor
  · intro h
    exact ⟨(⟨a, (R_131.isUnit_mk_iff a s).1 h⟩, s), rfl⟩
  · rintro ⟨⟨⟨a', ha'⟩, s'⟩, h⟩
    exact (R_131.isUnit_mk_iff a s).2 (by
      have := (R_131.isUnit_mk_iff _ s').2 ha'
      simp only at h
      rw [h] at this
      exact (R_131.isUnit_mk_iff a s).1 this)

end DartLean
