module

public import DartLean.Slop.Rings.R_211.Def
public import DartLean.Slop.Rings.R_210.Subsets

@[expose] public section

namespace DartLean

universe u

/-- The units of `R_210[x]` are the nonzero constants of `K`. -/
theorem R_211_mem_units_iff (prm : R_210.Param.{u}) (p : R_211 prm) :
    p ∈ units (R_211 prm) ↔
      ∃ c : prm.K, c ≠ 0 ∧ p = Polynomial.C (R_210.ofT prm (R_210.constT prm c)) := by
  change IsUnit (p : Polynomial (R_210 prm)) ↔ _
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (R_210_mem_units_iff prm r).mp hr
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, (R_210_mem_units_iff prm _).mpr ⟨c, hc, rfl⟩, rfl⟩

/-- `units (R_211 prm)` as a set (`R_211_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_211_units_eq (prm : R_211.Param.{u}) :
    (units (R_211 prm) : Set (R_211 prm)) =
      {p : R_211 prm | ∃ c : prm.K, c ≠ 0 ∧ p = Polynomial.C (R_210.ofT prm (R_210.constT prm c))}
        :=
  Set.ext fun y => R_211_mem_units_iff (p := y)


end DartLean
