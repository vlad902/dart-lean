module

public import DartLean.RingProperty
public import DartLean.Slop.Rings.R_113.P_156
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

/-! # Shared API for `RING_000113` in coordinates

Facts about the coordinate algebra `R_113.Coord ≅ R_113` used by several property files:

* transport of (left/right) ring properties along `coordEquiv`;
* `N = ker Q` satisfies `N · R₊ · R₊ = 0` (`mul_mul_eq_zero`), so `Q x = 1` makes `x` a unit;
* the Jacobson radical is exactly `ker Q` (`coord_mem_jacobson_iff`);
* `b₀ v = f₀(v) b₀` (`gen4_mul_eq`);
* the regular elements are exactly those with `f₀ = 1` (`coord_mem_nonZeroDivisors_iff`). -/

namespace R_113

open Polynomial Coord MulOpposite

/-! ### Transport -/

theorem toPred_of_coord (P : RingProperty.{0}) (h : P.toPred Coord) : P.toPred R_113 :=
  P.well_defined coordEquiv.symm.toRingEquiv h

theorem right_of_coord (P : RingProperty.{0}) (h : P.toPred Coordᵐᵒᵖ) : P.right R_113 :=
  P.well_defined (RingEquiv.op coordEquiv.symm.toRingEquiv) h

theorem coord_of_toPred (P : RingProperty.{0}) (h : P.toPred R_113) : P.toPred Coord :=
  P.well_defined coordEquiv.toRingEquiv h

theorem coord_of_right (P : RingProperty.{0}) (h : P.right R_113) : P.toPred Coordᵐᵒᵖ :=
  P.well_defined (RingEquiv.op coordEquiv.toRingEquiv) h

/-! ### Basic facts -/

theorem f0_eq_zero_of_qq {u : Coord} (h : qq u = 0) : u.f0 = 0 := by
  have := qq_coeff_zero u
  rw [h] at this
  simpa using this.symm

theorem qq_sub (u v : Coord) : qq (u - v) = qq u - qq v := map_sub qqHom u v

theorem qq_gen2 : qq (gen 2) = X := by simp [gen, qq]

theorem gen4_mul_eq (v : Coord) : gen 4 * v = v.f0 • gen 4 := by
  ext : 1 <;> simp [gen, qq, tau, r0, smul_eq_C_mul]

theorem two_eq_zero_coord : (2 : Coord) = 0 := by
  have h : (2 : Coord) = (1 : Coord) + 1 := one_add_one_eq_two.symm
  rw [h]; ext : 1 <;> simp [CharTwo.add_self_eq_zero]

theorem sub_eq_add_coord (u v : Coord) : u - v = u + v := by
  have : -v = v := by
    have h2 : v + v = 0 := by rw [← two_mul, two_eq_zero_coord, zero_mul]
    exact (eq_neg_of_add_eq_zero_left h2).symm
  rw [sub_eq_add_neg, this]

/-- `N · R₊ · R₊ = 0`. -/
theorem mul_mul_eq_zero {u v w : Coord} (hu : qq u = 0) (hv : v.f0 = 0) (hw : w.f0 = 0) :
    u * v * w = 0 := by
  have hu0 := f0_eq_zero_of_qq hu
  ext : 1 <;> simp [qq_mul, hu, hv, hw, hu0]

/-- An element with `Q x = 1` is a unit (`x = 1 + n` with `n³ = 0`). -/
theorem isUnit_of_qq_eq_one {x : Coord} (h : qq x = 1) : IsUnit x := by
  set n := x - 1 with hn
  have hqn : qq n = 0 := by rw [hn, qq_sub, h, qq_one, sub_self]
  have hn0 : n.f0 = 0 := f0_eq_zero_of_qq hqn
  have h3 : n * n * n = 0 := mul_mul_eq_zero hqn hn0 hn0
  have hx : x = 1 + n := by rw [hn]; abel
  refine ⟨⟨x, 1 - n + n * n, ?_, ?_⟩, rfl⟩
  · rw [hx]
    calc (1 + n) * (1 - n + n * n) = 1 + n * n * n := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]
  · rw [hx]
    calc (1 - n + n * n) * (1 + n) = 1 + n * n * n := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]

theorem qq_eq_one_of_isUnit {x : Coord} (h : IsUnit (qq x)) (h0 : x.f0 = 1) : qq x = 1 := by
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp h
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hr
  simp only [coeff_C_zero, qq_coeff_zero, h0] at hc
  rw [← hr, hc, map_one]

/-! ### The Jacobson radical is `ker Q` -/

theorem mem_jacobson_of_qq {x : Coord} (h : qq x = 0) : x ∈ Ring.jacobson Coord :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y =>
    isUnit_of_qq_eq_one (by rw [qq_add, qq_mul, h, qq_one, mul_zero, add_zero])

theorem qq_eq_zero_of_mem_jacobson {x : Coord} (h : x ∈ Ring.jacobson Coord) : qq x = 0 := by
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h (gen 2)
  have hu' : IsUnit (qqHom (1 + gen 2 * x)) := hu.map qqHom
  rw [qqHom_apply, qq_add, qq_mul, qq_one, qq_gen2] at hu'
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu'
  ext n
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (n + 1)) hr
  simp only [coeff_C_succ, coeff_add, coeff_one, coeff_X_mul] at hc
  simpa using hc.symm

theorem coord_mem_jacobson_iff {x : Coord} : x ∈ Ring.jacobson Coord ↔ qq x = 0 :=
  ⟨qq_eq_zero_of_mem_jacobson, mem_jacobson_of_qq⟩

/-! ### Regular elements -/

theorem coord_mem_nonZeroDivisors_iff {s : Coord} : s ∈ nonZeroDivisors Coord ↔ s.f0 = 1 := by
  constructor
  · intro hs
    rcases DartLean.SemiArtinianCompletion.zmod2_cases s.f0 with h | h
    · exfalso
      have := hs.2 (gen 4) (by rw [gen4_mul_eq, h, zero_smul])
      exact gen4_ne_zero this
    · exact h
  · intro h
    exact ⟨fun x hx => right_eq_zero_of_f0_left hx h, fun x hx => left_eq_zero_of_f0_right hx h⟩

end R_113

end DartLean
