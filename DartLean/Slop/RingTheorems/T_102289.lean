module

public import DartLean.Slop.FPF.NISemilocalFPF.Division
public import DartLean.Slop.FPF.NISemilocalFPF.Geometry

@[expose] public section

/-! # T_102289 — NI semilocal left FPF rings are 2-primal

A prime missing a nilpotent gives products of nilpotents of arbitrary prescribed
length and a left-linear map on an ascending union of left annihilators.
The growth construction forbids a nilpotent right multiplier agreeing with
that map after multiplication by the product. Left FPF first realizes the map
up to a denominator `1 - z` with `z` singular. The descending chain bound
on right ideals in the semisimple quotient then allows division of the product
by this denominator, producing the forbidden multiplier.
-/

namespace DartLean

open NISemilocalFPF

universe u

variable {R : Type u} [Ring R]

/-- A semilocal NI ring that is left FPF is 2-primal. -/
@[dart_ring_theorem]
theorem T_102289 : P_33 R ∧ P_79.left R ∧ P_24 R → P_34 R := by
  classical
  rintro ⟨h33, h79, h24⟩
  apply NITwoPrimal.P_34_of_P_33 h33
  intro P hP x hx
  by_contra hxP
  obtain ⟨k, hdiv⟩ := exists_division_bound h33 h79 h24
  obtain ⟨l, t, hl, hnil, ht, hnot⟩ := exists_nil_product_last h33 hP ⟨x, hx, hxP⟩ k
  obtain ⟨_, F, hZ, hforbid⟩ := exists_growth_graph h33 h79 hP ht hnot
  obtain ⟨z, hz, p, hp⟩ := exists_sub_mem_QSet h79 h24 F (singularIdeal R) hZ
  obtain ⟨b, hb, hprod⟩ := hdiv hz l hl.ge hnil
  apply hforbid (B := p * b) (h33.2.1 _ p hb)
  intro y
  rw [← mul_assoc, hp y, mul_assoc, hprod]

end DartLean
