module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # Left FI-injective rings with reduced `R ⧸ J(R)` are square free, hence left McCoy

* `sqFree_top_of_P_108_left`.  Let `R` be left FI-injective (`P_108.left`) with `R ⧸ J(R)`
  reduced.  Then `_R R` is square free.  Take left ideals `U ≅ V` (via `θ`) with `U ∩ V = 0`,
  `u ∈ U` and `v = θ u`, so `l(u) = l(v)`.  P-injectivity gives `d, d'` with `v = u d` and
  `u = v d'`.  Take `K` maximal with `(Ru ⊕ Rv) ∩ K = 0`.  FI-injectivity makes the projection
  of `Ru ⊕ (Rv ⊕ K)` onto `Ru` right multiplication by some `c₁`.  Then `c = c₁ d` acts as
  `ru + sv + k ↦ rv`, so `c²` kills the essential left ideal `Ru ⊕ Rv ⊕ K` and lies in `J(R)`
  (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm 5.14: `Z(_R R) = J(R)` for left P-injective
  `R`).  As `R ⧸ J(R)` is reduced, `c ∈ J(R)`.  But `u = v d' = u c d'`, and `1 - c d'` is a unit,
  so `u = 0`.
* `P_156_left_of_P_108_left`.  Combined with `SquareFreeMcCoy.P_156_left_of_sqFree`
  (square-free `_R R` ⟹ left McCoy), left FI-injective with `R ⧸ J(R)` reduced ⟹ left McCoy.
* `isReduced_quotient_jacobson_of_P_96_right`.  The mirror of Yu's
  `YuQD.isReduced_quotient_jacobson_of_P_96_left`, so a ring that is quasi-duo on either side
  has `R ⧸ J(R)` reduced.

This is a simplification of the "top matrix units" argument (left FI-injective and `_R R`
not square free ⟹ `R ⧸ J(R)` contains a nonzero `2 × 2` system of matrix units). Only the
square-zero unit `ē₁₂` is needed here.
-/

namespace FIInjectiveSquareFree

open QCTypes

variable {R : Type u} [Ring R]

/-- In a ring with `R ⧸ J(R)` reduced, `x * x ∈ J(R)` forces `x ∈ J(R)`. -/
theorem mem_jacobson_of_mul_self_mem (hred : IsReduced (R ⧸ Ring.jacobson R)) {x : R}
    (hx : x * x ∈ Ring.jacobson R) : x ∈ Ring.jacobson R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsReduced.eq_zero _ ⟨2, ?_⟩
  rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

/-- A right quasi-duo ring has `R ⧸ J(R)` reduced (Yu's Corollary 2.4, mirrored). -/
theorem isReduced_quotient_jacobson_of_P_96_right (h : P_96.right R) :
    IsReduced (R ⧸ Ring.jacobson R) := by
  have hop : IsReduced (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    YuQD.isReduced_quotient_jacobson_of_P_96_left (R := Rᵐᵒᵖ) h
  refine DuoDistributive.isReduced_of_sq fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, ← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  refine mem_jacobson_of_mul_self_mem hop ?_
  rw [← MulOpposite.op_mul, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  exact hy

/-- A ring that is quasi-duo on the left or on the right has `R ⧸ J(R)` reduced. -/
theorem isReduced_quotient_jacobson_of_P_96 (h : P_96.left R ∨ P_96.right R) :
    IsReduced (R ⧸ Ring.jacobson R) :=
  h.elim YuQD.isReduced_quotient_jacobson_of_P_96_left isReduced_quotient_jacobson_of_P_96_right

/-- **Left FI-injective with `R ⧸ J(R)` reduced ⟹ `_R R` square free.** -/
theorem sqFree_top_of_P_108_left (hfi : P_108.left R) (hred : IsReduced (R ⧸ Ring.jacobson R)) :
    SqFree (⊤ : Submodule R R) := by
  have hpi : P_95.left R := T_160 hfi
  rintro U V - - hUV ⟨θ⟩
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  set v : R := (θ ⟨u, hu⟩ : R) with hv
  have hvV : v ∈ V := (θ ⟨u, hu⟩).property
  -- `l(u) = l(v)`
  have huv : ∀ x : R, x * u = 0 → x * v = 0 := fun x hx => by
    have h0 : (x • ⟨u, hu⟩ : U) = 0 := Subtype.ext (by simpa using hx)
    have := congrArg Subtype.val (map_smul θ x ⟨u, hu⟩)
    rw [h0, map_zero] at this
    simpa [hv] using this.symm
  have hvu : ∀ x : R, x * v = 0 → x * u = 0 := fun x hx => by
    have h0 : (x • θ ⟨u, hu⟩ : V) = 0 := Subtype.ext (by simpa [hv] using hx)
    have := congrArg Subtype.val (map_smul θ.symm x (θ ⟨u, hu⟩))
    rw [h0, map_zero, LinearEquiv.symm_apply_apply] at this
    simpa using this.symm
  obtain ⟨d, hd⟩ := (P_95_iff R).mp hpi u v huv
  obtain ⟨d', hd'⟩ := (P_95_iff R).mp hpi v u hvu
  set Lu : Ideal R := Ideal.span {u} with hLu
  set Lv : Ideal R := Ideal.span {v} with hLv
  have hLuv : Disjoint Lu Lv :=
    hUV.mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
  obtain ⟨K, hKmax⟩ := exists_maximal_disjoint (Lu ⊔ Lv)
  have hdisj : Disjoint (Lv ⊔ K) Lu :=
    (hLuv.disjoint_sup_right_of_disjoint_sup_left hKmax.1).symm
  obtain ⟨c₁, hc₁K, hc₁L⟩ :=
    FIInjective.exists_mul_of_disjoint hfi hdisj (Submodule.fg_span_singleton u)
  have hvc₁ : v * c₁ = 0 := hc₁K v (Submodule.mem_sup_left (Ideal.mem_span_singleton_self v))
  have huc₁ : u * c₁ = u := hc₁L u (Ideal.mem_span_singleton_self u)
  -- `c = c₁ d` acts as `r u + s v + k ↦ r v`, so `c²` kills `Ru ⊕ Rv ⊕ K`.
  have hc2 : c₁ * d * (c₁ * d) ∈ Ring.jacobson R := by
    refine mem_jacobson_of_kills hpi hKmax (fun b hb => ?_) (fun k hk => ?_)
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hsv : s * v * c₁ = 0 := by rw [mul_assoc, hvc₁, mul_zero]
      calc (r * u + s * v) * (c₁ * d * (c₁ * d))
          = (r * (u * c₁) + s * v * c₁) * d * c₁ * d := by noncomm_ring
        _ = r * (v * c₁) * d := by rw [huc₁, hsv, add_zero, mul_assoc r u d, ← hd]; noncomm_ring
        _ = 0 := by rw [hvc₁]; simp
    · have : k * c₁ = 0 := hc₁K k (Submodule.mem_sup_right hk)
      calc k * (c₁ * d * (c₁ * d)) = k * c₁ * (d * (c₁ * d)) := by noncomm_ring
        _ = 0 := by rw [this, zero_mul]
  have hc : c₁ * d ∈ Ring.jacobson R := mem_jacobson_of_mul_self_mem hred hc2
  have hunit : IsUnit (1 - c₁ * d * d') :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_right d' _ hc)
  have hzero : u * (1 - c₁ * d * d') = 0 := by
    calc u * (1 - c₁ * d * d') = u - u * c₁ * d * d' := by noncomm_ring
      _ = 0 := by rw [huc₁, ← hd, ← hd', sub_self]
  exact hunit.mul_left_eq_zero.mp hzero

/-- **Left FI-injective with `R ⧸ J(R)` reduced ⟹ left McCoy.** -/
theorem P_156_left_of_P_108_left (hfi : P_108.left R) (hred : IsReduced (R ⧸ Ring.jacobson R)) :
    P_156.left R :=
  SquareFreeMcCoy.P_156_left_of_sqFree (sqFree_top_of_P_108_left hfi hred)

end FIInjectiveSquareFree

end DartLean
