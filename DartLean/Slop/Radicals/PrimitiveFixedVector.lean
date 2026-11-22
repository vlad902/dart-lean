module

public import DartLean.Slop.Radicals.PrimitiveRing

@[expose] public section

namespace DartLean

universe u v w

/-! # Primitivity from a vector fixed by an element of every nonzero ideal

Let `ρ : R → End_K(V)` be a representation and `v₀ ≠ 0` a vector such that for every nonzero
`r : R` some `a r b ∈ RrR` fixes `v₀`.  Then `R` is left primitive: `L = ann(v₀)` is a proper left
ideal, a maximal left ideal `m ⊇ L` exists, and `m` has zero core — if `r ≠ 0` had `rR ⊆ m`, then
`a r b ∈ m` and `1 - a r b ∈ L ⊆ m`, so `1 ∈ m`. -/

namespace PrimitiveFixedVector

variable {K : Type v} [CommSemiring K] {R : Type u} [Ring R] {V : Type w} [AddCommMonoid V]
  [Module K V]

/-- The annihilator of `v₀` as a left ideal. -/
def ann (ρ : R →+* Module.End K V) (v₀ : V) : Ideal R where
  carrier := {a | ρ a v₀ = 0}
  add_mem' {a b} (ha : ρ a v₀ = 0) (hb : ρ b v₀ = 0) := by
    change ρ (a + b) v₀ = 0
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by
    change ρ 0 v₀ = 0
    simp
  smul_mem' c a (ha : ρ a v₀ = 0) := by
    change ρ (c * a) v₀ = 0
    rw [map_mul, mul_apply_eq_comp, ha, map_zero]

theorem P_74_left_of_fixed {V : Type w} [AddCommGroup V] [Module K V]
    (ρ : R →+* Module.End K V) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (h : ∀ r : R, r ≠ 0 → ∃ a b : R, ρ (a * r * b) v₀ = v₀) : P_74.left R := by
  have hL : ann ρ v₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ ann ρ v₀ := htop ▸ Submodule.mem_top
    exact hv₀ (by simpa using (show ρ 1 v₀ = 0 from h1))
  obtain ⟨m, hm, hLm⟩ := Ideal.exists_le_maximal _ hL
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hm fun r hr => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab⟩ := h r hr
  have h1 : a * r * b ∈ m := by
    rw [mul_assoc]
    exact m.mul_mem_left a (hcon b)
  have h2 : 1 - a * r * b ∈ m := hLm (by
    change ρ (1 - a * r * b) v₀ = 0
    rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, hab, sub_self])
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h2 h1))

end PrimitiveFixedVector

end DartLean
