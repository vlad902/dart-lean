module

public import DartLean.Slop.Distributive.UniserialNoetherian
public import DartLean.Slop.Dimension.GlobalDimension

/-! # Local rings with flat ideals

Noncommutative flatness here is `DartLean.IsFlat` (Lazard's equational criterion); the general
flatness helpers (`IsFlat.of_exact`, `isFlat_ideal_of_weakGlobalDim_le_one`) are in
`DartLean/Slop/Modules/FlatKernelNoncomm.lean`.

* `isDomain_of_flat` (Tuganbaev, *Semidistributive Modules and Rings*, 6.18(3)):
  a local ring whose principal left ideals are flat is a domain.
* `exists_mul_of_flat` (Tuganbaev 6.18(4), mirrored): in a local ring with flat
  2-generated left ideals, `u v = z w ≠ 0` forces `u ∈ zR` or `z ∈ uR`. -/

@[expose] public section

universe u

namespace DartLean

namespace FlatLocalChain

variable {R : Type u} [Ring R]

section Local

variable [IsLocalRing R]

open UniserialNoeth

/-- A finite sum of non-units in a local ring is a non-unit. -/
theorem not_isUnit_sum {ι : Type*} (s : Finset ι) (c : ι → R) (hc : ∀ i ∈ s, ¬IsUnit (c i)) :
    ¬IsUnit (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact IsLocalRing.nonunits_add (hc j (Finset.mem_insert_self j s))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

/-- **Tuganbaev 6.18(3)** (left-handed): in a local ring, if `R a` is flat then `b a = 0` with
`b ≠ 0` forces `a = 0`. -/
theorem eq_zero_of_mul_eq_zero_of_flat {a b : R} (hflat : IsFlat R (Ideal.span {a}))
    (hb : b ≠ 0) (hba : b * a = 0) : a = 0 := by
  have hrel : ∑ i : Fin 1, (fun _ => b) i •
      (fun _ => (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a})) i = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Subtype.ext (by simp [hba])
  obtain ⟨k, A, y, hxA, hA⟩ := hflat hrel
  have hA0 : ∀ j, ¬IsUnit (A 0 j) := by
    intro j hu
    have : b * A 0 j = 0 := by simpa using hA j
    exact hb (hu.mul_left_eq_zero.mp this)
  have hy : ∀ j, ∃ d, d * a = (y j : R) := fun j =>
    Ideal.mem_span_singleton'.mp (y j).property
  choose d hd using hy
  have hx := congrArg Subtype.val (hxA 0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, ← hd, ← mul_assoc,
    ← Finset.sum_mul] at hx
  exact eq_zero_of_eq_mul (not_isUnit_sum _ _ fun j _ => not_isUnit_mul_right (hA0 j) _) hx

/-- **Tuganbaev 6.18(3)**: a local ring whose principal left ideals are flat is a domain. -/
theorem isDomain_of_flat (h : ∀ a : R, IsFlat R (Ideal.span {a})) : IsDomain R := by
  have : NoZeroDivisors R := ⟨fun {b a} hba => by
    by_cases hb : b = 0
    · exact Or.inl hb
    · exact Or.inr (eq_zero_of_mul_eq_zero_of_flat (h a) hb hba)⟩
  exact NoZeroDivisors.to_isDomain R

/-- **Tuganbaev 6.18(4)**, mirrored: in a local ring, if `R v + R w` is flat and
`u v = z w ≠ 0`, then `u ∈ z R` or `z ∈ u R`. -/
theorem exists_mul_of_flat {u z v w : R} (hflat : IsFlat R (Ideal.span {v, w}))
    (huv : u * v = z * w) (h0 : u * v ≠ 0) : (∃ t, u = z * t) ∨ ∃ t, z = u * t := by
  have hv : v ∈ Ideal.span {v, w} := Ideal.subset_span (by simp)
  have hw : w ∈ Ideal.span {v, w} := Ideal.subset_span (by simp)
  set x : Fin 2 → Ideal.span {v, w} := ![⟨v, hv⟩, ⟨w, hw⟩]
  have hrel : ∑ i, ![u, -z] i • x i = 0 := by
    simp only [Fin.sum_univ_two, x]
    exact Subtype.ext (by simp [huv])
  obtain ⟨k, A, y, hxA, hA⟩ := hflat hrel
  have hA' : ∀ j, u * A 0 j = z * A 1 j := fun j => by
    have := hA j
    simp only [Fin.sum_univ_two] at this
    simpa [neg_mul, add_neg_eq_zero] using this
  by_cases h1 : ∃ j, IsUnit (A 0 j)
  · obtain ⟨j, ⟨c, hc⟩⟩ := h1
    refine Or.inl ⟨A 1 j * ↑c⁻¹, ?_⟩
    rw [← mul_assoc, ← hA', ← hc, mul_assoc, Units.mul_inv, mul_one]
  by_cases h2 : ∃ j, IsUnit (A 1 j)
  · obtain ⟨j, ⟨c, hc⟩⟩ := h2
    refine Or.inr ⟨A 0 j * ↑c⁻¹, ?_⟩
    rw [← mul_assoc, hA', ← hc, mul_assoc, Units.mul_inv, mul_one]
  push Not at h1 h2
  exfalso
  have hy : ∀ j, ∃ p q : R, p * v + q * w = (y j : R) := fun j => by
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp (y j).property
    exact ⟨p, q, by simpa using hpq⟩
  choose p q hpq using hy
  have hx0 := congrArg Subtype.val (hxA 0)
  have hx1 := congrArg Subtype.val (hxA 1)
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_sum,
    Submodule.coe_smul, smul_eq_mul, ← hpq, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hx0 hx1
  set F := ∑ j, A 0 j * p j
  set G := ∑ j, A 0 j * q j
  set H := ∑ j, A 1 j * p j
  set L := ∑ j, A 1 j * q j
  have hF : ¬IsUnit F := not_isUnit_sum _ _ fun j _ => not_isUnit_mul_right (h1 j) _
  have hG : ¬IsUnit G := not_isUnit_sum _ _ fun j _ => not_isUnit_mul_right (h1 j) _
  have hH : ¬IsUnit H := not_isUnit_sum _ _ fun j _ => not_isUnit_mul_right (h2 j) _
  have hL : ¬IsUnit L := not_isUnit_sum _ _ fun j _ => not_isUnit_mul_right (h2 j) _
  -- `(1 - F) v = G w`
  obtain ⟨e, he⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits F hF
  have hvw : v = (↑e⁻¹ * G) * w := by
    have : (1 - F) * v = G * w := by rw [sub_mul, one_mul, sub_eq_iff_eq_add']; exact hx0
    rw [mul_assoc, ← this, ← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hc : ¬IsUnit (↑e⁻¹ * G) := not_isUnit_mul_left hG _
  have hw0 : w = 0 := by
    refine eq_zero_of_eq_mul (c := H * (↑e⁻¹ * G) + L) ?_ ?_
    · intro hu
      exact (IsLocalRing.nonunits_add (not_isUnit_mul_left hc H) hL) hu
    · conv_lhs => rw [hx1]
      rw [hvw]
      simp only [add_mul, mul_assoc]
  apply h0
  rw [huv, hw0, mul_zero]

end Local

end FlatLocalChain

end DartLean
