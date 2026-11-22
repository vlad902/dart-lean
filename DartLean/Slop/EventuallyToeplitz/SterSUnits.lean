module

public import DartLean.Slop.EventuallyToeplitz.SterSZeroDivisors

@[expose] public section

/-! # Units of Šter's ring `S(A, F)`

`S(A, F)` is inverse-closed in the column-finite matrices `E = End(A^(ℕ))`: if `x ∈ S(A, F)` has an
inverse `g ∈ E`, then `ψ(x) ≠ 0` (otherwise `x g = 1` would have vanishing rows), so some
`c ∈ S(A, F)` has `ψ(c x − 1) = 0`, i.e. `f = c x − 1` has rows vanishing past some `N`; then
`g = c − f g` with `f g` again of vanishing rows, so `g ∈ S(A, F)`.  Hence the units of `S(A, F)`
are exactly the matrices that are bijective as operators on `A^(ℕ)`.
-/

universe u

namespace DartLean

namespace SterS

variable {A : Type u} [Ring A] [Nontrivial A] {F : Type*} [Field F] [Algebra F A]

variable (F) in
/-- **Units of `S(A, F)`**: the matrices invertible as operators on `A^(ℕ)`. -/
theorem isUnit_sub_iff (x : sub A F) : IsUnit x ↔ Function.Bijective (x : E A) := by
  rw [← Module.End.isUnit_iff]
  refine ⟨fun h => h.map (sub A F).subtype, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h
  set g : E A := ((u⁻¹ : (E A)ˣ) : E A)
  have hxg : (x : E A) * g = 1 := by rw [← hu]; exact u.mul_inv
  have hgx : g * (x : E A) = 1 := by rw [← hu]; exact u.inv_mul
  have hψ : symbol A F x ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (symbol_eq_zero_iff x).mp h0
    have := (hn.mul_right g).entry le_rfl n
    rw [hxg, entry_one, ite_eq_left rfl] at this
    exact one_ne_zero this
  obtain ⟨c, hc⟩ := symbol_surjective (A := A) (F := F) (symbol A F x)⁻¹
  obtain ⟨n, hn⟩ := (symbol_eq_zero_iff (c * x - 1)).mp (by
    rw [map_sub, map_mul, hc, inv_mul_cancel₀ hψ, map_one, sub_self])
  have hfg : ((c * x - 1 : sub A F) : E A) * g ∈ sub A F := mem_sub_of_rowsVanish (hn.mul_right g)
  have hg : g = (c : E A) - ((c * x - 1 : sub A F) : E A) * g := by
    have h1 : (c : E A) * x * g = c := by rw [mul_assoc, hxg, mul_one]
    have h2 : ((c * x - 1 : sub A F) : E A) * g = (c : E A) * x * g - 1 * g := by
      change ((c : E A) * x - 1) * g = _
      exact sub_mul (α := E A) _ _ _
    rw [h2, h1, one_mul]
    exact (sub_sub_cancel (G := E A) _ _).symm
  have hgmem : g ∈ sub A F := hg ▸ (sub A F).sub_mem c.property hfg
  exact ⟨⟨x, ⟨g, hgmem⟩, Subtype.ext hxg, Subtype.ext hgx⟩, rfl⟩

end SterS

end DartLean
