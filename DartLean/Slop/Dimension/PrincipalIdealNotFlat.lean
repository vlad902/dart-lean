module

public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Dimension.GlobalDimensionBounds

@[expose] public section

universe u

namespace DartLean

/-! # A non-flat principal left ideal forces `w.gl.dim ≥ 2`

* `PrincipalNotFlat.exists_of_isFlat_span_singleton` — the converse of
  `WeakGlobalDimPrincipalFlat.isFlat_span_singleton_of_pf`: if `Rx` is flat and `a x = 0`, then
  some `c` has `a c = 0` and `c x = x` (the equational criterion applied to the one relation
  `a • x = 0`).
* `PrincipalNotFlat.two_le_weakGlobalDim` — so if `a x = 0` and no such `c` exists, `Rx` is not
  flat and `w.gl.dim R ≥ 2` (`isFlat_ideal_of_weakGlobalDim_le_one`).
* `PrincipalNotFlat.two_le_weakGlobalDim_of_isLocalRing` — in a local ring, `c` or `1 - c` is a
  unit, so any nonzero `a, x` with `a x = 0` will do: a local ring with zero divisors has
  `w.gl.dim ≥ 2`.
-/

namespace PrincipalNotFlat

variable {R : Type u} [Ring R]

/-- **If `Rx` is flat and `a x = 0`, there is `c` with `a c = 0` and `c x = x`.** -/
theorem exists_of_isFlat_span_singleton {x a : R} (hx : IsFlat R (Ideal.span ({x} : Set R)))
    (hax : a * x = 0) : ∃ c : R, a * c = 0 ∧ c * x = x := by
  let xI : Ideal.span ({x} : Set R) := ⟨x, Ideal.subset_span rfl⟩
  have hrel : ∑ i : Fin 1, (fun _ => a) i • (fun _ => xI) i = 0 := by
    refine Subtype.ext ?_
    simp [xI, hax]
  obtain ⟨k, b, y, hxb, hb⟩ := hx hrel
  choose r hr using fun j => Submodule.mem_span_singleton.mp (y j).property
  refine ⟨∑ j, b 0 j * r j, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hb j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
    rw [← mul_assoc, this, zero_mul]
  · have h0 := congrArg Subtype.val (hxb 0)
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, xI] at h0
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0.symm
    rw [mul_assoc, ← smul_eq_mul (r j), hr j]

/-- **`a x = 0` with no `c` such that `a c = 0` and `c x = x` ⟹ `w.gl.dim R ≥ 2`**: the principal
left ideal `Rx` is not flat. -/
theorem two_le_weakGlobalDim {x a : R} (hax : a * x = 0)
    (h : ∀ c : R, a * c = 0 → c * x ≠ x) : 2 ≤ weakGlobalDim R := by
  refine two_le_of_not_le_one fun hw => ?_
  obtain ⟨c, hac, hcx⟩ :=
    exists_of_isFlat_span_singleton (isFlat_ideal_of_weakGlobalDim_le_one hw _) hax
  exact h c hac hcx

/-- **A local ring with a zero-divisor pair `a x = 0` (`a, x ≠ 0`) has `w.gl.dim ≥ 2`.** -/
theorem two_le_weakGlobalDim_of_isLocalRing [IsLocalRing R] {x a : R} (hax : a * x = 0)
    (ha : a ≠ 0) (hx : x ≠ 0) : 2 ≤ weakGlobalDim R := by
  refine two_le_weakGlobalDim hax fun c hac hcx => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hc | hc
  · exact ha (hc.mul_left_eq_zero.mp hac)
  · have h1 : (1 - c) * x = 0 := by rw [sub_mul, one_mul, hcx, sub_self]
    exact hx (hc.mul_right_eq_zero.mp h1)

end PrincipalNotFlat

end DartLean
