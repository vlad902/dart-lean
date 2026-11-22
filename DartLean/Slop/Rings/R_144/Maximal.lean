module

public import DartLean.Slop.Rings.R_144.Def

@[expose] public section

/-!
# `D₁` and `D₂` are maximal valuation rings

The two valuation subrings `D144₁, D144₂ ⊆ F144 = ℂ((x^ℚ))` whose intersection is
`RING_000144` are **maximal valuation rings** (Kaplansky maximality), hence also almost maximal
valuation rings.

`D144₁` is the canonical Hahn valuation subring, so this is a direct instance of
`HahnMaximal.isMaximalValuationRing`.  `D144₂ = φ(D144₁)` is a ring-isomorphic copy, so it
transports along `DartLean.Torch.IsMaximalValuationRing.of_ringEquiv'`.

This is exactly the input that Shores–Wiegand's Theorem 4.3 *assumes* ("let `F` be a field
maximally complete with respect to the valuation `V`") and that Example 4.4 discharges by citing
O. F. G. Schilling, *The Theory of Valuations*, Math. Surveys **4**, AMS 1950, pp. 23 and 51; see
also I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. **9** (1942), 303–321.
-/

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

/-- `D144₁` is exactly the set of Hahn series of nonnegative valuation. -/
theorem mem_D144₁_iff_addVal (f : F144) :
    f ∈ D144₁ ↔ 0 ≤ HahnSeries.addVal ℚ ℂ f := Iff.rfl

/-- **`D144₁ = ℂ[[x^ℚ]]` is a maximal valuation ring.** -/
theorem D144₁_isMaximalValuationRing : Torch.IsMaximalValuationRing D144₁ :=
  HahnMaximal.isMaximalValuationRing mem_D144₁_iff_addVal

theorem D144₁_isAlmostMaximalValuationRing : Torch.IsAlmostMaximalValuationRing D144₁ :=
  D144₁_isMaximalValuationRing.isAlmostMaximal

/-- `φ` restricts to a ring isomorphism `D144₁ ≃+* D144₂`. -/
def phi144D (prm : R_144.Param) : D144₁ ≃+* D144₂ prm where
  toFun f := ⟨phi144 prm (f : F144), by rw [mem_D144₂, (phi144 prm).symm_apply_apply]; exact f.property⟩
  invFun g := ⟨(phi144 prm).symm (g : F144), (mem_D144₂ _).mp g.property⟩
  left_inv f := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by push_cast; simp)
  map_add' a b := Subtype.ext (by push_cast; simp)

/-- **`D144₂` is a maximal valuation ring**, by transport along `φ`. -/
theorem D144₂_isMaximalValuationRing : Torch.IsMaximalValuationRing (D144₂ prm) :=
  DartLean.Torch.IsMaximalValuationRing.of_ringEquiv' (phi144D prm) D144₁_isMaximalValuationRing

theorem D144₂_isAlmostMaximalValuationRing : Torch.IsAlmostMaximalValuationRing (D144₂ prm) :=
  D144₂_isMaximalValuationRing.isAlmostMaximal

/-! ### Linear compactness (`PROP_000170`) -/

/-- `D144₁` is **linearly compact** — `P_170.left`. -/
theorem D144₁_isLinearlyCompact : IsLinearlyCompact D144₁ D144₁ :=
  D144₁_isMaximalValuationRing.2.isLinearlyCompact

theorem D144₂_isLinearlyCompact : IsLinearlyCompact (D144₂ prm) (D144₂ prm) :=
  D144₂_isMaximalValuationRing.2.isLinearlyCompact

theorem P_170_left_D144₁ : P_170.left D144₁ := D144₁_isLinearlyCompact

theorem P_170_left_D144₂ : P_170.left (D144₂ prm) := D144₂_isLinearlyCompact

end DartLean
