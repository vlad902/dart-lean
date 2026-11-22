module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Rings.R_44.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_125 = ℵ₀`** (DART `DIM_000003`): `R_125 ≃+* R_44`. -/
@[dart_ring_fact]
theorem R_125_card_eq : Cardinal.mk R_125 = Cardinal.aleph0 :=
  (Cardinal.mk_congr R_125RingEquiv.toEquiv).trans R_44_card_eq

/-- **DART's `DIM_000001` for `RING_000125`: `0`.**  `R_125 ≃+* R_44`, which has dimension `0`. -/
@[dart_ring_fact]
theorem R_125_krullDim_eq : ringClassicalKrullDim R_125 = 0 := by
  rw [ringClassicalKrullDim_eq_of_ringEquiv R_125RingEquiv, R_44_krullDim_eq]

open R_44.P156 in
/-- **`DIM_000005` for `RING_000125`: weak global dimension `∞`**: the loop of `R_44`
(`R_44.loop_data`) transported along `R_125 ≃+* R_44`. -/
@[dart_ring_fact]
theorem R_125_weakGlobalDim_eq : weakGlobalDim R_125 = ⊤ := by
  obtain ⟨hv, hIv, hbase, β, hβ, hβv⟩ := R_44.loop_data
  let e := R_125RingEquiv
  let χ : R_125 →+* ℚ := scHom.comp e.toRingHom
  have hχ : ∀ x, χ x = scHom (e x) := fun _ => rfl
  have hv' : χ (e.symm (R_44.E 0 1)) = 0 := by rw [hχ, e.apply_symm_apply]; exact hv
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char' χ
    (fun q => ⟨e.symm (algebraMap ℚ R_44 q), by rw [hχ, e.apply_symm_apply]; exact sc_algebraMap q⟩)
    hv' (fun a ha => ?_) (fun a ha h => ?_)
    ⟨⟨fun x => β ⟨e x.val, x.property⟩, by
        convert β.map_zero using 2; exact Subtype.ext (map_zero e)⟩, fun x y => by
      convert β.map_add ⟨e x.val, x.property⟩ ⟨e y.val, y.property⟩ using 2
      exact Subtype.ext (map_add e _ _)⟩ (fun r x => ?_) ?_
  · apply e.injective
    rw [map_mul, e.apply_symm_apply, map_zero]
    exact hIv _ ha
  · apply hbase (e a) ha
    rw [← e.apply_symm_apply (R_44.E 0 1), ← map_mul, h]
  · change β ⟨e (r * x.val), _⟩ = scHom (e r) * β ⟨e x.val, x.property⟩
    rw [← hβ (e r) ⟨e x.val, x.property⟩]
    congr 1
    exact Subtype.ext (map_mul e r x.val)
  · change β ⟨e (e.symm (R_44.E 0 1)), _⟩ = 1
    rw [← hβv]
    congr 1
    exact Subtype.ext (e.apply_symm_apply _)

/-- **`DIM_000004` (left) for `RING_000125`: global dimension `∞`** (`R_125 ≃+* R_44`). -/
@[dart_ring_fact]
theorem R_125_globalDimension_eq : globalDimension.{0} R_125 = ⊤ := by
  rw [globalDimension_eq_of_ringEquiv R_125RingEquiv, R_44_globalDimension_eq]

/-- **Loewy length** of `R_125 ≅ R_44` (left): `ω + 1` (`R_44_loewyLength_eq`). -/
@[dart_ring_fact]
theorem R_125_loewyLength_eq :
    loewyLengthLeft R_125 = ((Ordinal.omega0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  rw [loewyLengthLeft_ringEquiv R_125RingEquiv, R_44_loewyLength_eq]

/-- **`DIM_000004` (right) for `RING_000125`: global dimension `∞`** (`R_125ᵐᵒᵖ ≃+* R_44ᵐᵒᵖ`,
`R_44_globalDimension_op_eq`). -/
@[dart_ring_fact]
theorem R_125_globalDimension_op_eq : globalDimension.{0} R_125ᵐᵒᵖ = ⊤ := by
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.op R_125RingEquiv), R_44_globalDimension_op_eq]

end DartLean
