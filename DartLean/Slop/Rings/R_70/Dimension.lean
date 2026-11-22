module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Endomorphism.EndFinsuppCard
public import DartLean.Slop.Rings.R_70.Subsets
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

/-!
# Dimensions of Bergman's Toeplitz ring `R_70`

Composition length, cardinality, Loewy length and Krull dimension.
-/

namespace DartLean

/-! ## `DIM_000002` (composition length) for `RING_000070`: `∞` on both sides

The Toeplitz ring `R_70` is **not Dedekind finite** (`not_isDedekindFiniteMonoid_R_70sub`: the shift
pair satisfies `v·u = 1`, `u·v ≠ 1`).  An Artinian ring is semilocal, hence of stable range 1
(`T_99`), hence Dedekind finite (`T_135`).  `P_41` is a `SymmetricRingProperty`, so the same refutation covers
`R_70ᵐᵒᵖ` and therefore DART's right-hand cell. -/

/-- DART's `DIM_000002` (composition length) for `RING_000070`, **left** value: `∞`. -/
@[dart_ring_fact]
theorem R_70_length_eq : Module.length R_70 R_70 = ⊤ :=
  length_self_eq_top_of_not_P_41 fun h => not_isDedekindFiniteMonoid_R_70sub (F := ℚ) h

/-- DART's `DIM_000002` (composition length) for `RING_000070`, **right** value: `∞`. -/
@[dart_ring_fact]
theorem R_70_length_op_eq : Module.length R_70ᵐᵒᵖ R_70ᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_41 (R := R_70ᵐᵒᵖ) fun h =>
    not_isDedekindFiniteMonoid_R_70sub (F := ℚ)
      ((SymmetricRingProperty.symmetric_iff R_70 P_41).mpr h)

/-- **`#R_70 = 𝔠`** (DART `DIM_000003`): `R_70 ⊆ End_ℚ(ℕ →₀ ℚ)` (of cardinality `𝔠`) contains the
maps `v ↦ (∑ vⱼ gⱼ) e₀` (whose matrices have only the zero row `0` nonzero, so are eventually
Toeplitz). -/
@[dart_ring_fact]
theorem R_70_card_eq : Cardinal.mk R_70 = Cardinal.continuum := by
  refine EndFinsupp.mk_eq_continuum_of_rowMap (fun x : R_70 => (show ↥(R_70sub ℚ) from x).val)
    Subtype.val_injective fun g => ?_
  refine ⟨⟨EndFinsupp.rowMap g, 1, fun i j hi => ?_⟩, rfl⟩
  have h1 : entry_70 (EndFinsupp.rowMap g) (i + 1) (j + 1) = 0 := by
    simp [entry_70, e_70, EndFinsupp.rowMap_single]
  have h2 : entry_70 (EndFinsupp.rowMap g) i j = 0 := by
    have : i ≠ 0 := by omega
    simp [entry_70, e_70, EndFinsupp.rowMap_single, this]
  rw [h1, h2]

/-- **Loewy length** of Bergman's `R_70` (left): `2`.  The socle is the ideal of finite-rank
elements (`R_70_mem_socle_iff`), and every other element is left invertible modulo it
(`R_70 / soc = ℚ((t))` is a field). -/
@[dart_ring_fact]
theorem R_70_loewyLength_eq : loewyLengthLeft R_70 = 2 :=
  loewyLengthLeft_eq_two_of_exists_mul_sub_one (P := R70.FinRk)
    (fun x hx => (R_70_mem_socle_iff x).2 hx) (fun _ hy => R70.exists_left_inv hy)
    R_70_not_isSemisimpleRing

/-- **Loewy length** of `R_70` (right): `2`. -/
@[dart_ring_fact]
theorem R_70_loewyLength_op_eq : loewyLengthLeft R_70ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_exists_mul_sub_one (P := R70.FinRk)
    (fun x hx => (R_70_mem_socle_op_iff (MulOpposite.op x)).2 hx)
    (fun _ hy => R70.exists_right_inv hy) R_70_not_isSemisimpleRing

/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000070`: `1`.**  `R_70` is prime,
its finite-rank ideal `I` lies in the left socle and `R_70 / I = ℚ((t))` is a field, so the ideals
are `0 ⊊ I ⊊ R_70` (`SocleDiv.mem_iff_of_ne_bot`), and both proper ones are prime. -/
@[dart_ring_fact]
theorem R_70_krullDim_eq : ringClassicalKrullDim R_70 = 1 :=
  SocleDiv.ringClassicalKrullDim_eq_one R70.prime (fun _ => R70.mem_soc)
    (fun _ => R70.exists_left_inv) (fun _ => R70.exists_right_inv) (fun _ _ => R70.finRk_add)
    (fun a _ => R70.finRk_mul_left a) (fun _ a => R70.finRk_mul_right a) R70.not_finRk_one
    ⟨⟨_, toeplitz_70_smulRight (Finsupp.lapply 0) (e_70 0)⟩,
      ⟨_, rowsVanish_smulRight (Finsupp.lapply 0) (e_70 0)⟩, fun h => by
        have := congrArg (fun x : R_70 => (val70 x) (e_70 0) 0) h
        simp [val70, e_70] at this⟩

/-- DART's `DIM_000001` for `RING_000070`, read in `R_70ᵐᵒᵖ`: `1`. -/
@[dart_ring_fact]
theorem R_70_krullDim_op_eq : ringClassicalKrullDim R_70ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op R_70, R_70_krullDim_eq]

end DartLean
