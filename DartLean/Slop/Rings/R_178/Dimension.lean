module

public import DartLean.Slop.Rings.R_178.Subsets
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Rings.R_146.Vamos
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

namespace R_178

/-- The Verschiebung generator `(0, 1) ∈ 𝕎₂(F₂((t))^alg)/4`: coefficient `0` vanishes,
coefficient `1` is `1`. -/
noncomputable def vgen : R_178 := TruncatedWittVector.mk 2 (fun i => if i = 0 then 0 else 1)

theorem vgen_coeff_zero : (vgen : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  simp [vgen, TruncatedWittVector.coeff_mk]

theorem vgen_ne_zero : vgen ≠ 0 := by
  intro h
  have hc := congrArg (TruncatedWittVector.coeff (1 : Fin 2)) h
  rw [TruncatedWittVector.coeff_zero] at hc
  simp [vgen, TruncatedWittVector.coeff_mk] at hc

end R_178

/-- `ringClassicalKrullDim R_178 = 0`, from `R_178_ringKrullDim_eq`. -/
@[dart_ring_fact]
theorem R_178_krullDim_eq : ringClassicalKrullDim R_178 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact R_178_ringKrullDim_eq

/-- **Cardinality of `RING_000178`**: `𝔠`.  Lower bound `R_178_card_ge`; upper bound: a truncated
Witt vector is determined by its two coefficients in `F₂((t))^alg`, which has cardinality `𝔠`. -/
@[dart_ring_fact]
theorem R_178_card_eq : Cardinal.mk R_178 = Cardinal.continuum := by
  refine le_antisymm ?_ R_178_card_ge
  have hinj : Function.Injective
      (fun x : R_178 => fun i : Fin 2 => TruncatedWittVector.coeff i x) := by
    intro x y h
    exact TruncatedWittVector.ext fun i => congrFun h i
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_arrow, Vamos.card_F₂tbar]
  simp only [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_ofNat]
  rw [show (2 : Cardinal) = ((2 : ℕ) : Cardinal) by norm_num, Cardinal.power_natCast, sq,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

/-- **DART's `DIM_000007` for `RING_000178`**: Loewy length `2`, since `R_178` is local with
`J ^ 2 = 0` and `J ≠ 0` (it contains the Verschiebung generator `(0, 1)`). -/
@[dart_ring_fact]
theorem R_178_loewyLength_eq : loewyLengthLeft R_178 = 2 := by
  have := R_178_isLocalRing
  refine loewyLengthLeft_eq_two_of_isLocalRing ?_ ?_
  · rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [R_178_mem_jacobson_iff] at ha hb
    exact R_178_mul_eq_zero _ _ ha hb
  · intro h
    have hv : (R_178.vgen : R_178) ∈ Ring.jacobson R_178 :=
      (R_178_mem_jacobson_iff _).2 R_178.vgen_coeff_zero
    rw [h, Ideal.mem_bot] at hv
    exact R_178.vgen_ne_zero hv

/-! ### Socle, singular ideal and composition length

`R_178 = W₂(K)` is a local chain ring with `J² = 0 ≠ J`, so its socle and singular ideal are `J`,
`J` is simple (in a chain ring with `J² = 0`, any nonzero `x ∈ J` generates `J`) and the
composition series is `0 ⊂ J ⊂ R`. -/

theorem R_178_jacobson_mul_eq_zero :
    ∀ a ∈ Ring.jacobson R_178, ∀ b ∈ Ring.jacobson R_178, a * b = 0 := fun a ha b hb =>
  R_178_mul_eq_zero _ _ ((R_178_mem_jacobson_iff a).mp ha) ((R_178_mem_jacobson_iff b).mp hb)

theorem R_178_jacobson_ne_bot : Ring.jacobson R_178 ≠ ⊥ := fun h => by
  have hv : (R_178.vgen : R_178) ∈ Ring.jacobson R_178 :=
    (R_178_mem_jacobson_iff _).2 R_178.vgen_coeff_zero
  rw [h, Ideal.mem_bot] at hv
  exact R_178.vgen_ne_zero hv

/-- **`SUBSET_000008` (socle) for `RING_000178`: the maximal ideal `{x | x₀ = 0}`.** -/
theorem R_178_mem_socle_iff (x : R_178) :
    x ∈ Ring.socle R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  have := R_178_isLocalRing
  rw [mem_socle_iff_of_isLocalRing R_178_jacobson_mul_eq_zero R_178_jacobson_ne_bot,
    R_178_mem_jacobson_iff]

/-- `Ring.socle R_178` as a set (`R_178_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_178_socle_eq :
    (Ring.socle R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_socle_iff (x := y)

/-- The right socle of the commutative ring `R_178`, read off the left one (`R_178_socle_eq`). -/
@[dart_ring_fact]
theorem R_178_socle_op_eq :
    (Ring.socle R_178ᵐᵒᵖ : Set R_178ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  coe_socle_op_eq _ (R_178_socle_eq)

/-- **`SUBSET_000006` (singular ideal) for `RING_000178`: the maximal ideal `{x | x₀ = 0}`.** -/
theorem R_178_mem_singularIdeal_iff (x : R_178) :
    x ∈ singularIdeal R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  have := R_178_isLocalRing
  rw [mem_singularIdeal_iff_of_isLocalRing R_178_jacobson_mul_eq_zero R_178_jacobson_ne_bot,
    R_178_mem_jacobson_iff]

/-- `singularIdeal R_178` as a set (`R_178_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_178_singularIdeal_eq :
    (singularIdeal R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_singularIdeal_iff (x := y)

/-- The right singular ideal of the commutative ring `R_178`, read off the left one
(`R_178_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_178_singularIdeal_op_eq :
    (singularIdeal R_178ᵐᵒᵖ : Set R_178ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  coe_singularIdeal_op_eq _ (R_178_singularIdeal_eq)

/-- In the chain ring `R_178`, `J` is a minimal ideal. -/
theorem R_178_isAtom_jacobson : IsAtom (Ring.jacobson R_178) := by
  have := R_178_isLocalRing
  have hpv := R_178_preValuationRing
  refine ⟨R_178_jacobson_ne_bot, fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  refine not_le_of_gt hL fun y hy => ?_
  have hxJ : x ∈ Ring.jacobson R_178 := hL.le hxL
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond x y
  · rw [← hc, mul_comm]; exact L.mul_mem_left c hxL
  · have hcJ : c ∉ Ring.jacobson R_178 := fun hcJ =>
      hx0 (by rw [← hc]; exact R_178_jacobson_mul_eq_zero y hy c hcJ)
    obtain ⟨u, rfl⟩ := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hcJ
    have : y = x * ↑u⁻¹ := by rw [← hc, mul_assoc, Units.mul_inv, mul_one]
    rw [this, mul_comm]; exact L.mul_mem_left _ hxL

/-- **`DIM_000002` for `RING_000178`: composition length `2`** (`0 ⊂ J ⊂ R`). -/
@[dart_ring_fact]
theorem R_178_length_eq : Module.length R_178 R_178 = 2 := by
  have := R_178_isLocalRing
  have hc : IsCoatom (Ring.jacobson R_178) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R_178)
  rw [length_eq_add_submodule (Ring.jacobson R_178), length_eq_one_of_isAtom R_178_isAtom_jacobson,
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr hc)]
  rfl

end DartLean
