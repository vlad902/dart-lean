module

public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_157.Radical
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Rings.R_157.SocleDecomp
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_157.Length

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality: `|𝔽₂[S₄]| = 2^{|S₄|} = 2^{24} = 16777216`. -/
@[dart_ring_fact]
theorem R_157_card_eq : Cardinal.mk R_157 = 16777216 := by
  classical
  rw [Cardinal.mk_congr R_157.coeffEquiv, Cardinal.mk_congr Finsupp.equivFunOnFinite,
    Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_perm]
  norm_num [ZMod.card, Nat.factorial]

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000157`: **`0`** on both
sides, which DART deduces by *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_157` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only, so this uses `ringClassicalKrullDim` — the
`Order.krullDim` of the poset of prime *two-sided* ideals — which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim` on commutative rings. -/
@[dart_ring_fact]
theorem R_157_krullDim_eq : ringClassicalKrullDim R_157 = 0 :=
  T_544 (Or.inl P_63_left_R_157)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_157_krullDim_op_eq : ringClassicalKrullDim R_157ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_157_krullDim_eq

namespace R_157.Rad

/-- `J(𝔽₂[S₄]) = ker ρ`, as ideals. -/
theorem jacobson_eq_ker : Ring.jacobson R_157 = RingHom.ker rho.toRingHom :=
  Ideal.ext fun x => (mem_jacobson_iff x).trans RingHom.mem_ker.symm

theorem jacobson_pow_four : Ring.jacobson R_157 ^ 4 = ⊥ := by
  rw [jacobson_eq_ker]; exact ker_pow_four

theorem vecN_three_ne : (vecN [0, 1, 2]).getD 0 0 ≠ 0 := by decide +kernel

/-- `J³ ≠ 0`: the word `w · (1 + (02)(13)) · (1 + (01)(23))` has coefficient `1` at the identity
(in fact it is `∑_{σ ∈ S₄} σ`). -/
theorem jacobson_pow_three_ne_bot : Ring.jacobson R_157 ^ 3 ≠ ⊥ := by
  intro h
  have hmem := genWord_mem_pow gen (Ring.jacobson R_157)
    (fun i => (mem_jacobson_iff _).mpr (rho_gen i)) [0, 1, 2]
  rw [List.length, List.length, List.length, List.length, h, Submodule.mem_bot] at hmem
  have := coeff_genWord [0, 1, 2] (k := 0) (by norm_num)
  rw [hmem, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact vecN_three_ne this.symm

end R_157.Rad

open R_157.Rad in
/-- **Loewy length** of `𝔽₂[S₄]` (left): `4`, the nilpotency index of `J` (`J⁴ = 0 ≠ J³`). -/
@[dart_ring_fact]
theorem R_157_loewyLength_eq : loewyLengthLeft R_157 = 4 :=
  loewyLengthLeft_eq_succ_of_finite (n := 3) jacobson_pow_four jacobson_pow_three_ne_bot

open R_157.Rad in
/-- **Loewy length** of `𝔽₂[S₄]` (right): also `4`. -/
@[dart_ring_fact]
theorem R_157_loewyLength_op_eq : loewyLengthLeft R_157ᵐᵒᵖ = 4 :=
  loewyLengthRight_eq_succ_of_finite (n := 3) jacobson_pow_four jacobson_pow_three_ne_bot

open R157Soc in
/-- **Uniform dimension** of `𝔽₂[S₄]` (left): `3`.  The left socle lies in `U₁ ⊕ U₂ ⊕ U₃`
(`R157Soc.socle_le`), a direct sum of three simple left ideals (the trivial module and two copies
of the `2`-dimensional simple module of `S₄ ↠ S₃`), and the socle of an Artinian ring is
essential. -/
@[dart_ring_fact]
theorem R_157_udim_eq : udim R_157 R_157 = 3 := by
  have : IsArtinianRing R_157 := P_63_left_R_157
  exact udim_eq_three_of_isSimpleModule isSimpleModule_U1 isSimpleModule_U2 isSimpleModule_U3
    disjoint_U2_U3 disjoint_U1_U23
    (IsEssential.mono socle_le (isEssential_socle_of_isArtinianRing R_157))

/-- **Uniform dimension** of `𝔽₂[S₄]` (right): `3`, by the anti-automorphism `g ↦ g⁻¹`
(`P_163_R_157`). -/
@[dart_ring_fact]
theorem R_157_udim_op_eq : udim R_157ᵐᵒᵖ R_157ᵐᵒᵖ = 3 := by
  obtain ⟨_⟩ := P_163_R_157
  rw [← udim_ringEquiv (starRingEquiv : R_157 ≃+* R_157ᵐᵒᵖ), R_157_udim_eq]

section
open R_157.Len in
/-- **DART's `DIM_000002` (left) for `RING_000157`: composition length `16`.** -/
@[dart_ring_fact]
theorem R_157_length_eq : Module.length R_157 R_157 = 16 := by
  have : IsArtinianRing R_157 := isArtinian_of_finite
  have : IsNoetherianRing R_157 := isNoetherian_of_finite _ _
  refine length_eq_of_card_mul_card_fixSub R_157.e3_isIdempotentElem
    (fun S _ _ hS => ?_) ?_
  · exact card_mul_card_fix (S := S)
  · rw [natCard_self, natCard_fix_self]; norm_num
end

section
open R_157.Len in
/-- **DART's `DIM_000002` (right) for `RING_000157`: composition length `16`**, by the
anti-automorphism `g ↦ g⁻¹`. -/
@[dart_ring_fact]
theorem R_157_length_op_eq : Module.length R_157ᵐᵒᵖ R_157ᵐᵒᵖ = 16 := by
  obtain ⟨_⟩ := P_163_R_157
  rw [← length_eq_of_ringEquiv (starRingEquiv : R_157 ≃+* R_157ᵐᵒᵖ), R_157_length_eq]
end

end DartLean
