module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_154.Structure
public import Mathlib.RingTheory.KrullDimension.PID
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_154.GlobalDim

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

/-! # `RING_000154` has (left and right) Krull dimension `1` — Puninski's Lemma 7.2(4)

Lemma 7.2(4) asserts that `S` has left and right Krull dimension `1`.  This file proves the
**classical** (prime-ideal) version, `DIM_000001`, using
`DartLean/Slop/Dimension/ClassicalKrullDimension.lean`'s `ringClassicalKrullDim` (Mathlib's `ringKrullDim`
is commutative-only, and `R_154` is not commutative).  Being a *two-sided* invariant, one
statement covers both of Puninski's sides.

## The argument

`T = M = (0, N)` satisfies `M · R · M = 0` (`R_154.mul_mul_eq_zero_of_mem_ker`), so **every**
prime two-sided ideal contains it (apply primeness with `a = b`).  The `α`-part
`alphaHom : R_154 ↠ V` therefore sets up an order isomorphism between the prime two-sided ideals
of `R_154` and those of `V = V₁ ∩ V₂`; its inverse is contraction along the *ring section*
`diagHom : V →+* R_154`, `γ ↦ (γ, 0)`, which exists because `R_154` is a (twisted) trivial
extension.  `V` is commutative, so its prime two-sided ideals are `Spec V`
(`primeTwoSidedOrderIso`), and `V` is a principal ideal domain that is not a field, so
`ringKrullDim V = 1`.

This is exactly Puninski's own route ("the Krull dimension of `S/T ≅ V` is equal to `1`"), except
that his second step — "the Krull dimension of `T_S` is the same as the Krull dimension of `N_V`,
which is `1` by inspection" — is not needed, and in fact `N_V = ℚ(i)/V₁` is **Artinian** (its
`V`-submodule lattice is the chain `0 ⊂ (2−i)^{-1}V₁/V₁ ⊂ ⋯`, because `V` is `(2−i)`-adically
dense in `V₁`), so its Gabriel–Rentschler Krull dimension is `0`, not `1`.  The conclusion (4)
survives regardless, since `K.dim S = max (K.dim T_S) (K.dim S/T) = max 0 1 = 1`. -/

namespace R_154

/-- `γ ↦ (γ, 0)` is a **ring homomorphism** `V →+* R_154` splitting the `α`-part.  (`R_154` is a
twisted trivial extension of `V`, so the base sits inside it as a subring.) -/
theorem diag_one : diag (1 : ↥Vcap) = 1 := by
  rw [diag, ← map_one mk]
  refine congrArg mk (ext_coords ?_ ?_) <;>
    simp [alpha, vee, elem]

theorem diag_mul (γ δ : ↥Vcap) : diag (γ * δ) = diag γ * diag δ := by
  rw [diag, diag, diag, ← map_mul]
  refine congrArg mk (ext_coords ?_ ?_) <;>
    simp [alpha, vee, elem]

theorem diag_zero : diag (0 : ↥Vcap) = 0 := by
  rw [diag, ← map_zero mk]
  refine congrArg mk (ext_coords ?_ ?_) <;> simp [alpha, vee, elem]

theorem diag_add (γ δ : ↥Vcap) : diag (γ + δ) = diag γ + diag δ := by
  rw [diag, diag, diag, ← map_add]
  refine congrArg mk (ext_coords ?_ ?_) <;> simp [alpha, vee, elem]

/-- `γ ↦ (γ, 0)` is a **ring homomorphism** `V →+* R_154` splitting the `α`-part.  (`R_154` is a
twisted trivial extension of `V`, so the base sits inside it as a subring.) -/
def diagHom : ↥Vcap →+* R_154 where
  toFun := diag
  map_one' := diag_one
  map_mul' := diag_mul
  map_zero' := diag_zero
  map_add' := diag_add

@[simp] theorem alphaHom_diagHom (γ : ↥Vcap) : alphaHom (diagHom γ) = γ := alphaHom_diag γ

/-- Every element is congruent to the "diagonal" of its `α`-part, modulo `M`. -/
theorem sub_diagHom_mem_ker (z : R_154) :
    alphaHom (z - diagHom (alphaHom z)) = 0 := by
  rw [map_sub, alphaHom_diagHom, sub_self]

/-- **`M · R · M = 0`**: `(0,v)(β,w)(0,v') = 0`.  This is what forces every prime two-sided ideal
to contain `M`. -/
theorem mul_mul_eq_zero_of_alphaHom_eq_zero {z : R_154} (hz : alphaHom z = 0) (r : R_154) :
    z * r * z = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective z
  obtain ⟨y, rfl⟩ := mk_surjective r
  rw [← map_mul, ← map_mul]
  have hαx : alpha x = 0 := by
    have := alphaHom_mk x ▸ hz
    exact congrArg Subtype.val this
  refine mk_eq_zero_iff.mpr ⟨?_, ?_⟩
  · rw [alpha_mul, alpha_mul, hαx, zero_mul, zero_mul]
  · rw [vee_mul, alpha_mul, hαx, zero_mul, map_zero, zero_mul, zero_add, mul_zero]
    exact Subring.zero_mem _

/-- Every prime two-sided ideal of `R_154` contains the square-zero ideal `M = ker α`. -/
theorem ker_alphaHom_le_of_isPrimeIdeal {P : TwoSidedIdeal R_154} (hP : IsPrimeIdeal P) :
    TwoSidedIdeal.ker alphaHom ≤ P := by
  intro z hz
  rw [TwoSidedIdeal.mem_ker] at hz
  rcases hP.2 z z (fun r => by rw [mul_mul_eq_zero_of_alphaHom_eq_zero hz r]; exact P.zero_mem)
    with h | h <;> exact h

/-! ### The order isomorphism on primes -/

/-- Contraction along `α : R_154 ↠ V`. -/
def pullPrime (Q : TwoSidedIdeal ↥Vcap) : TwoSidedIdeal R_154 := TwoSidedIdeal.comap alphaHom Q

/-- Contraction along the section `V →+* R_154`. -/
def pushPrime (P : TwoSidedIdeal R_154) : TwoSidedIdeal ↥Vcap := TwoSidedIdeal.comap diagHom P

theorem mem_pullPrime {Q : TwoSidedIdeal ↥Vcap} {z : R_154} :
    z ∈ pullPrime Q ↔ alphaHom z ∈ Q := Iff.rfl

theorem mem_pushPrime {P : TwoSidedIdeal R_154} {γ : ↥Vcap} :
    γ ∈ pushPrime P ↔ diagHom γ ∈ P := TwoSidedIdeal.mem_comap diagHom

theorem pushPrime_pullPrime (Q : TwoSidedIdeal ↥Vcap) : pushPrime (pullPrime Q) = Q := by
  refine SetLike.ext fun γ => ?_
  rw [mem_pushPrime, mem_pullPrime, alphaHom_diagHom]

theorem pullPrime_pushPrime {P : TwoSidedIdeal R_154} (hP : TwoSidedIdeal.ker alphaHom ≤ P) :
    pullPrime (pushPrime P) = P := by
  refine SetLike.ext fun z => ?_
  rw [mem_pullPrime, mem_pushPrime]
  have hdiff : z - diagHom (alphaHom z) ∈ P :=
    hP (by rw [TwoSidedIdeal.mem_ker]; exact sub_diagHom_mem_ker z)
  constructor
  · intro h
    have := P.add_mem hdiff h
    simpa using this
  · intro h
    have := P.sub_mem h hdiff
    simpa using this

theorem isPrimeIdeal_pullPrime {Q : TwoSidedIdeal ↥Vcap} (hQ : IsPrimeIdeal Q) :
    IsPrimeIdeal (pullPrime Q) := by
  refine ⟨fun htop => hQ.1 (TwoSidedIdeal.eq_top _ ?_), fun a b hab => ?_⟩
  · have h1 : (1 : R_154) ∈ pullPrime Q := htop ▸ TwoSidedIdeal.mem_top _
    rw [mem_pullPrime, map_one] at h1
    exact h1
  · have hsplit : ∀ s : ↥Vcap, alphaHom a * s * alphaHom b ∈ Q := by
      intro s
      obtain ⟨r, hr⟩ := alphaHom_surjective s
      have := mem_pullPrime.mp (hab r)
      rwa [map_mul, map_mul, hr] at this
    rcases hQ.2 (alphaHom a) (alphaHom b) hsplit with h | h
    · exact Or.inl (mem_pullPrime.mpr h)
    · exact Or.inr (mem_pullPrime.mpr h)

theorem isPrimeIdeal_pushPrime {P : TwoSidedIdeal R_154} (hP : IsPrimeIdeal P) :
    IsPrimeIdeal (pushPrime P) := by
  refine ⟨fun htop => hP.1 (TwoSidedIdeal.eq_top _ ?_), fun γ δ hγδ => ?_⟩
  · have h1 : (1 : ↥Vcap) ∈ pushPrime P := htop ▸ TwoSidedIdeal.mem_top _
    rw [mem_pushPrime, map_one] at h1
    exact h1
  · have hsplit : ∀ r : R_154, diagHom γ * r * diagHom δ ∈ P := by
      intro r
      have hker := ker_alphaHom_le_of_isPrimeIdeal hP
      have hmem : diagHom γ * r * diagHom δ
          - diagHom (γ * alphaHom r * δ) ∈ TwoSidedIdeal.ker alphaHom := by
        rw [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, map_mul, map_mul,
          alphaHom_diagHom, alphaHom_diagHom, alphaHom_diagHom, sub_self]
      have h2 : diagHom (γ * alphaHom r * δ) ∈ P := mem_pushPrime.mp (hγδ (alphaHom r))
      have := P.add_mem (hker hmem) h2
      simpa using this
    rcases hP.2 (diagHom γ) (diagHom δ) hsplit with h | h
    · exact Or.inl (mem_pushPrime.mpr h)
    · exact Or.inr (mem_pushPrime.mpr h)

/-- **The prime two-sided ideals of `RING_000154` are order-isomorphic to `Spec V`.** -/
def primeEquivVcap :
    {Q : TwoSidedIdeal ↥Vcap // IsPrimeIdeal Q} ≃o {P : TwoSidedIdeal R_154 // IsPrimeIdeal P} where
  toFun Q := ⟨pullPrime Q.val, isPrimeIdeal_pullPrime Q.property⟩
  invFun P := ⟨pushPrime P.val, isPrimeIdeal_pushPrime P.property⟩
  left_inv Q := Subtype.ext (pushPrime_pullPrime Q.val)
  right_inv P := Subtype.ext (pullPrime_pushPrime (ker_alphaHom_le_of_isPrimeIdeal P.property))
  map_rel_iff' {Q Q'} := by
    constructor
    · intro h γ hγ
      have : diagHom γ ∈ pullPrime Q'.val := h (mem_pullPrime.mpr (by rwa [alphaHom_diagHom]))
      rw [mem_pullPrime, alphaHom_diagHom] at this
      exact this
    · intro h z hz
      exact mem_pullPrime.mpr (h (mem_pullPrime.mp hz))

end R_154

/-- `2 − i` is a nonzero non-unit of `V`, so `V` is not a field. -/
theorem not_isField_Vcap : ¬ IsField ↥Vcap := by
  intro hfield
  have hπ : ((piGauss : GaussianInt) : ℂ) ∈ Vcap := gaussInt_mem_Vcap piGauss
  have hne : (⟨_, hπ⟩ : ↥Vcap) ≠ 0 := fun h =>
    piGauss_ne_zero_C (congrArg Subtype.val h)
  obtain ⟨w, hw⟩ := hfield.mul_inv_cancel hne
  have hval : ((piGauss : GaussianInt) : ℂ) * (w : ℂ) = 1 := congrArg Subtype.val hw
  refine invPi_154_notMem_V₁ ?_
  have hinv : invPi_154 = (w : ℂ) := inv_eq_of_mul_eq_one_right hval
  rw [hinv]
  exact w.property.1

/-- `V = V₁ ∩ V₂` is a principal ideal domain that is not a field, so `dim V = 1`. -/
theorem ringKrullDim_Vcap : ringKrullDim ↥Vcap = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one _ not_isField_Vcap

/-- **`RING_000154` has classical Krull dimension `1`** — Puninski's Lemma 7.2(4), in the
two-sided form that covers both of his sides at once. -/
@[dart_ring_fact]
theorem R_154_krullDim_eq : ringClassicalKrullDim R_154 = 1 := by
  rw [ringClassicalKrullDim, ← Order.krullDim_eq_of_orderIso R_154.primeEquivVcap,
    Order.krullDim_eq_of_orderIso (primeTwoSidedOrderIso (R := ↥Vcap)),
    ← ringKrullDim, ringKrullDim_Vcap]

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_154_krullDim_op_eq : ringClassicalKrullDim R_154ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]; exact R_154_krullDim_eq

/-- **`#R_154 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since it is not Noetherian. -/
@[dart_ring_fact]
theorem R_154_card_eq : Cardinal.mk R_154 = Cardinal.aleph0 := by
  have : Countable R_154 := P_149_R_154
  have : Infinite R_154 := infinite_of_not_isNoetherianRing not_P_64_left_R_154
  exact Cardinal.mk_eq_aleph0 R_154

/-- **`DIM_000004` (left) for `RING_000154`: global dimension `3`.**  Every left ideal has
`pd ≤ 2` (the ideals inside `M = (0, ℚ(i)/V₁)` have `pd ≤ 1`, including `M` itself via an infinite
free presentation; the others are principal with kernel inside `M`), and `w.gl.dim ≥ 3`
(`R_154.not_weakGlobalDim_le_two`); see `DartLean/Slop/Rings/R_154/GlobalDim.lean`. -/
@[dart_ring_fact]
theorem R_154_globalDimension_eq : globalDimension.{0} R_154 = 3 :=
  R_154.eq_three_of_le_of_not_le R_154.globalDimension_le_three R_154.not_globalDimension_le_two

/-- **`DIM_000004` (right) for `RING_000154`: `3`**, transported along the anti-automorphism
`R_154 ≃+* R_154ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_154_globalDimension_op_eq : globalDimension.{0} R_154ᵐᵒᵖ = 3 := by
  rw [← globalDimension_eq_of_ringEquiv R_154.opRingEquiv, R_154_globalDimension_eq]

/-- **`DIM_000005` for `RING_000154`: weak global dimension `3`.** -/
@[dart_ring_fact]
theorem R_154_weakGlobalDim_eq : weakGlobalDim R_154 = 3 :=
  R_154.eq_three_of_le_of_not_le
    ((weakGlobalDim_le_globalDimension R_154).trans R_154.globalDimension_le_three)
    R_154.not_weakGlobalDim_le_two

end DartLean
