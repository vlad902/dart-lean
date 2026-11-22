module

public import DartLean.Slop.Rings.R_114.Subsets
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Dimension.FiniteRingComputations

@[expose] public section

open Polynomial

namespace DartLean

/-! # Dimensions of `RING_000114`

`R_114` is finite (`P_43_R_114`) and local with `J = ker ε`, `J⁴ = 0` (`R_114.pow_four_eq_bot`).

* **Global and weak global dimension `∞`**: a finite local ring that is not a division ring
  (`a₀ ≠ 0` is a nonunit) — Walker's theorem.
* **Loewy length `4`** (both sides): `J⁴ = 0`, and `c³ ≠ 0`, witnessed by the map
  `R_114 → 𝔽₂[t]/(t⁴)` sending `c ↦ t` and every other generator to `0` (every relator dies:
  all but the quartic family contain an `aⱼ` or `bᵢ`, and the quartic family is a product of
  four elements of the augmentation ideal `(t)`, whose fourth power is `0`). -/

theorem R_114_jacobson_pow_three_ne_bot : Ring.jacobson R_114 ^ 3 ≠ ⊥ := by
  intro h
  have hc : R_114.c ∈ Ring.jacobson R_114 := by
    rw [R_114_mem_jacobson_iff, R_114.c, R_114.eps_mk, R_114.epsFree_C]
  have : R_114.c * R_114.c * R_114.c ∈ Ring.jacobson R_114 ^ 3 := by
    rw [show 3 = 2 + 1 from rfl, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hc hc) hc
  rw [h, Ideal.mem_bot] at this
  exact DartLean.R_114.W.ccc_ne_zero this

/-- **`DIM_000007` (left) for `RING_000114`: Loewy length `4`.** -/
@[dart_ring_fact]
theorem R_114_loewyLength_eq : loewyLengthLeft R_114 = 4 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R_114) (n := 3) R_114_jacobson_pow_four
    R_114_jacobson_pow_three_ne_bot
  simpa using this

/-- **`DIM_000007` (right) for `RING_000114`: Loewy length `4`.** -/
@[dart_ring_fact]
theorem R_114_loewyLength_op_eq : loewyLengthLeft R_114ᵐᵒᵖ = 4 := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have := loewyLengthRight_eq_succ_of_finite (R := R_114) (n := 3) R_114_jacobson_pow_four
    R_114_jacobson_pow_three_ne_bot
  simpa using this

theorem R_114_exists_ne_zero_not_isUnit : ∃ x : R_114, x ≠ 0 ∧ ¬ IsUnit x := by
  refine ⟨R_114.a 0, fun h => R_114T.a0_mul_b2_ne_zero (by rw [h, zero_mul]), fun hu => ?_⟩
  have := (R_114_mem_units_iff (R_114.a 0)).mp hu
  rw [R_114.a, R_114.eps_mk] at this
  exact this (by simp)

/-- **`DIM_000004` (left) for `RING_000114`: global dimension `∞`** (Walker: a finite local ring
that is not a division ring). -/
@[dart_ring_fact]
theorem R_114_globalDimension_eq : globalDimension.{0} R_114 = ⊤ := by
  have : IsLocalRing R_114 := P_23_R_114
  have : IsArtinianRing R_114 := isArtinian_of_finite
  exact globalDimension_eq_top_of_isArtinianRing_of_isLocalRing _ R_114_exists_ne_zero_not_isUnit

/-- **`DIM_000004` (right) for `RING_000114`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_114_globalDimension_op_eq : globalDimension.{0} R_114ᵐᵒᵖ = ⊤ := by
  have : IsLocalRing R_114 := P_23_R_114
  have : Finite R_114ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  have : IsArtinianRing R_114ᵐᵒᵖ := isArtinian_of_finite
  exact globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing _
    R_114_exists_ne_zero_not_isUnit

/-- **`DIM_000005` for `RING_000114`: weak global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_114_weakGlobalDim_eq : weakGlobalDim R_114 = ⊤ := by
  have : IsNoetherianRing R_114 := isNoetherian_of_finite _ _
  rw [← globalDimension_eq_weakGlobalDim, R_114_globalDimension_eq]

namespace R_114.N

/-- Elements of `J³` have no short coordinates. -/
theorem Ψ_short {x : R_114} (hx : x ∈ Ring.jacobson R_114 ^ 3) (c : NW)
    (hl : (dec c.val).length ≤ 2) : Ψ x c = 0 := by
  have h := (mem_socle_iff x).mpr hx
  rw [mem_socle_iff_of_finite] at h
  have hg : ∀ g, DartLean.R_114.W.gen g * x = 0 := fun g => h _ (gen_mem_jacobson g)
  exact short_zero (eps_eq_zero_of_gen0_mul (hg 0)) hg (mem_NWs.mp c.property) hl

/-- The normal codes of length `3`. -/
abbrev NW3 : Type := {c : NW // (dec c.val).length = 3}

theorem card_NW3 : Fintype.card NW3 = 258 := by
  rw [Fintype.card_subtype]
  decide +kernel

theorem mkR_mem_NW3 (c : NW3) : mkR (dec c.val.val) ∈ Ring.jacobson R_114 ^ 3 :=
  mkR_mem_pow_three (mem_NWs.mp c.val.property) (by have := c.property; omega)

/-- **`|J³| = 2 ^ 258`.** -/
theorem natCard_pow_three : Nat.card ↥(Ring.jacobson R_114 ^ 3) = 2 ^ 258 := by
  let F : ↥(Ring.jacobson R_114 ^ 3) → (NW3 → ZMod 2) := fun x c => Ψ x c.val
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Ψ_injective
      funext c
      by_cases hl : (dec c.val).length ≤ 2
      · rw [Ψ_short x.property c hl, Ψ_short y.property c hl]
      · exact congrFun hxy ⟨c, by have := (checkPre_spec _ (mem_NWs.mp c.property)).2.2.1; omega⟩
    · intro φ
      refine ⟨⟨∑ c : NW3, φ c • mkR (dec c.val.val), Submodule.sum_mem _ fun c _ =>
        Submodule.smul_of_tower_mem _ _ (mkR_mem_NW3 c)⟩, ?_⟩
      funext c'
      simp only [F, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Ψ_mkR]
      rw [Finset.sum_eq_single c']
      · simp
      · intro b _ hb
        have : c'.val ≠ b.val := fun h => hb (Subtype.ext h).symm
        simp [this]
      · simp
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, card_NW3]

end R_114.N

open R_114.N

theorem R_114_boolean (r : R_114) : r * r - r ∈ Ring.jacobson R_114 := by
  rw [R_114_mem_jacobson_iff, map_sub, map_mul]
  generalize R_114.eps r = e
  fin_cases e <;> rfl

/-- **DART's `DIM_000003` for `RING_000114`** (cardinal form). -/
@[dart_ring_fact]
theorem R_114_card_eq : Cardinal.mk R_114 = 2 ^ 310 := by
  have : Finite R_114 := P_43_R_114
  rw [← Nat.cast_card, DartLean.R_114.N.card_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- **DART's `DIM_000002` (left) for `RING_000114`: composition length `310`.** -/
@[dart_ring_fact]
theorem R_114_length_eq : Module.length R_114 R_114 = 310 := by
  have : Finite R_114 := P_43_R_114
  exact length_self_eq_of_boolean (n := 310) R_114_boolean DartLean.R_114.N.card_eq

/-- **DART's `DIM_000002` (right) for `RING_000114`: composition length `310`.** -/
@[dart_ring_fact]
theorem R_114_length_op_eq : Module.length R_114ᵐᵒᵖ R_114ᵐᵒᵖ = 310 := by
  have : Finite R_114 := P_43_R_114
  exact length_op_eq_of_boolean (n := 310) R_114_boolean DartLean.R_114.N.card_eq

/-- **DART's `DIM_000006` (left) for `RING_000114`: uniform dimension `258`.** -/
@[dart_ring_fact]
theorem R_114_udim_eq : udim R_114 R_114 = 258 := by
  have : Finite R_114 := P_43_R_114
  exact udim_self_eq_of_card_socle (n := 258) R_114_boolean
    (by rw [R_114_socle_eq]; exact natCard_pow_three)



/-- **DART's `DIM_000006` (right) for `RING_000114`: uniform dimension `258`.** -/
@[dart_ring_fact]
theorem R_114_udim_op_eq : udim R_114ᵐᵒᵖ R_114ᵐᵒᵖ = 258 := by
  rw [← udim_ringEquiv σ, R_114_udim_eq]


end DartLean
