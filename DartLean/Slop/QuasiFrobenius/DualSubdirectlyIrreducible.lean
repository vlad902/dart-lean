module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

/-! # Top simple left dual rings are subdirectly irreducible once `l(J) ≠ 0` (T_100702, T_100703)

Let `R ⧸ J` be a simple ring and `R` left dual (`l(r(L)) = L` for every left ideal `L`).

1. A proper two-sided ideal lies in `J`: its image in the simple ring `R ⧸ J` is `0` or
   everything, and the latter puts a unit into the ideal.
2. For a nonzero two-sided ideal `I`, `r(I)` is a proper two-sided ideal, so `r(I) ⊆ J` and
   `l(J) ⊆ l(r(I)) = I` by left duality.
3. So `l(J)` lies in every nonzero ideal; when `l(J) ≠ 0` it is the monolith and `R` is
   subdirectly irreducible (`P_178_of_P_29_of_P_91_left`).

`l(J) ≠ 0` holds when the right socle is nonzero (a minimal right ideal `K` has `K J = 0` by
Nakayama; T_100702) and when `J` is nilpotent (`Jⁿ⁻¹ ⊆ l(J)` for the least `n` with `Jⁿ = 0`, and
`l(0) = R`; T_100703).
-/

universe u

namespace DartLean

namespace DualSI

variable {R : Type u} [Ring R]

open MulOpposite

/-- In a top simple ring, every element `y` with `I y = 0` for a nonzero two-sided ideal `I`
lies in `J`. -/
theorem mem_jacobson_of_rightAnn (h29 : P_29 R) {I : TwoSidedIdeal R} (hI : I ≠ ⊥) {y : R}
    (hy : ∀ a ∈ I, a * y = 0) : y ∈ Ring.jacobson R := by
  let K : Ideal R :=
    { carrier := {z | ∀ a ∈ I, a * z = 0}
      add_mem' := fun hz hw a ha => by rw [mul_add, hz a ha, hw a ha, add_zero]
      zero_mem' := fun a _ => mul_zero a
      smul_mem' := fun c z hz a ha => by
        rw [smul_eq_mul, ← mul_assoc]; exact hz _ (I.mul_mem_right _ _ ha) }
  have hyK : y ∈ K := hy
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have htwo : (K.map π).IsTwoSided := by
    refine ⟨fun b ha => ?_⟩
    obtain ⟨z, hzK, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ha
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_mul]
    refine Ideal.mem_map_of_mem π fun a ha => ?_
    rw [← mul_assoc, hzK a ha, zero_mul]
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ htwo with h | h
  · have : π y ∈ K.map π := Ideal.mem_map_of_mem π hyK
    rwa [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  · exfalso
    have : (1 : R ⧸ Ring.jacobson R) ∈ K.map π := h ▸ Submodule.mem_top
    obtain ⟨z, hz, hze⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp this
    have h1 : 1 - z ∈ Ring.jacobson R := Ideal.Quotient.eq.mp (by rw [map_one, hze])
    have hu : IsUnit z := by
      have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1 (-1)
      simpa using this
    apply hI
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨u, hu'⟩ := hu
    have haz : a * z = 0 := hz a ha
    rw [TwoSidedIdeal.mem_bot]
    calc a = a * z * ↑u⁻¹ := by rw [← hu', mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [haz, zero_mul]

/-- **Core of T_100702/T_100703.**  A top simple left dual ring with some `x ≠ 0`, `x J = 0` is
subdirectly irreducible; `l(J)` is its monolith. -/
theorem P_178_of_P_29_of_P_91_left (h29 : P_29 R) (h91 : P_91.left R) {x : R} (hx0 : x ≠ 0)
    (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) : P_178 R := by
  let L : TwoSidedIdeal R := TwoSidedIdeal.mk' {z | ∀ j ∈ Ring.jacobson R, z * j = 0}
    (fun j _ => zero_mul j)
    (fun hz hw j hj => by rw [add_mul, hz j hj, hw j hj, add_zero])
    (fun hz j hj => by rw [neg_mul, hz j hj, neg_zero])
    (fun {a z} hz j hj => by rw [mul_assoc, hz j hj, mul_zero])
    (fun {z a} hz j hj => by rw [mul_assoc]; exact hz _ ((Ring.jacobson R).mul_mem_left a hj))
  have hmem : ∀ z, z ∈ L ↔ ∀ j ∈ Ring.jacobson R, z * j = 0 := fun z =>
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  refine ⟨L, fun h => hx0 ?_, fun I hI z hz => ?_⟩
  · have : x ∈ L := (hmem x).mpr hx
    rwa [h, TwoSidedIdeal.mem_bot] at this
  · have h := h91 I.asIdeal
    have : z ∈ ((I.asIdeal : Ideal R) : Set R) := by
      rw [← h]
      intro y hy
      exact (hmem z).mp hz y (mem_jacobson_of_rightAnn h29 hI fun a ha =>
        hy a (TwoSidedIdeal.mem_asIdeal.mpr ha))
    exact TwoSidedIdeal.mem_asIdeal.mp this

/-- A nonzero right socle gives `x ≠ 0` with `x J = 0`. -/
theorem exists_mul_jacobson_eq_zero_of_P_100_right (h100 : P_100.right R) :
    ∃ x : R, x ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  change Ring.socle Rᵐᵒᵖ ≠ ⊥ at h100
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h100
  refine ⟨unop s, fun h => hs0 (unop_injective (by rw [h]; rfl)), fun j hj => ?_⟩
  have hj' : op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  have := jacobson_mul_socle_eq_zero hj' hs
  simpa using congrArg unop this

/-- A nilpotent Jacobson radical in a nontrivial ring gives `x ≠ 0` with `x J = 0`. -/
theorem exists_mul_jacobson_eq_zero_of_P_21 [Nontrivial R] (h21 : P_21 R) :
    ∃ x : R, x ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  classical
  have h21' : ∃ n : ℕ, Ring.jacobson R ^ n = ⊥ := h21
  set n := Nat.find h21' with hn
  have hspec : Ring.jacobson R ^ n = ⊥ := Nat.find_spec h21'
  obtain _ | m := n
  · rw [Submodule.pow_zero, Ideal.one_eq_top] at hspec
    exact absurd hspec top_ne_bot
  · have hm : Ring.jacobson R ^ m ≠ ⊥ := Nat.find_min h21' (by omega)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    refine ⟨x, hx0, fun j hj => ?_⟩
    have : x * j ∈ Ring.jacobson R ^ (m + 1) := by
      rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hx hj
    rwa [hspec, Ideal.mem_bot] at this

/-- **T_100702.** Top simple ∧ left dual ∧ nonzero right socle ⟹ subdirectly irreducible. -/
theorem P_178_of_P_29_of_P_91_left_of_P_100_right (h29 : P_29 R) (h91 : P_91.left R)
    (h100 : P_100.right R) : P_178 R := by
  obtain ⟨x, hx0, hx⟩ := exists_mul_jacobson_eq_zero_of_P_100_right h100
  exact P_178_of_P_29_of_P_91_left h29 h91 hx0 hx

/-- **T_100703.** Top simple ∧ left dual ∧ nilpotent radical ⟹ subdirectly irreducible
(a top simple ring is nontrivial). -/
theorem P_178_of_P_29_of_P_91_left_of_P_21 (h29 : P_29 R) (h91 : P_91.left R)
    (h21 : P_21 R) : P_178 R := by
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have : Nontrivial R := (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).nontrivial
  obtain ⟨x, hx0, hx⟩ := exists_mul_jacobson_eq_zero_of_P_21 h21
  exact P_178_of_P_29_of_P_91_left h29 h91 hx0 hx

end DualSI

end DartLean
