module

public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.RingTheorems.T_90
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.Socle.LoewySeries

@[expose] public section

/-! # Exhaustion by a stabilized finite right Loewy series

Once the right radical-annihilator layers stabilize, left perfectness exhausts the
regular right module. For right perfectness, left self-injectivity ensures that the
left socle is contained in the right socle. Consequently a new left socle element
above the stable layer would also lie in the next right layer.
-/

namespace DartLean.PerfectSelfInjective

open MulOpposite

private theorem exists_radical_mul_mem {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hsa : P_177.left R) (hI : I ≠ ⊤) :
    ∃ x : R, x ∉ I ∧ ∀ a ∈ Ring.jacobson R, a * x ∈ I := by
  let π := Ideal.Quotient.mk I
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have h := socle_ne_bot_of_semiArtinian (p177_quotient I hsa)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x, fun hx => hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr hx), fun a ha => ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul]
  exact jacobson_mul_socle_eq_zero (Ring.le_comap_jacobson π ha) hy

private theorem mul_pow_succ_eq_zero {R : Type*} [Ring R] {x : R} {n : ℕ}
    (h : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R ^ n, x * (a * b) = 0) :
    ∀ c ∈ Ring.jacobson R ^ (n + 1), x * c = 0 := by
  intro c hc
  rw [Nat.add_comm n 1, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hc
  exact Submodule.mul_induction_on hc h fun y z hy hz => by rw [mul_add, hy, hz, add_zero]

/-- A two-sided ideal that equals two consecutive right Loewy layers is the entire ring
if the ring is left perfect, or if it is right perfect and left self-injective. -/
theorem eq_top_of_stable_layer {R : Type*} [Ring R] (hsi : P_80.left R)
    (hp : P_82.left R ∨ P_82.right R) (I : Ideal R) [I.IsTwoSided] {n : ℕ}
    (hn : ∀ x : R, x ∈ I ↔ ∀ a ∈ Ring.jacobson R ^ n, x * a = 0)
    (hs : ∀ x : R, x ∈ I ↔ ∀ a ∈ Ring.jacobson R ^ (n + 1), x * a = 0) :
    I = ⊤ := by
  by_contra hI
  rcases hp with hp | hp
  · obtain ⟨x, hx, h⟩ := exists_radical_mul_mem (NCAdicCompletion.opIdeal I)
      (T_551 hp) (NCAdicCompletion.opIdeal_ne_top hI)
    apply hx
    apply (hs x.unop).mpr
    apply mul_pow_succ_eq_zero
    intro a ha b hb
    rw [← mul_assoc]
    exact (hn _).mp (h (op a) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ha)) b hb
  · obtain ⟨x, hx, h⟩ := exists_radical_mul_mem I (T_551_mirror hp) hI
    apply hx
    apply (hs x).mpr
    intro c hc
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hc
    refine Submodule.mul_induction_on hc (fun b hb a ha => ?_) fun y z hy hz => by
      rw [mul_add, hy, hz, add_zero]
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      letI : IsArtinianRing (R ⧸ Ring.jacobson R) := (SymmetricRingProperty.symmetric_iff R P_24).mpr hp.1
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have hleft : x * b ∈ Ring.socle R :=
      rightAnnihilatorIdeal_jacobson_le_socle R fun j hj => by
        rw [← mul_assoc]
        exact (hn _).mp (h j hj) b hb
    have hright := MinInjHelpers.op_mem_socle
      (MinInjKasch.minInjective_of_P_95 (T_90_mirror hsi)) hleft
    rw [← mul_assoc]
    exact congrArg unop (jacobson_mul_socle_eq_zero
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ha) hright)

end DartLean.PerfectSelfInjective
