module

public import DartLean.Slop.Rings.R_193.Def
public import DartLean.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

open Polynomial

namespace DartLean

/-- DART `SUBSET_000002`: the units of `Int(ℤ)` are `{-1, 1}`. -/
@[dart_ring_fact]
theorem R_193_units_eq : units R_193 = {-1, 1} := by
  ext f
  simp only [units, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    R_193_isUnit_iff]
  tauto

/-- DART `SUBSET_000001` (and `PROP_000006`, semiprimitive): the Jacobson radical of `Int(ℤ)`
is `{0}`. -/
@[dart_ring_fact]
theorem R_193_jacobson_eq : Ring.jacobson R_193 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  by_contra hf0
  obtain ⟨z, hz⟩ := exists_eval_ne_zero hf0
  set n : ℤ := evalInt z f with hn
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  set φ : R_193 →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalInt z) with hφ
  have hsurj : Function.Surjective φ :=
    (ZMod.intCast_surjective).comp (evalInt_surjective z)
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have hmem := Ring.jacobson_le_of_isMaximal (RingHom.ker φ) hf
  rw [RingHom.mem_ker] at hmem
  have hdvd : (p : ℤ) ∣ n := by
    have h0 : ((n : ZMod p)) = 0 := by simpa [hφ, hn] using hmem
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
  have hdvd' : p ∣ n.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd'
  omega

@[dart_ring_fact]
theorem R_193_zeroDivisors_eq : zeroDivisors R_193 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_193_idempotents_eq : idempotents R_193 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_193_nilpotents_eq : nilpotents R_193 = {0} := by
  dsimp [nilpotents]; ext x; simp

end DartLean
