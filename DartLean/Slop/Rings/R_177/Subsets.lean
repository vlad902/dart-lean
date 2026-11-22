module

public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_177_jacobson_eq : Ring.jacobson R_177 = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  by_contra hf0
  have hex : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (funext h)
  obtain ⟨i, hi⟩ := hex
  have hsurj : Function.Surjective (Pi.evalRingHom (fun _ : ℕ => ℚ) i) :=
    fun x => ⟨fun _ => x, rfl⟩
  have hmax : (RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ℚ) i)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have hle := Ring.jacobson_le_of_isMaximal
    (RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ℚ) i)) hf
  rw [RingHom.mem_ker] at hle
  exact hi hle

@[dart_ring_fact]
theorem R_177_nilpotents_eq : nilpotents R_177 = {0} := by
  dsimp [nilpotents]
  ext f
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => h ▸ IsNilpotent.zero⟩
  funext i
  have hi : (f i) ^ n = (0 : ℚ) := congrFun hn i
  rcases eq_or_ne n 0 with hn0 | hn0
  · subst hn0; simp at hi
  · exact (pow_eq_zero_iff (M₀ := ℚ) hn0).mp hi


/-- DART's `SUBSET_000008` (left socle) for `RING_000177 = ∏ ℚ`: `⊕ ℚ`, the finitely supported
sequences (`PiSocle.socle_eq_finsupp_inf_pi`, with `soc(ℚ) = ℚ`). -/
@[dart_ring_fact]
theorem R_177_socle_eq : Ring.socle R_177 = PiSocle.finsuppIdeal (R := fun _ : ℕ => ℚ) := by
  have hQ : Ring.socle ℚ = ⊤ := (socle_eq_top_iff_isSemisimpleRing ℚ).mpr inferInstance
  have h := PiSocle.socle_eq_finsupp_inf_pi (R := fun _ : ℕ => ℚ)
  simp only [hQ] at h
  rw [show Ideal.pi (fun _ : ℕ => (⊤ : Ideal ℚ)) = ⊤ from
    eq_top_iff.mpr fun x _ => (Ideal.mem_pi _ _).mpr fun _ => Submodule.mem_top, inf_top_eq] at h
  exact h

/-- DART's `SUBSET_000007` (right socle) for `RING_000177`: `R_177` is commutative, so the right
socle is the `op`-image of `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_177_socle_op_eq :
    Ring.socle R_177ᵐᵒᵖ =
      (PiSocle.finsuppIdeal (R := fun _ : ℕ => ℚ)).map
        (RingEquiv.toOpposite R_177 : R_177 →+* R_177ᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, R_177_socle_eq]

/-- The idempotents of `∏_ℕ ℚ` are the `0/1` sequences. -/
theorem R_177_mem_idempotents_iff (f : R_177) :
    f ∈ idempotents R_177 ↔ ∀ i, f i = 0 ∨ f i = 1 :=
  isIdempotentElem_pi_iff (A := fun _ : ℕ => ℚ)

/-- `idempotents R_177` as a set (`R_177_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_177_idempotents_eq :
    (idempotents R_177 : Set R_177) = {f : R_177 | ∀ i, f i = 0 ∨ f i = 1} :=
  Set.ext fun y => R_177_mem_idempotents_iff (f := y)

@[dart_ring_fact]
theorem R_177_units_eq : units R_177 = {x | ∀ i, x i ≠ 0} := by
  ext x
  have := mem_units_pi_iff (A := fun _ : ℕ => ℚ) (x := x)
  simpa [isUnit_iff_ne_zero] using this

@[dart_ring_fact]
theorem R_177_zeroDivisors_eq : zeroDivisors R_177 = {x | ∃ i, x i = 0} := by
  ext x
  have := mem_zeroDivisors_pi_iff (A := fun _ : ℕ => ℚ) (x := x)
  refine this.trans ?_
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

end DartLean
