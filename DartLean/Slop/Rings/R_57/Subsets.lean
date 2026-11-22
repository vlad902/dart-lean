module

public import DartLean.Slop.Rings.R_57.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_57_units_eq : units R_57 = {x | ∀ i, x i = 1} := by
  ext x
  have := mem_units_pi_iff (A := fun _ : ℕ => ZMod 2) (x := x)
  refine this.trans (forall_congr' fun i => ?_)
  generalize x i = a
  revert a; decide

@[dart_ring_fact]
theorem R_57_zeroDivisors_eq : zeroDivisors R_57 = {x | ∃ i, x i = 0} := by
  ext x
  have := mem_zeroDivisors_pi_iff (A := fun _ : ℕ => ZMod 2) (x := x)
  refine this.trans ?_
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

/-- `SUBSET_000008` (left socle) for `RING_000057 = ∏ 𝔽₂`: `⊕ 𝔽₂`, the finitely supported
sequences (`PiSocle.socle_eq_finsupp_inf_pi`, with `soc(𝔽₂) = 𝔽₂`). -/
@[dart_ring_fact]
theorem R_57_socle_eq : Ring.socle R_57 = PiSocle.finsuppIdeal (R := fun _ : ℕ => ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hQ : Ring.socle (ZMod 2) = ⊤ := (socle_eq_top_iff_isSemisimpleRing (ZMod 2)).mpr inferInstance
  have h := PiSocle.socle_eq_finsupp_inf_pi (R := fun _ : ℕ => ZMod 2)
  simp only [hQ] at h
  rw [show Ideal.pi (fun _ : ℕ => (⊤ : Ideal (ZMod 2))) = ⊤ from
    eq_top_iff.mpr fun x _ => (Ideal.mem_pi _ _).mpr fun _ => Submodule.mem_top, inf_top_eq] at h
  exact h

/-- The right socle of the commutative ring `R_57`, read off the left one (`R_57_socle_eq`). -/
@[dart_ring_fact]
theorem R_57_socle_op_eq :
    (Ring.socle R_57ᵐᵒᵖ : Set R_57ᵐᵒᵖ) = MulOpposite.op ''
      SetLike.coe (show Ideal R_57 from PiSocle.finsuppIdeal (R := fun _ : ℕ => ZMod 2)) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_57_socle_eq))

end DartLean
