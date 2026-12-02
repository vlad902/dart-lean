module

public import DartLean.Slop.BaerStar.Cardinality
public import DartLean.Slop.Rings.R_162.RankCompletion
public import Mathlib.Analysis.Complex.Cardinality

@[expose] public section

/-! # Cardinality of the maximal quotient ring of a finite AW*-factor -/

namespace DartLean

open Cardinal

universe u

/-- The maximal right quotient ring has the same cardinality as its AW*-factor. -/
@[dart_ring_fact]
theorem R_162_card_eq (prm : R_162.Param.{u}) : #(R_162 prm) = #prm.S :=
  (mk_congr prm.hatEquiv.toEquiv).symm.trans prm.baerDimData.mk_hat

/-- Every parameter algebra contains a faithful copy of the complex scalars. -/
theorem R_162.Param.continuum_le_card (prm : R_162.Param.{u}) : 𝔠 ≤ #prm.S := by
  simpa only [mk_complex, lift_continuum, lift_uzero] using
    (lift_mk_le_lift_mk_of_injective (FaithfulSMul.algebraMap_injective ℂ prm.S))

private theorem countable_finitaryPerm (α : Type*) [Countable α] : Countable (finitaryPerm α) := by
  classical
  let graph (σ : finitaryPerm α) : Finset (α × α) :=
    σ.property.toFinset.image fun a => (a, σ.val a)
  refine Function.Injective.countable (f := graph) fun σ τ h => Subtype.ext (Equiv.ext fun a => ?_)
  have graph_mem (π : finitaryPerm α) (b : α) :
      (a, b) ∈ graph π ↔ π.val a ≠ a ∧ π.val a = b := by
    have hmem : a ∈ π.property.toFinset ↔ π.val a ≠ a := by
      exact Set.Finite.mem_toFinset (s := {x | π.val x ≠ x}) π.property
    simp [graph, hmem, and_comm]
  by_cases hs : σ.val a = a
  · by_contra hn
    have ht : (a, τ.val a) ∈ graph τ := (graph_mem τ _).2 ⟨fun e => hn (hs.trans e.symm), rfl⟩
    rw [← h] at ht
    exact (graph_mem σ _).1 ht |>.1 hs
  · have ht : (a, σ.val a) ∈ graph σ := (graph_mem σ _).2 ⟨hs, rfl⟩
    rw [h] at ht
    exact ((graph_mem τ _).1 ht).2.symm

/-- The countable finitary-permutation group gives a parameter of cardinality continuum. -/
theorem R_162.exists_param_card_eq_continuum :
    ∃ prm : R_162.Param.{u}, #(R_162 prm) = 𝔠 := by
  let G := finitaryPerm (ULift.{u} ℕ)
  obtain ⟨hnt, haw, hfactor, hfinite, hII⟩ :=
    GroupVNA.rightCommutant_typeII1 (G := G) (fun k hk => finitaryPerm_icc k hk)
      finitaryPerm_finite_subgroups
  let prm : R_162.Param.{u} :=
    ⟨GroupVNA.rightCommutant G, haw, hfactor, hfinite, hII⟩
  refine ⟨prm, ?_⟩
  rw [R_162_card_eq]
  refine le_antisymm ?_ prm.continuum_le_card
  have : Countable G := countable_finitaryPerm _
  let coefficients (x : GroupVNA.rightCommutant G) : G → ℂ :=
    fun g => x.val (GroupVNA.δ 1) g
  have hi : Function.Injective coefficients := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply GroupVNA.eq_zero_of_apply_δ_one ((GroupVNA.rightCommutant G).sub_mem x.property y.property)
    ext g
    exact sub_eq_zero.mpr (congrFun h g)
  calc
    #prm.S ≤ #(G → ℂ) := mk_le_of_injective (f := coefficients) hi
    _ = 𝔠 ^ #G := by rw [mk_arrow, mk_complex, lift_continuum, lift_uzero]
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left (aleph0_pos.trans_le aleph0_le_continuum).ne'
      (mk_le_aleph0 (α := G))
    _ = 𝔠 := continuum_power_aleph0

end DartLean
