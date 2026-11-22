module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_119.NormalForm
public import DartLean.Slop.Rings.R_70.Def

@[expose] public section

namespace DartLean

namespace RR_50Aux

open R_119

theorem toeplitz_algebraMap (r : ℚ) : Toeplitz_70 (algebraMap ℚ (E_70 ℚ) r) :=
  ⟨0, fun i j _ => by simp [entry_70, e_70, Module.algebraMap_end_apply, Finsupp.single_apply]⟩

theorem toeplitz_shiftL : Toeplitz_70 (shiftL : E_70 ℚ) :=
  ⟨0, fun i j _ => by
    rcases j with _ | j <;>
      simp [entry_70, e_70, shiftL, Finsupp.linearCombination_single, Finsupp.single_apply]⟩

theorem toeplitz_shiftR : Toeplitz_70 (shiftR : E_70 ℚ) :=
  ⟨0, fun i j _ => by
    simp [entry_70, e_70, shiftR, Finsupp.linearCombination_single, Finsupp.single_apply]⟩

/-- Every Toeplitz operator `rep z` lies in Bergman's ring. -/
theorem rep_mem (z : R_119) : rep z ∈ R_70sub ℚ := by
  obtain ⟨t, rfl⟩ := mk_surjective z
  rw [rep_mk]
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact toeplitz_algebraMap r
  | grade1 i =>
    fin_cases i
    · exact (repFree_X0 ▸ toeplitz_shiftL :)
    · exact (repFree_Y0 ▸ toeplitz_shiftR :)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The Toeplitz representation, corestricted to `R_70`. -/
noncomputable def embed : R_119 →+* R_70 :=
  (rep : R_119 →+* E_70 ℚ).codRestrict (R_70sub ℚ) rep_mem

theorem embed_injective : Function.Injective embed := fun z w h => by
  have h' : rep z = rep w := congrArg Subtype.val h
  exact sub_eq_zero.mp (R_119.NF.rep_eq_zero (by rw [map_sub, h', sub_self]))

end RR_50Aux

/-- `RINGRELATION_000050`: `RING_000119` (the Toeplitz–Jacobson algebra) `SUBRING_OF`
`RING_000070` (Bergman's exchange ring that isn't clean). The faithful shift representation
`x ↦ L`, `y ↦ R` on `ℕ →₀ ℚ` (`R_119.NF.rep_eq_zero`) lands in the eventually-Toeplitz
operators, since `L`, `R` and the scalars do. -/
@[dart_ring_rel]
theorem RR_50 : SubringOf R_119 R_70 := ⟨RR_50Aux.embed, RR_50Aux.embed_injective⟩

end DartLean
