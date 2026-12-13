module

public import DartLean.Slop.RingTheorems.T_100853
public import DartLean.Slop.NCAdicCompletion.Op

@[expose] public section

/-! # Nilpotence of the prime radical under PI and annihilator ACC

The relative form of Herstein–Small's theorem applies to the prime radical, which
is locally nilpotent, independently of whether the Jacobson radical is nil.
-/

namespace DartLean
namespace HSNilPI

open MulOpposite

/-- In a PI ring with ACC on left annihilators the prime radical is nilpotent. -/
theorem isNilpotent_primeRadical_of_left {R : Type*} [Ring R]
    (hpi : P_51 R) (hacc : P_89.left R) :
    IsNilpotent (primeRadical R).asIdeal := by
  classical
  let J := (NCAdicCompletion.opIdeal' (primeRadical R).asIdeal).toTwoSided
  have hmemJ (x : R) : op x ∈ J ↔ x ∈ (primeRadical R).asIdeal := by
    exact Ideal.mem_toTwoSided.trans NCAdicCompletion.mem_opIdeal'
  obtain ⟨d, c, hc, hid⟩ := P51.Regev.exists_perm_identity (P_51.symmetric hpi)
  have hloc : LocNil J := by
    intro S hS
    obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical S.finite_toSet
      (fun x hx => PISemiprimeNil.mem_primeRadical_of_mul_left_closed (P_51.symmetric hpi)
        (fun a ha y => J.mul_mem_left y a ha)
        (fun a ha => isNilpotent_op.mpr
          (isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp
            ((hmemJ a.unop).mp (by simpa using ha))))) x (hS hx))
    refine ⟨q, fun l hl hlS => hq _ ?_⟩
    rw [← hl]
    exact MarkovMaxPICore.list_prod_mem_pow l fun x hx => hlS x hx
  obtain ⟨n, hn⟩ := exists_PJ_subset hc hid hloc (dccL_of_accR (accR_op hacc J))
  have hprod (g : ℕ → R) (hg : ∀ i, g i ∈ (primeRadical R).asIdeal) (k : ℕ) :
      op (List.ofFn fun i : Fin (k + 1) => g i).prod ∈ PJ J k := by
    induction k with
    | zero => simpa [PJ] using (hmemJ (g 0)).mpr (hg 0)
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, op_mul]
      refine ⟨op (g (k + 1)), (hmemJ _).mpr (hg _), _, ?_, rfl⟩
      simpa using ih
  apply FisherNil.isNilpotent_of_isLeftTNilpotent hacc
  refine isLeftTNilpotent_of_forall_ofFn fun g hg => ?_
  refine ⟨n, ?_⟩
  have hz : _ ∈ (⊥ : TwoSidedIdeal Rᵐᵒᵖ) := hn (hprod g hg n)
  exact op_injective (by simpa using hz)

end HSNilPI
end DartLean
