module

public import DartLean.Slop.RingTheorems.T_100853
public import DartLean.Slop.Radicals.PrimeRadicalOp
public import DartLean.Slop.Injectivity.FIAccQF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101319` — right FI-injective ∧ ACC on left annihilators ∧ PI ⟹ QF

**Citation.**  No published source is known.

Proof.
* **PI ∧ ACC on left annihilators ⟹ the prime radical `B` is nilpotent**
  (`PIPrimeRadical.isNilpotent_primeRadical`).  This is Herstein–Small's theorem (I. N. Herstein,
  L. Small, *Nil rings satisfying certain chain conditions: an addendum*, Canad. J. Math. 18
  (1966) 300–302, Theorem 1) applied to `B` instead of `J(R)` as in `T_100853`: `B` is locally
  nilpotent, `P_51` gives a multilinear identity with a unit coefficient, and the relative-
  annihilator engine `HSNilPI.exists_PJ_subset` (run in `Rᵐᵒᵖ`) makes all products of a fixed
  length of elements of `B` vanish; `FisherNil.isNilpotent_of_isLeftTNilpotent` concludes.
  No FI-injectivity is used in this step.
* **Base ∧ `B` nilpotent ⟹ QF** (`FIAccQF.P_19_of_isNilpotent_primeRadical`): the base gives
  finite right uniform dimension, so `J · l(B) = 0` (`FIGoldieNil.jacobson_mul_eq_zero`), `J` is
  nilpotent, and `FIAccQF.P_19_of_P_21` finishes (right perfect ⟹ essential, finitely generated
  left socle ⟹ finite left uniform dimension ⟹ `T_101315`). -/

namespace PIPrimeRadical

open HSNilPI MulOpposite

variable {R : Type u} [Ring R]

/-- **PI ∧ ACC on left annihilators ⟹ the prime radical is nilpotent** (Herstein–Small 1966,
Theorem 1, applied to the prime radical). -/
theorem isNilpotent_primeRadical (hpi : P_51 R) (hacc : P_89.left R) :
    IsNilpotent (primeRadical R).asIdeal := by
  classical
  set J : TwoSidedIdeal Rᵐᵒᵖ := primeRadical Rᵐᵒᵖ with hJdef
  have hmemJ : ∀ x : R, op x ∈ J ↔ x ∈ (primeRadical R).asIdeal := fun x => by
    rw [hJdef, TwoSidedIdeal.mem_asIdeal]
    exact op_mem_primeRadical_op_iff
  have hpi' : P_51 Rᵐᵒᵖ := P_51.symmetric hpi
  obtain ⟨d, c, hc, hid⟩ := P51.Regev.exists_perm_identity hpi'
  have hloc : LocNil J := by
    intro S hS
    obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical S.finite_toSet
      fun x hx => hS hx
    refine ⟨q, fun l hl hlS => hq _ ?_⟩
    rw [← hl]
    exact MarkovMaxPICore.list_prod_mem_pow l fun x hx => hlS x hx
  obtain ⟨n, hn⟩ := exists_PJ_subset hc hid hloc (dccL_of_accR (accR_op hacc J))
  have hprod : ∀ (k : ℕ) (g : ℕ → R), (∀ i, g i ∈ (primeRadical R).asIdeal) →
      op (List.ofFn fun i : Fin (k + 1) => g i).prod ∈ PJ J k := by
    intro k
    induction k with
    | zero => intro g hg; simpa [PJ] using (hmemJ (g 0)).mpr (hg 0)
    | succ k ih =>
      intro g hg
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        op_mul]
      refine ⟨op (g (k + 1)), (hmemJ _).mpr (hg _), _, ?_, rfl⟩
      simpa using ih g hg
  have hT : IsLeftTNilpotent (primeRadical R).asIdeal := by
    intro g hg
    refine ⟨n, ?_⟩
    have : _ ∈ (⊥ : TwoSidedIdeal Rᵐᵒᵖ) := hn (hprod n g hg)
    rw [TwoSidedIdeal.mem_bot] at this
    exact op_injective (by simpa using this)
  exact FisherNil.isNilpotent_of_isLeftTNilpotent hacc _ hT

end PIPrimeRadical

variable {R : Type u} [Ring R]

/-- **T_101319**: right FI-injective ∧ ACC on left annihilators ∧ PI ⟹ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101319 : P_108.right R ∧ P_89.left R ∧ P_51 R → P_19 R :=
  fun ⟨h108, h89, hpi⟩ => FIAccQF.P_19_of_isNilpotent_primeRadical h108 h89
    (PIPrimeRadical.isNilpotent_primeRadical hpi h89)

/-- Mirror of `T_101319`: left FI-injective ∧ ACC on right annihilators ∧ PI ⟹ QF. -/
theorem T_101319_left : P_108.left R ∧ P_89.right R ∧ P_51 R → P_19 R := fun ⟨h108, h89, hpi⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_19).mpr
    (T_101319 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h108,
      (RingProperty.right_iff_left_op R).mp h89, P_51.symmetric hpi⟩)

end DartLean
