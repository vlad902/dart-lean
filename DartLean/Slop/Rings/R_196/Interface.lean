module

public import DartLean.Slop.Rings.R_196.Atom
public import DartLean.Slop.Rings.R_196.CramerW
public import DartLean.Slop.Rings.R_196.Units

@[expose] public section

/-! # `R_196`: interface for the embedding `W = V ⊔ V ↪ 𝔉` and the unit lemma

Every input to `RING_000196`/`RING_000197` is **stated** here, and each statement is proved in
its stream's file.  Each stream's file does **not** import this one.
This file just references those files, so downstream files (`Def.lean`, the `P_*` files) import
this file only.

| statement | stream | proof file |
|---|---|---|
| `DartLean.FreeField.R196.Atom.isFull_Xmat`, `DartLean.FreeField.R196.Atom.isFull_Xmat'` | A (generic matrix atom) | `Atom.lean` |
| `DartLean.FreeField.R196.Atom.Xmat_atom`, `DartLean.FreeField.R196.Atom.Xmat'_atom` | A | `Atom.lean` |
| `DartLean.FreeField.R196.Partition.factorInverting_fromBlocks_upper` | B (partition lemma) | `Partition.lean` |
| `exists_dvalMap_W` | D (Cramer for `W`) | `CramerW.lean` |
| `eq_algebraMap_of_isUnit_toW` | C (units of `W`) | `Units.lean` |

Derived here: `ιW_injective` (the embedding) and `isDomain_W`.
-/

open Matrix

namespace DartLean.FreeField.R196

/-! ## Stream A: the generic `2 × 2` matrices -/

/-! ## Stream B: the partition lemma -/

/-! ## Stream D: Cramer's rule for `W` -/

/-- (A1) Every element of `W` is the value of a display over `A` whose denominator is full and
factor-inverting for `A → W` (Cohn *FIR* Thm 7.1.2, with the denominators tracked). -/
theorem exists_dvalMap_W (p : W) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι A8) (u x : ι → A8) (a : A8),
      IsFullG M ∧ FactorInverting toW M ∧ p = dvalMap toW M u x a :=
  CramerW.exists_dvalMap_W_of DartLean.FreeField.R196.Atom.isFull_Xmat DartLean.FreeField.R196.Atom.isFull_Xmat' DartLean.FreeField.R196.Atom.Xmat_atom DartLean.FreeField.R196.Atom.Xmat'_atom p

/-! ## The embedding (derived) -/

/-- **`W = V ⊔ V` embeds in the free field `𝔉 = FullLoc A`.** -/
theorem ιW_injective : Function.Injective (ιW DartLean.FreeField.R196.Atom.isFull_Xmat DartLean.FreeField.R196.Atom.isFull_Xmat') :=
  ιW_injective_of_cramer _ _ fun p => by
    obtain ⟨ι, _, _, M, u, x, a, -, hM, rfl⟩ := exists_dvalMap_W p
    exact ⟨ι, inferInstance, inferInstance, M, u, x, a, hM, rfl⟩

/-- `W` is a domain, as a subring of the division ring `𝔉`. -/
theorem isDomain_W : IsDomain W := by
  let _ := fullLocDivisionRing (R := A8)
  exact Function.Injective.isDomain (ιW DartLean.FreeField.R196.Atom.isFull_Xmat DartLean.FreeField.R196.Atom.isFull_Xmat') ιW_injective

instance : IsDomain W := isDomain_W

/-! ## Stream C: units -/

/-- The only elements of `A` that become units in `W` are the nonzero scalars (Cohn *SFC*
Prop 5.3.4 for `V ⊔ V`; proved via a Laurent grading of `W` and Cohn's valuation on `V_{2,2}`). Menal uses this to show `R_196` is classical. -/
theorem eq_algebraMap_of_isUnit_toW {f : A8} (hf : IsUnit (toW f)) :
    ∃ c : ℚ, c ≠ 0 ∧ f = algebraMap ℚ A8 c :=
  Units.eq_algebraMap_of_isUnit_toW_of_isDomain isDomain_W
    (Units.toW_injective_of_isFull DartLean.FreeField.R196.Atom.isFull_Xmat DartLean.FreeField.R196.Atom.isFull_Xmat') hf

end DartLean.FreeField.R196
