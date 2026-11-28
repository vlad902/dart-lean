module

public import DartLean.Slop.PI.WedderburnLayerCorners
public import DartLean.Slop.RingTheorems.T_101458.Column

@[expose] public section

namespace DartLean.SemiprimarySICornerDualMatrix

open WedderburnLayerCorners

universe u
variable {S : Type u} [Ring S] {n : ℕ}
variable {d : Fin n → ℕ} {D : Fin n → Type u} [∀ i, DivisionRing (D i)]
variable (e : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))

private theorem entry_mul_eq_sum (i : Fin n) (a h : Fin (d i)) (s : S) :
    entry e i a h 1 * s = ∑ t, entry e i a t ((e s i) h t) := by
  classical
  apply e.injective
  simp only [map_mul, map_sum, entry, RingEquiv.apply_symm_apply]
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Pi.mul_apply, Pi.single_eq_same, Finset.sum_apply]
    ext p q
    by_cases hp : p = a
    · subst p
      simp [Matrix.single_apply, Matrix.sum_apply]
    · simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hp, Matrix.sum_apply,
        Ne.symm hp]
  · simp [Finset.sum_apply, Pi.single_eq_of_ne hk]

variable {L : Type u} [AddCommGroup L] [Module S L] [Module Sᵐᵒᵖ L]
  [SMulCommClass S Sᵐᵒᵖ L]
variable (i : Fin n) (a : Fin (d i)) (j : Fin n) (b : Fin (d j))

/-- Move a source row to row `a` and project onto the chosen right column. -/
def row (h : Fin (d i)) (x : L) : corner e L i a j b :=
  ⟨entry e i a h 1 • (MulOpposite.op (entry e j b b 1) • x), by
    constructor
    · simp [← mul_smul]
    · rw [← smul_comm (entry e i a h 1) (MulOpposite.op _), ← mul_smul,
        ← MulOpposite.op_mul]
      simp⟩

private theorem row_smul (h : Fin (d i)) (s : S) (x : L) :
    row e i a j b h (s • x) = ∑ t, (e s i h t) • row e i a j b t x := by
  apply Subtype.ext
  change _ = (corner e L i a j b).subtype (∑ t, _)
  rw [map_sum]
  simp only [row, AddSubgroup.subtype_apply, coe_smul]
  rw [← smul_comm s, ← mul_smul, entry_mul_eq_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  simp [← mul_smul]

/-- A functional on a diagonal corner extends to a column-valued map on the bimodule. -/
noncomputable def extend (f : corner e L i a j b →ₗ[D i] D i) :
    L →ₗ[S] WedderburnColumn.Column e i where
    toFun := fun x (h : Fin (d i)) => f (row e i a j b h x)
    map_add' := fun x y => by
      funext h
      change f _ = f _ + f _
      rw [← map_add]
      congr 1
      apply Subtype.ext
      simp [row, smul_add]
    map_smul' := fun s x => by
      funext h
      change f (row e i a j b h (s • x)) =
        ∑ t, (e s i h t) • f (row e i a j b t x)
      simp [row_smul]

theorem extend_apply (f : corner e L i a j b →ₗ[D i] D i) (x : corner e L i a j b) :
    extend e i a j b f x.val a = f x := by
  change f _ = f _
  congr 1
  apply Subtype.ext
  change entry e i a a 1 • (MulOpposite.op _ • x.val) = x.val
  rw [x.property.2, x.property.1]

end DartLean.SemiprimarySICornerDualMatrix
