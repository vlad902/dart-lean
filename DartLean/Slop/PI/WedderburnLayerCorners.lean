module

public import DartLean.Slop.RingTheorems.T_101458.Filtration
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-! # Matrix corners of a bimodule over a semisimple Artinian ring

A diagonal coordinate in a Wedderburn presentation acts as an idempotent on either side
of a bimodule. Its mixed corners are vector spaces over the corresponding division rings.
Their bases, taken over all pairs of diagonal coordinates, generate the whole left module.
-/

noncomputable section

namespace DartLean.WedderburnLayerCorners

open _root_.Cardinal
open scoped BigOperators

universe u

variable {S : Type u} [Ring S] {ι : Type} [DecidableEq ι]
variable {d : ι → ℕ} {D : ι → Type u} [∀ i, DivisionRing (D i)]
variable (e : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))

/-- A single matrix coordinate in the Wedderburn presentation. -/
def entry (i : ι) (a b : Fin (d i)) (r : D i) : S :=
  e.symm (Pi.single i (Matrix.single a b r))

@[simp] theorem entry_add (i : ι) (a b : Fin (d i)) (r s : D i) :
    entry e i a b (r+s) = entry e i a b r + entry e i a b s := by
  simp [entry, Matrix.single_add, Pi.single_add]

@[simp] theorem entry_zero (i : ι) (a b : Fin (d i)) :
    entry e i a b 0 = 0 := by simp [entry]

@[simp] theorem entry_mul (i : ι) (a b c : Fin (d i)) (r s : D i) :
    entry e i a b r * entry e i b c s = entry e i a c (r*s) := by
  apply e.injective
  simp only [entry, map_mul, RingEquiv.apply_symm_apply]
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- Sum of the diagonal idempotents in all components. -/
theorem sum_entry_one [Fintype ι] : ∑ i, ∑ a : Fin (d i), entry e i a a 1 = 1 := by
  apply e.injective
  simp only [map_sum, entry, RingEquiv.apply_symm_apply, map_one]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [Finset.sum_apply, Matrix.sum_single_one]
  · intro k _ hk
    simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hk)]
  · simp

variable (L : Type u) [AddCommGroup L] [Module S L] [Module Sᵐᵒᵖ L]
  [SMulCommClass S Sᵐᵒᵖ L]

/-- The additive subgroup fixed by the specified left and right matrix idempotents. -/
def corner (i : ι) (a : Fin (d i)) (j : ι) (b : Fin (d j)) : AddSubgroup L where
  carrier := {x | entry e i a a 1 • x = x ∧ MulOpposite.op (entry e j b b 1) • x = x}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩; exact ⟨by simp [smul_add,hx,hy],by simp [smul_add,hx',hy']⟩
  neg_mem' := by rintro x ⟨hx,hx'⟩; exact ⟨by simp [hx], by simp [hx']⟩

variable {L}

/-- The projection onto one mixed corner. -/
def project (i : ι) (a : Fin (d i)) (j : ι) (b : Fin (d j)) (x : L) :
    corner e L i a j b :=
  ⟨entry e i a a 1 • (MulOpposite.op (entry e j b b 1) • x), by
    constructor
    · simp [← mul_smul]
    · rw [← smul_comm (entry e i a a 1) (MulOpposite.op _), ← mul_smul, ← MulOpposite.op_mul]
      simp⟩

variable (L) (i : ι) (a : Fin (d i)) (j : ι) (b : Fin (d j))

instance : Module (D i) (corner e L i a j b) where
  smul r x := ⟨entry e i a a r • (x : L), by
    constructor
    · simp [← mul_smul]
    · rw [← smul_comm (entry e i a a r) (MulOpposite.op _), x.property.2]⟩
  one_smul x := Subtype.ext x.property.1
  mul_smul r s x := Subtype.ext (by
    change entry e i a a (r * s) • x.val = entry e i a a r • entry e i a a s • x.val
    simp [← mul_smul])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ _ _)
  add_smul r s x := Subtype.ext (by
    change entry e i a a (r + s) • x.val = entry e i a a r • x.val + entry e i a a s • x.val
    simp [add_smul])
  zero_smul x := Subtype.ext (by
    change entry e i a a 0 • x.val = (0 : L)
    simp)

instance : Module (D j)ᵐᵒᵖ (corner e L i a j b) where
  smul r x := ⟨MulOpposite.op (entry e j b b r.unop) • (x : L), by
    constructor
    · rw [smul_comm (entry e i a a 1) (MulOpposite.op _), x.property.1]
    · simp [← mul_smul, ← MulOpposite.op_mul]⟩
  one_smul x := Subtype.ext x.property.2
  mul_smul r s x := Subtype.ext (by
    change MulOpposite.op (entry e j b b (r * s).unop) • x.val =
      MulOpposite.op (entry e j b b r.unop) • MulOpposite.op (entry e j b b s.unop) • x.val
    simp [← mul_smul, ← MulOpposite.op_mul])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ _ _)
  add_smul r s x := Subtype.ext (by
    change MulOpposite.op (entry e j b b (r + s).unop) • x.val =
      MulOpposite.op (entry e j b b r.unop) • x.val + MulOpposite.op (entry e j b b s.unop) • x.val
    simp [add_smul])
  zero_smul x := Subtype.ext (by
    change MulOpposite.op (entry e j b b 0) • x.val = (0 : L)
    simp)

instance : SMulCommClass (D i) (D j)ᵐᵒᵖ (corner e L i a j b) :=
  ⟨fun r s x => Subtype.ext (smul_comm (entry e i a a r) (MulOpposite.op (entry e j b b s.unop)) x.val)⟩

@[simp] theorem coe_smul (r : D i) (x : corner e L i a j b) :
    ↑(r • x) = entry e i a a r • (x : L) := rfl

@[simp] theorem coe_op_smul (r : (D j)ᵐᵒᵖ) (x : corner e L i a j b) :
    ↑(r • x) = MulOpposite.op (entry e j b b r.unop) • (x : L) := rfl


/-- The mixed corner carries the indicated right action by endomorphisms of its left space. -/
def rho : D j →+* (Module.End (D i) (corner e L i a j b))ᵐᵒᵖ :=
  letI : SMulCommClass (D j)ᵐᵒᵖ (D i) (corner e L i a j b) := SMulCommClass.symm ..
  (Module.toModuleEnd (D i) (corner e L i a j b) (S := (D j)ᵐᵒᵖ)).op.comp
    (RingEquiv.opOp (D j)).toRingHom

variable {L} {i a j b}

/-- A submodule containing every corner contains the full layer. -/
theorem eq_top_of_corners [Finite ι] (N : Submodule S L)
    (h : ∀ i a j b (x : corner e L i a j b), (x : L) ∈ N) : N = ⊤ := by
  let := Fintype.ofFinite ι
  apply top_unique
  intro x _
  have hx : (∑ i, ∑ a : Fin (d i), entry e i a a 1) •
      (MulOpposite.op (∑ j, ∑ b : Fin (d j), entry e j b b 1) • x) ∈ N := by
    simp only [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
    exact N.sum_mem fun i _ => N.sum_mem fun a _ =>
      N.sum_mem fun j _ => N.sum_mem fun b _ => h j b i a (project e j b i a x)
  simpa [sum_entry_one] using hx

private def cornerBasis (L : Type u) [AddCommGroup L] [Module S L] [Module Sᵐᵒᵖ L]
    [SMulCommClass S Sᵐᵒᵖ L] (ij : (Σ i, Fin (d i)) × (Σ j, Fin (d j))) : Set L :=
  Set.range fun k =>
    ((Module.Free.chooseBasis (D ij.1.1) (corner e L ij.1.1 ij.1.2 ij.2.1 ij.2.2) k) : L)

private theorem span_cornerBasis [Finite ι] :
    Submodule.span S (⋃ ij, cornerBasis e L ij) = ⊤ := by
  classical
  let N := Submodule.span S (⋃ ij, cornerBasis e L ij)
  refine eq_top_of_corners e N fun i a j b x => ?_
  let U : Submodule (D i) (corner e L i a j b) :=
    { carrier := {z | (z : L) ∈ N}
      zero_mem' := N.zero_mem
      add_mem' := fun hy hz => N.add_mem hy hz
      smul_mem' := fun r _ hz => N.smul_mem (entry e i a a r) hz }
  let basis := Module.Free.chooseBasis (D i) (corner e L i a j b)
  have hr : Set.range basis ⊆ U := by
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨(⟨i,a⟩,⟨j,b⟩),⟨k,rfl⟩⟩)
  have htop := Submodule.span_le.mpr hr
  rw [basis.span_eq] at htop
  exact htop (Submodule.mem_top : x ∈ ⊤)

variable (L)

/-- Finite-dimensional mixed corners give a finite generating set for the whole layer. -/
theorem finite_of_finite_corners [Finite ι]
    (h : ∀ i a j b, Module.Finite (D i) (corner e L i a j b)) : Module.Finite S L := by
  classical
  have hfin (ij) : (cornerBasis e L ij).Finite := by
    let := h ij.1.1 ij.1.2 ij.2.1 ij.2.2
    exact Set.finite_range _
  exact ⟨Submodule.fg_def.mpr
    ⟨_,Set.finite_iUnion hfin,span_cornerBasis e⟩⟩

/-- A uniform bound on corner ranks bounds the number of generators of every submodule. -/
theorem boundedGenerators [Finite ι] [IsSemisimpleModule S L] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hrank : ∀ i a j b, Module.rank (D i) (corner e L i a j b) ≤ κ) :
    SemiprimaryPIFiltration.BoundedGenerators S L κ := by
  classical
  let B : Set L := ⋃ ij, cornerBasis e L ij
  have hB : #B ≤ κ := by
    have hu := Cardinal.mk_iUnion_le_lift (cornerBasis e L)
    simp only [Cardinal.lift_uzero] at hu
    refine hu.trans ?_
    have h1 : Cardinal.lift.{u} #((Σ i, Fin (d i)) × (Σ j, Fin (d j))) ≤ κ := by
      apply le_trans _ hκ
      rw [← Cardinal.lift_aleph0.{u, 0}]
      exact Cardinal.lift_le.mpr Cardinal.mk_lt_aleph0.le
    have h2 : (⨆ ij, #(cornerBasis e L ij)) ≤ κ := by
      refine ciSup_le' fun ij => Cardinal.mk_range_le.trans ?_
      rw [← Module.Free.rank_eq_card_chooseBasisIndex]
      exact hrank _ _ _ _
    exact (mul_le_mul' h1 h2).trans (Cardinal.mul_eq_self hκ).le
  intro N
  obtain ⟨Q,hQ⟩ := exists_isCompl N
  let p := N.projection Q hQ
  refine ⟨p '' B, ?_, Cardinal.mk_image_le.trans hB, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact (N.projectionOnto Q hQ x).property
  · rw [← Submodule.map_span, show Submodule.span S B = ⊤ from span_cornerBasis e,
        Submodule.map_top]
    exact Submodule.range_projection hQ

end DartLean.WedderburnLayerCorners
