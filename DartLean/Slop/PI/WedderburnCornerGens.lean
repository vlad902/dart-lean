module

public import DartLean.Slop.PI.MixedDivisionLayerCount
public import DartLean.Slop.PI.WedderburnLayerCorners
public import DartLean.Slop.PI.SemiprimarySICornerDualMatrix

@[expose] public section

/-! # Restriction of right-translate generators to a matrix corner

In a Wedderburn block only one matrix row contributes to the translate of a vector
fixed by a diagonal matrix unit on the right. Restricting a global generator and
its finitely many matrix-unit translates therefore suffices to generate the full
corner dual under its right division ring.
-/

noncomputable section

namespace DartLean.WedderburnCornerGens

open _root_.Cardinal WedderburnLayerCorners

universe u

variable {S : Type u} [Ring S] {ι : Type} [DecidableEq ι]
variable {d : ι → ℕ} {D : ι → Type u} [∀ i, DivisionRing (D i)]
variable (e : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))

/-- Multiplication on the left by a diagonal matrix unit selects one row. -/
theorem row_expansion (j : ι) (b : Fin (d j)) (s : S) :
    entry e j b b 1 * s = ∑ v, entry e j b v (e s j b v) := by
  apply e.injective
  simp only [entry, map_mul, map_sum, RingEquiv.apply_symm_apply]
  funext k
  by_cases hk : k = j
  · subst k
    simp only [Pi.mul_apply, Pi.single_eq_same, Finset.sum_apply]
    ext c v
    by_cases hc : c = b
    · subst c
      rw [Matrix.single_mul_apply_same]
      simp [Matrix.single]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hc]
      simp [Matrix.single, Ne.symm hc]
  · simp [Pi.single_eq_of_ne hk, Finset.sum_apply]

variable {L : Type u} [AddCommGroup L] [Module S L] [Module Sᵐᵒᵖ L]
    [SMulCommClass S Sᵐᵒᵖ L]
variable (i : ι) (a : Fin (d i)) (j : ι) (b : Fin (d j))

variable {A : Type u} [AddCommGroup A]

/-- A small generating family for the global dual restricts to a small generating family
for the corner dual. The map `res` takes a coordinate of the restricted global functional,
and `right` acts by precomposition with right scalar multiplication. -/
theorem exists_small_gens {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (res : A →+ (corner e L i a j b →ₗ[D i] D i)) (hsur : Function.Surjective res)
    (right : A → S → A) (eval : A → L →+ D i)
    (heval : ∀ g s (x : corner e L i a j b),
      res (right g s) x = eval g (MulOpposite.op s • (x : L)))
    {G : Set A} (hGc : #G ≤ κ)
    (hG : ∀ f, f ∈ AddSubgroup.closure {p | ∃ g ∈ G, ∃ s, p = right g s}) :
    ∃ H : Set (corner e L i a j b →ₗ[D i] D i), #H ≤ κ ∧
      ∀ f, f ∈ AddSubgroup.closure (MixedDivisionLayerCount.gens (rho e L i a j b) H) := by
  classical
  let unitTranslate (p : G × Fin (d j)) := res (right p.1 (entry e j b p.2 1))
  let H := Set.range unitTranslate
  refine ⟨H, (mk_range_le (f := unitTranslate)).trans ?_, ?_⟩
  · simpa only [mk_prod, lift_uzero, lift_mk_fin] using
      (mul_le_mul' hGc ((natCast_lt_aleph0 : ((d j : ℕ) : Cardinal.{u}) < ℵ₀).le.trans hκ)).trans_eq (mul_eq_self hκ)
  intro f
  obtain ⟨f, rfl⟩ := hsur f
  let W := AddSubgroup.closure (MixedDivisionLayerCount.gens (rho e L i a j b) H)
  change res f ∈ W
  induction hG f using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa using W.add_mem hx hy
  | neg x _ hx => simpa using W.neg_mem hx
  | mem p hp =>
    obtain ⟨g, hg, s, rfl⟩ := hp
    let term (v : Fin (d j)) :=
      unitTranslate (⟨g, hg⟩, v) ∘ₗ MixedDivisionLayerCount.act (rho e L i a j b) (e s j b v)
    have hterms (v) : term v ∈ W :=
      AddSubgroup.subset_closure ⟨_, ⟨(⟨g,hg⟩, v),rfl⟩, _, rfl⟩
    suffices res (right g s) = ∑ v, term v by rw [this]; exact W.sum_mem fun v _ => hterms v
    ext x
    rw [heval, LinearMap.sum_apply]
    change eval g (MulOpposite.op s • (x : L)) =
      ∑ v, res (right g (entry e j b v 1)) (MulOpposite.op (e s j b v) • x)
    simp_rw [heval, coe_op_smul, ← mul_smul, ← MulOpposite.op_mul, entry_mul, mul_one]
    conv_lhs => rw [← x.property.2, ← mul_smul, ← MulOpposite.op_mul, row_expansion]
    simp [Finset.sum_smul]

section Column

variable {n : ℕ} {d : Fin n → ℕ} {D : Fin n → Type u} [∀ i, DivisionRing (D i)]
variable (e : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))
variable (i : Fin n) (a : Fin (d i)) (j : Fin n) (b : Fin (d j))

/-- Restrict to a corner and read the one surviving column coordinate. -/
def res : (L →ₗ[S] WedderburnColumn.Column e i) →+
    (corner e L i a j b →ₗ[D i] D i) where
  toFun f := {
    toFun := fun x => f x.val a
    map_add' := fun x y => by change f (x.val + y.val) a = _; rw [map_add]; rfl
    map_smul' := fun r x => by
      change f (entry e i a a r • x.val) a = r * f x.val a
      rw [map_smul, WedderburnColumn.smul_apply]
      simp [entry, Matrix.single_apply] }
  map_zero' := rfl
  map_add' _ _ := rfl

theorem res_surjective : Function.Surjective (res e (L := L) i a j b) := by
  intro f
  exact ⟨SemiprimarySICornerDualMatrix.extend e i a j b f,
    LinearMap.ext (SemiprimarySICornerDualMatrix.extend_apply e i a j b f)⟩

end Column

end DartLean.WedderburnCornerGens
