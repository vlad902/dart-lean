module

public import DartLean.Slop.Matrix.MatrixColumnLength
public import DartLean.Slop.Modules.SimpleModuleSurjectiveScalars
public import DartLean.Slop.PI.SemiprimarySICornerDual
public import DartLean.Slop.RingTheorems.T_100139
public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.RingTheorems.T_101458.Filtration

@[expose] public section

/-! # A Wedderburn column as a simple module over the original ring -/

namespace DartLean.WedderburnColumn

universe u

variable {S : Type u} [Ring S] {n : ℕ} {D : Fin n → Type u} [∀ i, DivisionRing (D i)]
    {d : Fin n → ℕ} (e : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) (i : Fin n)

/-- Column vectors in the `i`-th Wedderburn block with scalars restricted along `e`. -/
def Column (_ : S ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) (i : Fin n) :=
  Fin (d i) → D i

instance : AddCommGroup (Column e i) := inferInstanceAs (AddCommGroup (Fin (d i) → D i))

instance : Module S (Column e i) :=
  Module.compHom (Fin (d i) → D i) ((Pi.evalRingHom _ i).comp e.toRingHom)

theorem smul_apply (s : S) (y : Column e i) (a : Fin (d i)) :
    (s • y) a = ∑ b, e s i a b * y b := instColumnModule_smul_apply _ _ _

theorem simple [NeZero (d i)] : IsSimpleModule S (Column e i) := by
  let f := (Pi.evalRingHom _ i).comp e.toRingHom
  let : Module (Matrix (Fin (d i)) (Fin (d i)) (D i)) (Column e i) := instColumnModule
  exact isSimpleModule_of_surjective_smul f ((Function.surjective_eval i).comp e.surjective)
    (fun _ _ => rfl) isSimpleModule_matrixModule_pi

open SemiprimaryLayerDual

variable {R : Type u} [Ring R]
    (q : K R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))

instance originalModule : Module R (Column q i) :=
  Module.compHom (Column q i) (Ideal.Quotient.mk (Ring.jacobson R))

/-- Every Wedderburn column embeds in the regular module of a semiprimary left
self-injective ring by the left Kasch property. -/
theorem exists_embedding [IsSemiprimaryRing R] [NeZero (d i)] (hinj : Module.Injective R R) :
    ∃ g : Column q i →ₗ[R] R, Function.Injective g := by
  have hs : IsSimpleModule R (Column q i) := isSimpleModule_of_surjective_smul
    (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective
    (fun _ _ => rfl) (simple q i)
  have hK : P_81.left R := SemiprimaryINDual.P_81_left (T_100139_left hinj)
  obtain ⟨I, _, ⟨g⟩⟩ := hK (Column q i) hs
  exact ⟨I.subtype.comp g.toLinearMap, Subtype.val_injective.comp g.injective⟩

/-- Linearity over the original ring and over the quotient coincide on layer functionals. -/
def residueDual (k : ℕ) :
    (Layer R k →ₗ[R] Column q i) ≃+ (Layer R k →ₗ[K R] Column q i) where
  toFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact f.map_smul r x }
  invFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x => f.map_smul (Ideal.Quotient.mk _ r) x }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A small family generates the residue-linear column dual under precomposition by all
right multiplications on the radical layer. -/
theorem exists_dual_generators [IsSemiprimaryRing R] [NeZero (d i)]
    (hinj : Module.Injective R R) (k : ℕ) {κ : Cardinal.{u}}
    (hgen : ∀ P : Ideal R, ∃ B : Set R, B ⊆ P ∧ Cardinal.mk B ≤ κ ∧ Ideal.span B = P) :
    ∃ G : Set (Layer R k →ₗ[K R] Column q i), Cardinal.mk G ≤ κ ∧
      ∀ f, f ∈ AddSubgroup.closure {ψ | ∃ g ∈ G, ∃ s : K R,
        ψ = g.comp (CentralLayerCount.rho R k s).unop} := by
  classical
  obtain ⟨g, hg⟩ := exists_embedding i q hinj
  obtain ⟨B, hB, hspan⟩ := SemiprimarySICornerDual.exists_small_dual_gens (k := k)
    hinj hg (hgen _)
  let F := residueDual i q k
  refine ⟨F '' B, Cardinal.mk_image_le.trans hB, fun f => ?_⟩
  obtain ⟨y, rfl⟩ := F.surjective f
  induction hspan y using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨b, hb, r, rfl⟩ := hv
    exact AddSubgroup.subset_closure ⟨F b, ⟨b, hb, rfl⟩, Ideal.Quotient.mk _ r, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg _ _ hx => rw [map_neg]; exact neg_mem hx

end DartLean.WedderburnColumn
