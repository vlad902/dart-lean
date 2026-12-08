module

public import DartLean.Slop.PI.KaplanskyFull
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.Products.Center
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

/-! # A semisimple PI ring is finite over its center

Kaplansky's theorem on each factor of the Wedderburn decomposition makes a semisimple PI ring
a finite module over its center.
-/

namespace DartLean.PISemisimple

universe u

/-- Kaplansky's theorem on the factors of the finite Wedderburn decomposition. -/
theorem finite_center_of_semisimple {S : Type u} [Ring S] [IsSemisimpleRing S]
    (hpi : P_51 S) : Module.Finite (Subring.center S) S := by
  classical
  obtain ⟨n, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing S
  let M (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let C := ∀ i, Subring.center (M i)
  have hc : ∀ i, Module.Finite (Subring.center (M i)) (M i) := by
    intro i
    have := hd i
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
    have : IsSimpleRing (M i) := IsSimpleRing.matrix _ _
    let : Field (Subring.center (M i)) := (IsSimpleRing.isField_center (M i)).toField
    have := PICentralSimple.isCentral_center (M i)
    let f : S →+* M i := (Pi.evalRingHom M i).comp e.toRingHom
    have hf : Function.Surjective f := (Function.surjective_eval i).comp e.surjective
    exact PICentralSimple.finiteDimensional_of_isSimpleRing _
      (P51.P_51_of_surjective f hf hpi)
  let (i : Fin n) : Module C (M i) := Module.compHom _ (Pi.evalRingHom _ i)
  have hcomponents (i : Fin n) : Module.Finite C (M i) := by
    let f := Pi.evalRingHom (fun i => Subring.center (M i)) i
    have : RingHomSurjective f := ⟨Function.surjective_eval _⟩
    let g : M i →ₛₗ[f] M i :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have := hc i
    exact (g.finite_iff_of_bijective Function.bijective_id).mpr inferInstance
  let ec : Subring.center S ≃+* C :=
    (Subring.centerCongr e).trans (centerPiRingEquiv M)
  let f : S →ₛₗ[ec.toRingHom] (∀ i, M i) :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun c a => by
        have hec : ∀ (c : ↥(Subring.center S)) (i : Fin n),
            ((ec c : C) i : M i) = e (c : S) i := by
          intro c i
          rw [show (ec c : C) = centerPiRingEquiv M (Subring.centerCongr e c) from rfl,
            centerPiRingEquiv_apply_coe]
          exact congrFun (Subring.centerCongr_apply_coe e c) i
        ext i j k
        change e ((c : S) * a) i j k = (((ec c : C) i : M i) * e a i) j k
        rw [hec c i]
        simpa only [Pi.mul_apply] using
          congrFun (congrFun (congrFun (e.map_mul (c : S) a) i) j) k }
  have : RingHomSurjective ec.toRingHom := ⟨ec.surjective⟩
  exact (f.finite_iff_of_bijective e.bijective).mpr (Module.Finite.pi (h := hcomponents))

end DartLean.PISemisimple
