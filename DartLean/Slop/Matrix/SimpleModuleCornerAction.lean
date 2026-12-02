module

public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import Mathlib.RingTheory.SimpleModule.Rank
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.RingTheorems.T_100015

@[expose] public section

/-! # The action of an idempotent corner on a simple module -/

namespace DartLean.SimpleModuleCorner

universe u

variable {R : Type u} [Ring R]
variable {M : Type u} [AddCommGroup M] [Module R M]

abbrev Schur (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :=
  (Module.End R M)ᵐᵒᵖ

theorem finite_end_of_pi [IsSimpleModule R M] (hPI : P_51 R) :
    Module.Finite (Module.End R M) M := by
  obtain ⟨_, _, ⟨_, hw, hm⟩, h⟩ := hPI
  exact Kaplansky.module_finite_end hw hm h

noncomputable def endMatrixEquiv (D V : Type u) [DivisionRing D] [AddCommGroup V]
    [Module D V] [Module.Finite D V] :
    Module.End D V ≃+* Matrix (Fin (Module.finrank D V)) (Fin (Module.finrank D V)) Dᵐᵒᵖ :=
  ((Module.finBasis D V).equivFun.conjRingEquiv.trans
    (endVecRingEquivMatrixEnd ..)).trans
    (RingEquiv.mapMatrix (RingEquiv.moduleEndSelf D).symm)

theorem schur_pi [IsSimpleModule R M] (hPI : P_51 R) : P_51 (Schur R M) := by
  let : Module.Finite (Module.End R M) M := finite_end_of_pi hPI
  let : Nontrivial M := IsSimpleModule.nontrivial R M
  have hpos : 0 < Module.finrank (Module.End R M) M := Module.finrank_pos
  let : Nonempty (Fin (Module.finrank (Module.End R M) M)) := ⟨⟨0, hpos⟩⟩
  let f := (endMatrixEquiv (Module.End R M) M).toRingHom.comp
    (Module.toModuleEnd (Module.End R M) (S := R) M)
  have hmat : P_51 (Matrix (Fin (Module.finrank (Module.End R M) M))
      (Fin (Module.finrank (Module.End R M) M)) (Schur R M)) :=
    P51.P_51_of_surjective f ((endMatrixEquiv _ M).surjective.comp
      Module.Finite.toModuleEnd_moduleEnd_surjective) hPI
  obtain ⟨n, P, hw, hP⟩ := hmat
  let g := Matrix.scalar (Fin (Module.finrank (Module.End R M) M)) (α := Schur R M)
  have hg : Function.Injective g := fun a b hab => by
    have hh := congrFun (congrFun hab (⟨0, hpos⟩ : Fin _)) ⟨0, hpos⟩
    simpa [g] using hh
  refine ⟨n, P, hw, fun a => hg ?_⟩
  rw [P51.evalPI_map g, map_zero]
  exact hP _

abbrev cornerModule (M : Type u) [AddCommGroup M] [Module R M] (e : R) :=
  LinearMap.range (Module.toModuleEnd (Module.End R M) (S := R) M e)

theorem mem_cornerModule_iff {e : R} (he : IsIdempotentElem e) {v : M} :
    v ∈ cornerModule M e ↔ e • v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change e • (e • w) = e • w
    rw [← mul_smul, he.eq]
  · intro h
    exact ⟨v, h⟩

/-- Action of the corner on the image of the idempotent. -/
def cornerAction {e : R} (he : IsIdempotentElem e) :
    he.Corner →+* Module.End (Module.End R M) (cornerModule M e) where
  toFun x :=
    { toFun := fun v => ⟨x.val • v.val, (mem_cornerModule_iff he).mpr (by
        rw [← mul_smul, Corner.mul_val he x])⟩
      map_add' := fun a b => Subtype.ext (smul_add _ _ _)
      map_smul' := fun a b => Subtype.ext ((Module.toModuleEnd (Module.End R M) (S := R) M
        x.val).map_smul a b.val) }
  map_one' := LinearMap.ext fun v => Subtype.ext ((mem_cornerModule_iff he).mp v.property)
  map_zero' := LinearMap.ext fun v => Subtype.ext (zero_smul _ _)
  map_add' x y := LinearMap.ext fun v => Subtype.ext (add_smul _ _ _)
  map_mul' x y := LinearMap.ext fun v => Subtype.ext (mul_smul _ _ _)

theorem cornerAction_ker {e : R} (he : IsIdempotentElem e) (x : he.Corner) :
    cornerAction (M := M) he x = 0 ↔ x.val ∈ Module.annihilator R M := by
  rw [Module.mem_annihilator]
  constructor
  · intro h v
    have ann := congrArg (fun f : Module.End (Module.End R M) (cornerModule M e) =>
      (f ⟨e • v, v, rfl⟩).val) h
    change x.val • (e • v) = 0 at ann
    rwa [← mul_smul, Corner.val_mul he x] at ann
  · intro h
    exact LinearMap.ext fun v => Subtype.ext (h v.val)

theorem cornerAction_surjective [IsSimpleModule R M] [Module.Finite (Module.End R M) M]
    {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (cornerAction (M := M) he) := by
  intro f
  let p := Module.toModuleEnd (Module.End R M) (S := R) M e
  let g := (cornerModule M e).subtype.comp (f.comp p.rangeRestrict)
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) g
  refine ⟨Corner.proj he r, LinearMap.ext fun v => Subtype.ext ?_⟩
  have hv : e • v.val = v.val := (mem_cornerModule_iff he).mp v.property
  have hv' : p.rangeRestrict v.val = v := Subtype.ext hv
  have hr' := LinearMap.congr_fun hr v.val
  change r • v.val = (f (p.rangeRestrict v.val)).val at hr'
  change (e * r * e) • v.val = _
  rw [mul_smul, mul_smul, hv, hr', hv']
  exact (mem_cornerModule_iff he).mp (f v).property

private theorem isLocalRing_of_units_in_quotient {A B : Type u} [Ring A] [Nontrivial A]
    [Ring B] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson A)
    (hunit : ∀ b : B, b ≠ 0 → IsUnit b) : IsLocalRing A := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have hu {x : A} (hx : f x ≠ 0) : IsUnit x :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson f hf hker).mpr (hunit _ hx)
  by_cases hz : f a = 0
  · exact Or.inr (hu (by rw [map_sub, map_one, hz, sub_zero]; exact one_ne_zero))
  · exact Or.inl (hu hz)

/-- The nonzero idempotent image on a simple module presents a matrix
quotient of its corner. If the image has rank one and its action kernel
lies in the Jacobson radical, the corner is local. -/
theorem exists_matrix_corner_action [IsSimpleModule R M] [Module.Finite (Module.End R M) M]
    {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) (ha : e ∉ Module.annihilator R M)
    (hjac : ∀ a : he.Corner, a.val ∈ Module.annihilator R M → a.val ∈ Ring.jacobson R) :
    ∃ (k : ℕ) (q : he.Corner →+* Matrix (Fin k) (Fin k) (Schur R M)),
      0 < k ∧ Function.Surjective q ∧ (∀ x, q x = 0 ↔ x.val ∈ Module.annihilator R M) ∧
      (k = 1 → IsLocalIdempotent e) := by
  let W := cornerModule M e
  let D := Module.End R M
  let p : he.Corner →+* Module.End D W := cornerAction (M := M) he
  have hp : Function.Surjective p := cornerAction_surjective he
  let : Nontrivial W := by
    rw [Module.mem_annihilator, not_forall] at ha
    obtain ⟨v, hv⟩ := ha
    exact ⟨⟨⟨e • v, v, rfl⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  let k := Module.finrank D W
  have hk : 0 < k := Module.finrank_pos (R := D) (M := W)
  let g := endMatrixEquiv D W
  let q := g.toRingHom.comp p
  have hq : Function.Surjective q := g.surjective.comp hp
  have hqker (x : he.Corner) : q x = 0 ↔ x.val ∈ Module.annihilator R M := by
    change g (p x) = 0 ↔ _
    rw [← map_zero g, g.injective.eq_iff]
    exact cornerAction_ker he x
  refine ⟨k, q, hk, hq, hqker, fun h1 => ?_⟩
  let : IsSimpleModule D W := isSimpleModule_iff_finrank_eq_one.mpr h1
  let : Nontrivial he.Corner := ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  refine isLocalIdempotent_iff.mpr ⟨he,
    isLocalRing_of_units_in_quotient (A := he.Corner) (B := Module.End D W) p hp ?_ ?_⟩
  · intro a ha
    exact (mem_corner_jacobson_iff he).mpr (hjac a ((cornerAction_ker he a).mp ha))
  · intro f hf
    exact (Module.End.isUnit_iff f).mpr (LinearMap.bijective_of_ne_zero hf)

end DartLean.SimpleModuleCorner
