module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

/-! # Schanuel's lemma (for modules over a noncommutative ring)

* `Schanuel.nonempty_equiv_ker_prod`: a surjection onto a projective module splits,
  `N ≃ ker g × P`.
* `Schanuel.nonempty_equiv`: if `f : P ↠ V` and `f' : P' ↠ V` with `P`, `P'` projective then
  `ker f × P' ≃ ker f' × P` (Schanuel's lemma; e.g. McConnell–Robson 7.1.2). -/

namespace DartLean.Schanuel

variable {R : Type*} [Ring R] {N P P' V : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P'] [AddCommGroup V] [Module R V]

/-- A surjection onto a projective module splits. -/
theorem nonempty_equiv_ker_prod [Module.Projective R P] (g : N →ₗ[R] P)
    (hg : Function.Surjective g) : Nonempty (N ≃ₗ[R] (LinearMap.ker g) × P) := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  exact ⟨((LinearMap.exact_subtype_ker_map g).splitSurjectiveEquiv
    (Submodule.injective_subtype _) ⟨l, hl⟩).val⟩

/-- The pullback of `f` and `f'`. -/
def pullback (f : P →ₗ[R] V) (f' : P' →ₗ[R] V) : Submodule R (P × P') :=
  LinearMap.ker (f ∘ₗ LinearMap.fst R P P' - f' ∘ₗ LinearMap.snd R P P')

theorem mem_pullback {f : P →ₗ[R] V} {f' : P' →ₗ[R] V} {z : P × P'} :
    z ∈ pullback f f' ↔ f z.1 = f' z.2 := by
  simp [pullback, sub_eq_zero]

/-- The second projection out of the pullback. -/
def pullSnd (f : P →ₗ[R] V) (f' : P' →ₗ[R] V) : pullback f f' →ₗ[R] P' :=
  LinearMap.snd R P P' ∘ₗ (pullback f f').subtype

theorem pullSnd_surjective {f : P →ₗ[R] V} (f' : P' →ₗ[R] V) (hf : Function.Surjective f) :
    Function.Surjective (pullSnd f f') := by
  intro b
  obtain ⟨a, ha⟩ := hf (f' b)
  exact ⟨⟨(a, b), mem_pullback.2 ha⟩, rfl⟩

/-- `ker (pullback → P') ≃ ker f`. -/
def kerPullSndEquiv (f : P →ₗ[R] V) (f' : P' →ₗ[R] V) :
    LinearMap.ker (pullSnd f f') ≃ₗ[R] LinearMap.ker f where
  toFun z := ⟨z.val.val.1, by
    have h1 := mem_pullback.1 z.val.property
    have h2 : z.val.val.2 = 0 := z.property
    rw [h2, map_zero] at h1
    exact h1⟩
  invFun a := ⟨⟨(a.val, 0), mem_pullback.2 (by rw [map_zero]; exact a.property)⟩, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    have h2 : z.val.val.2 = 0 := z.property
    ext
    · rfl
    · exact h2.symm
  right_inv _ := rfl

/-- The swap of the pullback. -/
def pullbackSwap (f : P →ₗ[R] V) (f' : P' →ₗ[R] V) : pullback f f' ≃ₗ[R] pullback f' f where
  toFun z := ⟨(z.val.2, z.val.1), mem_pullback.2 (mem_pullback.1 z.property).symm⟩
  invFun z := ⟨(z.val.2, z.val.1), mem_pullback.2 (mem_pullback.1 z.property).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Schanuel's lemma.** -/
theorem nonempty_equiv [Module.Projective R P] [Module.Projective R P'] (f : P →ₗ[R] V)
    (f' : P' →ₗ[R] V) (hf : Function.Surjective f) (hf' : Function.Surjective f') :
    Nonempty ((LinearMap.ker f × P') ≃ₗ[R] (LinearMap.ker f' × P)) := by
  obtain ⟨e₁⟩ := nonempty_equiv_ker_prod (pullSnd f f') (pullSnd_surjective f' hf)
  obtain ⟨e₂⟩ := nonempty_equiv_ker_prod (pullSnd f' f) (pullSnd_surjective f hf')
  refine ⟨?_⟩
  refine (LinearEquiv.prodCongr (kerPullSndEquiv f f').symm (LinearEquiv.refl R P')) ≪≫ₗ
    e₁.symm ≪≫ₗ pullbackSwap f f' ≪≫ₗ e₂ ≪≫ₗ
    LinearEquiv.prodCongr (kerPullSndEquiv f' f) (LinearEquiv.refl R P)

end DartLean.Schanuel
