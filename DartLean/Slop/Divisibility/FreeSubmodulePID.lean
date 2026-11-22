module

public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

universe u v

namespace DartLean

open Module

/-!
# Submodules of a finitely generated free module over a noncommutative PID are free

Over a **left** principal ideal domain `R` (`[Ring R] [IsDomain R] [IsPrincipalIdealRing R]`, no
commutativity) every submodule of `Rⁿ` is free and finitely generated.  This is the "`R` is a
fir, so all modules in `P(R)` are free" input of Khurana–Lam, *Rings with internal cancellation*,
J. Algebra **284** (2005), Proposition 5.10.

The proof is the classical induction: project `R × M → M`, the image is a submodule of `M` (free
by induction, hence projective), so the sequence splits and the kernel is the left ideal
`{a | (a, 0) ∈ N}`, free by `Submodule.free_of_isPrincipalIdealRing`.
-/

section Transport

variable {R : Type*} [Ring R] {M : Type*} {N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- "Every submodule is free and finitely generated" transports along a linear equivalence. -/
theorem forall_free_finite_of_linearEquiv (e : M ≃ₗ[R] N)
    (h : ∀ P : Submodule R M, Module.Free R P ∧ Module.Finite R P)
    (Q : Submodule R N) : Module.Free R Q ∧ Module.Finite R Q := by
  obtain ⟨hf, hfin⟩ := h (Q.comap (e : M →ₗ[R] N))
  have hmap : Submodule.map (e : M →ₗ[R] N) (Q.comap (e : M →ₗ[R] N)) = Q :=
    Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
  have eq : (Q.comap (e : M →ₗ[R] N)) ≃ₗ[R] Q :=
    (Submodule.equivMapOfInjective _ e.injective _).trans (LinearEquiv.ofEq _ _ hmap)
  exact ⟨Module.Free.of_equiv eq, Module.Finite.equiv eq⟩

end Transport

/-- `(Fin (n+1) → M) ≃ₗ[R] M × (Fin n → M)`, the splitting-off of the first coordinate. -/
def finConsLinearEquiv (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (n : ℕ) : (Fin (n + 1) → M) ≃ₗ[R] M × (Fin n → M) where
  toFun v := (v 0, Fin.tail v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.cons p.1 p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := by ext <;> simp [Fin.tail]

section PID

variable {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Every left ideal of a left principal ideal domain is free and finitely generated. -/
theorem free_finite_ideal (I : Ideal R) : Module.Free R I ∧ Module.Finite R I :=
  ⟨Submodule.free_of_isPrincipalIdealRing I,
    Module.Finite.iff_fg.2 (IsPrincipalIdealRing.principal I).fg⟩

/-- The induction step: if every submodule of `M` is free and finitely generated, so is every
submodule of `R × M`. -/
theorem free_finite_submodule_prod {M : Type*} [AddCommGroup M] [Module R M]
    (hM : ∀ P : Submodule R M, Module.Free R P ∧ Module.Finite R P)
    (N : Submodule R (R × M)) : Module.Free R N ∧ Module.Finite R N := by
  classical
  -- The projection `N → M`, whose image is free (hence projective) by hypothesis.
  set g : N →ₗ[R] M := (LinearMap.snd R R M) ∘ₗ N.subtype with hgdef
  obtain ⟨hIfree, hIfin⟩ := hM (LinearMap.range g)
  have hproj : Module.Projective R (LinearMap.range g) := inferInstance
  set g' : N →ₗ[R] LinearMap.range g := g.rangeRestrict with hg'def
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g' LinearMap.id
    g.surjective_rangeRestrict
  have hgs : ∀ x, g' (s x) = x := fun x => LinearMap.congr_fun hs x
  have hsinj : Function.Injective s := Function.LeftInverse.injective hgs
  -- The idempotent `s ∘ g'` splits `N`.
  have hf : IsIdempotentElem (s ∘ₗ g' : Module.End R N) := by
    refine LinearMap.ext fun x => ?_
    change s (g' (s (g' x))) = s (g' x)
    rw [hgs]
  have hc := LinearMap.IsIdempotentElem.isCompl hf
  -- Identify the range with the image ideal and the kernel with `{a | (a, 0) ∈ N}`.
  have hrange : LinearMap.range (s ∘ₗ g' : Module.End R N) = LinearMap.range s := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 g.surjective_rangeRestrict,
      Submodule.map_top]
  have hker : LinearMap.ker (s ∘ₗ g' : Module.End R N) = LinearMap.ker g := by
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hsinj, Submodule.comap_bot,
      LinearMap.ker_rangeRestrict]
  set J : Ideal R := N.comap (LinearMap.inl R R M) with hJdef
  have hmemJ : ∀ a : R, a ∈ J ↔ ((a, 0) : R × M) ∈ N := fun a => Iff.rfl
  let ι : J →ₗ[R] N :=
    { toFun := fun a => ⟨((a : R), 0), a.property⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun c a => by apply Subtype.ext; simp }
  have hιinj : Function.Injective ι := by
    intro a b hab
    have : ((a : R), (0 : M)) = ((b : R), (0 : M)) := congrArg Subtype.val hab
    exact Subtype.ext (congrArg Prod.fst this)
  have hιrange : LinearMap.range ι = LinearMap.ker g := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      simp [hgdef, ι]
    · intro x hx
      have hx0 : (x : R × M).2 = 0 := hx
      refine ⟨⟨(x : R × M).1, ?_⟩, ?_⟩
      · change ((x : R × M).1, (0 : M)) ∈ N
        rw [← hx0]
        exact x.property
      · apply Subtype.ext
        change ((x : R × M).1, (0 : M)) = (x : R × M)
        rw [← hx0]
  -- Assemble.
  have eI : (LinearMap.range (s ∘ₗ g' : Module.End R N)) ≃ₗ[R] LinearMap.range g :=
    (LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective s hsinj).symm
  have eJ : (LinearMap.ker (s ∘ₗ g' : Module.End R N)) ≃ₗ[R] J :=
    (LinearEquiv.ofEq _ _ (hker.trans hιrange.symm)).trans (LinearEquiv.ofInjective ι hιinj).symm
  obtain ⟨hJfree, hJfin⟩ := free_finite_ideal J
  have : Module.Free R (LinearMap.range (s ∘ₗ g' : Module.End R N)) := Module.Free.of_equiv eI.symm
  have : Module.Finite R (LinearMap.range (s ∘ₗ g' : Module.End R N)) :=
    Module.Finite.equiv eI.symm
  have : Module.Free R (LinearMap.ker (s ∘ₗ g' : Module.End R N)) := Module.Free.of_equiv eJ.symm
  have : Module.Finite R (LinearMap.ker (s ∘ₗ g' : Module.End R N)) := Module.Finite.equiv eJ.symm
  have efin : (LinearMap.range (s ∘ₗ g' : Module.End R N) ×
      LinearMap.ker (s ∘ₗ g' : Module.End R N)) ≃ₗ[R] N :=
    Submodule.prodEquivOfIsCompl _ _ hc
  exact ⟨Module.Free.of_equiv efin, Module.Finite.equiv efin⟩

/-- **Every submodule of `Rⁿ` over a left principal ideal domain is free and finitely
generated.** -/
theorem free_finite_submodule_pi : ∀ (n : ℕ) (N : Submodule R (Fin n → R)),
    Module.Free R N ∧ Module.Finite R N
  | 0, N => by
      have hsub : Subsingleton (Fin 0 → R) := ⟨fun a b => funext fun i => i.elim0⟩
      have hN : N = ⊥ :=
        eq_bot_iff.2 fun x _ => (Submodule.mem_bot R).2 (Subsingleton.elim x 0)
      subst hN
      exact ⟨Module.Free.of_subsingleton R _, Module.Finite.iff_fg.2 Submodule.fg_bot⟩
  | (n + 1), N =>
      forall_free_finite_of_linearEquiv (finConsLinearEquiv R R n).symm
        (fun P => free_finite_submodule_prod (fun Q => free_finite_submodule_pi n Q) P) N

end PID

end DartLean
