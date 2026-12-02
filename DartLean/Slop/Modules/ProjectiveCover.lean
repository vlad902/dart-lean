module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import DartLean.Slop.Modules.Superfluous

@[expose] public section

section

namespace DartLean

universe u v w

/-! # Lifting projective covers along a superfluous quotient

Projective covers are `TauCeti.IsProjectiveCover` (Lam, *A First Course in Noncommutative Rings*
(2nd ed., GTM 131), (24.9)), with uniqueness `TauCeti.IsProjectiveCover.exists_linearEquiv`
(Lam (24.10)) and `TauCeti.isProjectiveCover_mkQ_iff` (Lam (24.11)(1)).  This file adds the lift
of a projective cover of `M ⧸ N` to one of `M` when `N` is superfluous (Lam, Ex. (24.2)), the last
step of Bass's construction of projective covers over a perfect ring. -/

section

variable {R : Type u} [Ring R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- **A projective cover of `M ⧸ N` lifts to a projective cover of `M`, when `N` is superfluous.**

If `N ≤ M` is superfluous and `f : P →ₗ[R] M ⧸ N` is a projective cover, then any lift `g` of `f`
along `M ↠ M ⧸ N` (which exists by projectivity of `P`) is already a projective cover of `M`, and
its kernel is contained in that of `f`.  Lam, *FCNR*, Ex. (24.2). -/
theorem isProjectiveCover_of_mkQ_comp {N : Submodule R M} (hN : TauCeti.IsSuperfluous N)
    {f : P →ₗ[R] M ⧸ N} (hf : TauCeti.IsProjectiveCover f) {g : P →ₗ[R] M}
    (hg : N.mkQ ∘ₗ g = f) :
    TauCeti.IsProjectiveCover g ∧ LinearMap.ker g ≤ LinearMap.ker f := by
  have hker : LinearMap.ker g ≤ LinearMap.ker f := hg ▸ LinearMap.ker_le_ker_comp g N.mkQ
  refine ⟨⟨hf.projective, ?_, hf.isSuperfluous_ker.mono hker⟩, hker⟩
  exact (Submodule.ker_mkQ N ▸ hN).surjective_of_surjective_comp (by rw [hg]; exact hf.surjective)

/-- Existence form of `isProjectiveCover_of_mkQ_comp`: a projective cover of `M ⧸ N` for a
superfluous `N` produces a projective cover of `M` on the *same* projective module. -/
theorem exists_isProjectiveCover_lift {N : Submodule R M} (hN : TauCeti.IsSuperfluous N)
    {f : P →ₗ[R] M ⧸ N} (hf : TauCeti.IsProjectiveCover f) :
    ∃ g : P →ₗ[R] M, TauCeti.IsProjectiveCover g ∧ LinearMap.ker g ≤ LinearMap.ker f := by
  have := hf.projective
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ f N.mkQ_surjective
  exact ⟨g, isProjectiveCover_of_mkQ_comp hN hf hg⟩

end

end DartLean

end

section

/-! # Lifting a split inclusion from a finite projective module

The composition of the two lifts is the identity modulo the radical. Nakayama gives
surjectivity, and projectivity gives a section. Composing with that section fixes the lifts
without needing an inverse in the endomorphism ring.
-/

namespace DartLean

universe u

variable {R : Type u} {P A B : Type*} [Ring R]
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Lift a split inclusion of a finite projective module's top to a split inclusion in the
regular module. -/
theorem exists_split_lift_of_projective [Module.Projective R P] [Module.Finite R P]
    (π : R →ₗ[R] A) (hπ : Function.Surjective π)
    (p : P →ₗ[R] B) (hp : Function.Surjective p) (hker : p.ker = Ring.jacobson R • ⊤)
    (i : B →ₗ[R] A) (q : A →ₗ[R] B) (hqi : q.comp i = LinearMap.id) :
    ∃ (j : P →ₗ[R] R) (k : R →ₗ[R] P), k.comp j = LinearMap.id ∧
      π.comp j = i.comp p ∧ p.comp k = q.comp π := by
  obtain ⟨j, hj⟩ := Module.projective_lifting_property π (i.comp p) hπ
  obtain ⟨k, hk⟩ := Module.projective_lifting_property p (q.comp π) hp
  let g := k.comp j
  have hg (x : P) : p (g x) = p x := by
    change p (k (j x)) = p x
    rw [show p (k (j x)) = q (π (j x)) from DFunLike.congr_fun hk _,
      show π (j x) = i (p x) from DFunLike.congr_fun hj _]
    exact DFunLike.congr_fun hqi _
  have hsup : p.ker ⊔ g.range = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    exact Submodule.mem_sup.mpr ⟨x - g x, by
      change p (x - g x) = 0
      rw [map_sub, hg, sub_self], g x, LinearMap.mem_range_self g x, sub_add_cancel _ _⟩
  have hs : TauCeti.IsSuperfluous p.ker := hker.symm ▸ isSuperfluous_jacobson_smul_top
  have hgs := LinearMap.range_eq_top.mp (hs.eq_top_of_sup_eq_top hsup)
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hgs)
  have hsp (x : P) : p (s x) = p x := by
    rw [← hg (s x)]
    exact congrArg p (DFunLike.congr_fun hs x)
  refine ⟨j.comp s, k, hs, ?_, hk⟩
  ext x
  exact (DFunLike.congr_fun hj (s x)).trans (congrArg i (hsp x))

end DartLean

end
