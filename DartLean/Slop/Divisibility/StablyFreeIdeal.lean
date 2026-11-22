module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# A stably free ideal of a domain is principal

`DartLean.isPrincipal_of_isStablyFree`: a nonzero finitely generated ideal `P` of an integral
domain `S` which is stably free as an `S`-module is principal.

The argument is the one behind `Module.free_of_isStablyFree_of_invertible`: if `P ⊕ N ≅ S ^ (n+1)`
with `N` free of rank `n`, then the top exterior power of `P × N` is free of rank one and cofactor
expansion along the `P`-summand produces a *surjection* `S → P`.  A surjective `S`-linear map out
of `S` has principal image, so no injectivity (hence no invertibility hypothesis) is needed.

The rank bookkeeping is likewise cheaper here than in the general case: a nonzero ideal of a domain
has rank one because it sits between a nonzero cyclic module and `S`.
-/

namespace DartLean

open Module

universe u

section Cofactor

/-! The cofactor expansion of `Mathlib/Algebra/Module/StablyFree/FreeOfInvertible.lean` is not
`public` in that file, so it is repeated here verbatim. -/

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

/-- The map linear in the first argument and alternating in the remaining arguments that
underlies the cofactor expansion along the `M`-summand of `M × N`. -/
noncomputable def cofactorLinear (bN : Module.Basis (Fin n) R N) :
    M × N →ₗ[R] (M × N) [⋀^Fin n]→ₗ[R] M where
  toFun x := (bN.det.compLinearMap (LinearMap.snd R M N)).smulRight x.1
  map_add' x y := AlternatingMap.ext fun _ ↦ by simp
  map_smul' c x := AlternatingMap.ext fun _ ↦ by simp [smul_smul, mul_comm]

/-- The linear map from the top exterior power of `M × N` to `M` induced by the cofactor
expansion along the `M`-summand. -/
noncomputable def cofactorToLeft (bN : Module.Basis (Fin n) R N) :
    ⋀[R]^(n + 1) (M × N) →ₗ[R] M :=
  exteriorPower.alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin (cofactorLinear bN))

lemma cofactorToLeft_ιMulti_cons (bN : Module.Basis (Fin n) R N) (m : M) :
    cofactorToLeft bN (exteriorPower.ιMulti R (n + 1) (Fin.cons (m, 0) fun i ↦ (0, bN i))) = m := by
  simp [cofactorToLeft, cofactorLinear, AlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Module.Basis.det_self]

end Cofactor

variable {S : Type u} [CommRing S] [IsDomain S]

/-- A nonzero finitely generated stably free ideal of a domain is principal. -/
theorem isPrincipal_of_isStablyFree (P : Ideal S) (hP : P ≠ ⊥) [Module.Finite S P]
    [Module.IsStablyFree S P] : P.IsPrincipal := by
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod S ↥P
  have hPnt : Nontrivial ↥P := by
    obtain ⟨y, hy, hy0⟩ := P.ne_bot_iff.mp hP
    exact ⟨⟨0, ⟨y, hy⟩, fun h ↦ hy0 (congrArg Subtype.val h).symm⟩⟩
  set n := Module.finrank S N with hn
  -- `P` has rank one, so `P × N` has rank `n + 1`.
  have hrkN : (n : Cardinal.{u}) = Module.rank S N := Module.finrank_eq_rank S N
  have hle : Module.rank S (↥P × N) ≤ (n : Cardinal.{u}) + 1 := by
    have hinj : Function.Injective
        (LinearMap.prodMap (Submodule.subtype (P : Submodule S S)) (LinearMap.id (M := N))) := by
      exact (Submodule.injective_subtype _).prodMap Function.injective_id
    calc Module.rank S (↥P × N)
        = Module.rank S (LinearMap.range
            (LinearMap.prodMap (Submodule.subtype (P : Submodule S S)) (LinearMap.id (M := N)))) :=
          (LinearEquiv.ofInjective _ hinj).rank_eq
      _ ≤ Module.rank S (S × N) := Submodule.rank_le _
      _ = (n : Cardinal.{u}) + 1 := by
          rw [rank_prod', rank_self, hrkN, add_comm]
  have hge : (n : Cardinal.{u}) + 1 ≤ Module.rank S (↥P × N) := by
    refine le_trans ?_ (rank_add_rank_le_rank_prod S ↥P (M₁ := N))
    rw [add_comm]
    exact add_le_add (Cardinal.one_le_iff_pos.mpr (rank_pos (R := S) (M := ↥P))) (le_of_eq hrkN)
  have hrank : Module.rank S (↥P × N) = (n : Cardinal.{u}) + 1 := le_antisymm hle hge
  have hp : Module.finrank S (↥P × N) = n + 1 := by
    have := Module.finrank_eq_rank S (↥P × N)
    rw [hrank] at this
    exact_mod_cast this
  -- Cofactor expansion along the `P`-summand gives a surjection `S → P`.
  let e : S ≃ₗ[S] ⋀[S]^(n + 1) (↥P × N) :=
    (Module.nonempty_linearEquiv_of_finrank_eq_one <| by
      simp [exteriorPower.finrank_eq, hp]).some
  let bN : Module.Basis (Fin n) S N := Module.finBasis S N
  let f : S →ₗ[S] ↥P := cofactorToLeft bN ∘ₗ e
  have hsurj : Function.Surjective f := fun y ↦
    ⟨e.symm (exteriorPower.ιMulti S (n + 1) (Fin.cons (y, 0) fun i ↦ (0, bN i))), by
      simp [f, cofactorToLeft_ιMulti_cons]⟩
  refine ⟨⟨((f 1 : ↥P) : S), le_antisymm (fun y hy ↦ ?_) ?_⟩⟩
  · obtain ⟨a, ha⟩ := hsurj ⟨y, hy⟩
    refine Ideal.mem_span_singleton'.mpr ⟨a, ?_⟩
    have : (f a : S) = y := congrArg Subtype.val ha
    rw [← this]
    have : f a = a • f 1 := by rw [← map_smul]; simp
    rw [this]
    rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (f 1).property

end DartLean
