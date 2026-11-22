module

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.Projective

@[expose] public section

namespace DartLean

/-! # The ideal of finite-rank endomorphisms

For a module `M` over a (left) Noetherian ring `K`, the endomorphisms of finite rank — those `f`
whose range is a finitely generated submodule — form a two-sided ideal of `Module.End K M`.

Noetherianness of `K` is only used to know that a submodule of a finitely generated module is again
finitely generated (`Submodule.FG.of_le`), which is what makes the set closed under addition.  For
`K` a field (the only case used downstream, `K = ℚ`) this is just "a subspace of a
finite-dimensional space is finite-dimensional".

This ideal is the classical *socle* of `End_K(M)` when `M` is a vector space, and — for `M` of
countably infinite dimension — its unique nontrivial two-sided ideal.
-/

section

variable (K M : Type*) [Ring K] [IsNoetherianRing K] [AddCommGroup M] [Module K M]

/-- The two-sided ideal of finite-rank endomorphisms of `M`. -/
def finiteRankIdeal : TwoSidedIdeal (Module.End K M) :=
  TwoSidedIdeal.mk' {f : Module.End K M | (LinearMap.range f).FG}
    (by simpa using Submodule.fg_bot)
    (fun {x y} hx hy =>
      (hx.sup hy).of_le (LinearMap.range_add_le x y) |>.of_le le_rfl)
    (fun {x} hx => by simpa only [Set.mem_ofPred_eq, LinearMap.range_neg] using hx)
    (fun {x y} hy => by
      refine (hy.map x).of_le ?_
      rw [show x * y = x ∘ₗ y from rfl, LinearMap.range_comp])
    (fun {x y} hx =>
      hx.of_le (by rw [show x * y = x ∘ₗ y from rfl]; exact LinearMap.range_comp_le_range y x))

variable {K M}

@[simp]
theorem mem_finiteRankIdeal {f : Module.End K M} :
    f ∈ finiteRankIdeal K M ↔ (LinearMap.range f).FG :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

end

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **An endomorphism whose range has the full dimension generates the unit ideal.**

If `f : V →ₗ[K] V` has `dim (range f) = dim V`, then `g * f * h = 1` for suitable `g, h`.

Proof: pick an isomorphism `α : V ≃ range f` (equal dimensions over a division ring); lift
`ι ∘ α : V → V` through the surjection `f : V ↠ range f` (`V` is free, hence projective) to get `h`
with `f ∘ h = ι ∘ α`; that composite is injective, so it has a left inverse `g` (every injection of
vector spaces splits).  Then `g * f * h = g ∘ (f ∘ h) = id`. -/
theorem exists_mul_mul_eq_one_of_rank_range_eq (f : Module.End K V)
    (hrank : Module.rank K (LinearMap.range f) = Module.rank K V) :
    ∃ g h : Module.End K V, g * f * h = 1 := by
  obtain ⟨α⟩ : Nonempty (V ≃ₗ[K] (LinearMap.range f)) := nonempty_linearEquiv_of_rank_eq hrank.symm
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict α.toLinearMap
    f.surjective_rangeRestrict
  set u : V →ₗ[K] V := (LinearMap.range f).subtype ∘ₗ α.toLinearMap with hu
  have hfh : f ∘ₗ h = u := by
    have : (LinearMap.range f).subtype ∘ₗ (f.rangeRestrict ∘ₗ h) = f ∘ₗ h :=
      LinearMap.ext fun x => rfl
    rw [← this, hh, hu]
  have huinj : LinearMap.ker u = ⊥ := by
    rw [hu, LinearMap.ker_eq_bot]
    exact (Submodule.injective_subtype _).comp α.injective
  obtain ⟨g, hg⟩ := u.exists_leftInverse_of_injective huinj
  exact ⟨g, h, by
    change g ∘ₗ (f ∘ₗ h) = LinearMap.id
    rw [hfh, hg]⟩

/-- The countable-dimensional case: an endomorphism of *infinite* rank (equivalently, of
non-finitely-generated range) in a space of dimension `ℵ₀` generates the unit ideal. -/
theorem exists_mul_mul_eq_one_of_not_fg_range (hV : Module.rank K V = Cardinal.aleph0)
    (f : Module.End K V) (hf : ¬ (LinearMap.range f).FG) :
    ∃ g h : Module.End K V, g * f * h = 1 := by
  refine exists_mul_mul_eq_one_of_rank_range_eq f (le_antisymm ?_ ?_)
  · exact (Submodule.rank_le _).trans_eq rfl
  · rw [hV]
    by_contra hlt
    exact hf (Module.Finite.iff_fg.mp (Module.rank_lt_aleph0_iff.mp (not_le.mp hlt)))

end DivisionRing

end DartLean
