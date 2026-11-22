module

public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace DartLean

/-! # The endomorphism ring of a vector space is von Neumann regular

The classical fact behind DART's `RING_000015` (`PROP_000014` on `End_ℚ(ℚ^{(ℕ)})`) and behind
"regular ring" being modelled on full linear rings in the first place.

Given `f : V →ₗ[K] W` over a division ring, factor `f = j ∘ q` with `q : V ↠ V/ker f` the quotient
map and `j : V/ker f ↪ W` the induced injection.  Over a division ring `q` splits
(`LinearMap.exists_rightInverse_of_surjective`, every vector space is projective) and `j` splits
(`LinearMap.exists_leftInverse_of_injective`), giving `s` with `q ∘ s = id` and `t` with
`t ∘ j = id`; then `g = s ∘ t` satisfies

`f ∘ g ∘ f = j ∘ (q ∘ s) ∘ (t ∘ j) ∘ q = j ∘ q = f`.

No finite-dimensionality, no choice of basis for `V` itself, and no rank bookkeeping. -/

namespace EndVNR

universe u v

variable {K : Type u} [Field K] {V W : Type v} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **Every linear map between vector spaces has a quasi-inverse.** -/
theorem exists_comp_comp_eq (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, f ∘ₗ g ∘ₗ f = f := by
  set q : V →ₗ[K] (V ⧸ LinearMap.ker f) := (LinearMap.ker f).mkQ with hq
  set j : (V ⧸ LinearMap.ker f) →ₗ[K] W := (LinearMap.ker f).liftQ f le_rfl with hj
  have hfac : j ∘ₗ q = f := (LinearMap.ker f).liftQ_mkQ f le_rfl
  obtain ⟨s, hs⟩ : ∃ s : (V ⧸ LinearMap.ker f) →ₗ[K] V, q ∘ₗ s = LinearMap.id :=
    q.exists_rightInverse_of_surjective (by rw [hq, Submodule.range_mkQ])
  obtain ⟨t, ht⟩ : ∃ t : W →ₗ[K] (V ⧸ LinearMap.ker f), t ∘ₗ j = LinearMap.id :=
    j.exists_leftInverse_of_injective
      (Submodule.ker_liftQ_eq_bot (LinearMap.ker f) f le_rfl le_rfl)
  have hs' : ∀ y, q (s y) = y := fun y => LinearMap.ext_iff.mp hs y
  have ht' : ∀ x, t (j x) = x := fun x => LinearMap.ext_iff.mp ht x
  have hfac' : ∀ v, j (q v) = f v := fun v => LinearMap.ext_iff.mp hfac v
  refine ⟨s ∘ₗ t, LinearMap.ext fun v => ?_⟩
  change f (s (t (f v))) = f v
  rw [← hfac' (s (t (f v))), hs', ← hfac' v, ht', hfac']

/-- **`End_K(V)` is von Neumann regular** for every vector space `V` over a field `K`. -/
theorem isVonNeumannRegular_moduleEnd : IsVonNeumannRegular (Module.End K V) := by
  intro f
  obtain ⟨g, hg⟩ := exists_comp_comp_eq (K := K) (V := V) (W := V) f
  exact ⟨g, hg.symm⟩

end EndVNR

end DartLean
