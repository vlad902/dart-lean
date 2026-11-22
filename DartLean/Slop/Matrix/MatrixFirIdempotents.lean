module

public import DartLean.Slop.Modules.SemifirProjectiveFree
public import DartLean.Slop.Matrix.ICMatrixPID

@[expose] public section

/-! # Idempotents and internal cancellation of `M₂(F)` over a semifir

Let `R` be a ring all of whose f.g. left ideals are free (e.g. a free algebra over a field,
`FA.free_of_ideal`). Then every direct summand of a f.g. projective module is free
(`SemifirProjectiveFree.free_of_projective_of_fg_free`), whence:

* `exists_sum_eq_one_matrix_two` — every nonzero idempotent `e` of `M₂(R)` is full: the row space
  `R²e` is a nonzero free module, so there are a row `v` and a column `w` with `v e w = 1`, and
  the matrices with `v` in row `j` / `w` in column `j` give `Σⱼ aⱼ e bⱼ = 1`;
* `icMod_of_summand_free` — with IBN, a f.g. projective module has internal cancellation
  (summands are free of finite rank, and ranks add up by IBN); so `M₂(R)` is IC
  (`ic_matrix_two_of_free`).

Specialized to the free algebra `FA K σ`. -/

open Matrix

namespace DartLean

namespace MatrixFirIdempotents

open Module

universe u

variable {R : Type u} [Ring R]

/-- A direct summand of a f.g. projective module over a ring whose f.g. left ideals are free is
free and finite. -/
theorem summand_free_finite (hfree : ∀ I : Ideal R, I.FG → Module.Free R I)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    {A B : Submodule R M} (h : IsCompl A B) : Module.Free R A ∧ Module.Finite R A := by
  have : Module.Projective R A :=
    Module.Projective.of_split A.subtype (Submodule.projectionOnto A B h)
      (Submodule.projectionOnto_comp_subtype h)
  exact ⟨SemifirProjectiveFree.free_of_projective_of_fg_free hfree A,
    Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective h)⟩

/-- **Internal cancellation for f.g. projectives over an IBN ring with free f.g. left ideals.** -/
theorem icMod_of_summand_free [InvariantBasisNumber R]
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    P158.ICMod R M := by
  have : Nontrivial R := inferInstance
  intro A B A' B' hAB hA'B' ⟨eA⟩
  obtain ⟨_, _⟩ := summand_free_finite hfree hAB
  obtain ⟨_, _⟩ := summand_free_finite hfree hAB.symm
  obtain ⟨_, _⟩ := summand_free_finite hfree hA'B'
  obtain ⟨_, _⟩ := summand_free_finite hfree hA'B'.symm
  let bA := Module.Free.chooseBasis R A
  let bB := Module.Free.chooseBasis R B
  let bA' := Module.Free.chooseBasis R A'
  let bB' := Module.Free.chooseBasis R B'
  have : Fintype (Free.ChooseBasisIndex R A) := Fintype.ofFinite _
  have : Fintype (Free.ChooseBasisIndex R B) := Fintype.ofFinite _
  have : Fintype (Free.ChooseBasisIndex R A') := Fintype.ofFinite _
  have : Fintype (Free.ChooseBasisIndex R B') := Fintype.ofFinite _
  have h1 := mk_eq_mk_of_basis' ((bA.prod bB).map (Submodule.prodEquivOfIsCompl A B hAB))
    ((bA'.prod bB').map (Submodule.prodEquivOfIsCompl A' B' hA'B'))
  have h2 := mk_eq_mk_of_basis' bA (bA'.map eA.symm)
  simp only [Cardinal.mk_fintype, Fintype.card_sum] at h1 h2
  norm_cast at h1 h2
  exact ⟨bB.equiv bB' (Fintype.equivOfCardEq (by omega))⟩

/-- `M₂(R)` is IC when `R` has IBN and all f.g. left ideals of `R` are free. -/
theorem ic_matrix_two_of_free [InvariantBasisNumber R]
    (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) : P158.IC (Matrix (Fin 2) (Fin 2) R) :=
  (ic_matrix_iff_icMod 2).2 (icMod_of_summand_free hfree)

/-- Right multiplication by a matrix, as a left-linear map on row vectors. -/
def vecMulₗ (e : Matrix (Fin 2) (Fin 2) R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x := x ᵥ* e
  map_add' x y := Matrix.add_vecMul e x y
  map_smul' r x := Matrix.smul_vecMul r x e

/-- **Nonzero idempotents of `M₂(R)` are full** when f.g. left ideals of `R` are free. -/
theorem exists_sum_eq_one_matrix_two (hfree : ∀ I : Ideal R, I.FG → Module.Free R I)
    {e : Matrix (Fin 2) (Fin 2) R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ a b : Fin 2 → Matrix (Fin 2) (Fin 2) R, ∑ j, a j * e * b j = 1 := by
  classical
  set p := vecMulₗ e with hp
  have hpp : IsIdempotentElem p := by
    refine LinearMap.ext fun x => ?_
    change x ᵥ* e ᵥ* e = x ᵥ* e
    rw [Matrix.vecMul_vecMul, he.eq]
  obtain ⟨_, _⟩ := summand_free_finite hfree (LinearMap.IsIdempotentElem.isCompl hpp)
  have hnt : Nontrivial (LinearMap.range p) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply he0
    ext i k
    have := congrArg Subtype.val
      (Subsingleton.elim (⟨p (Pi.single i 1), LinearMap.mem_range_self p _⟩ :
        LinearMap.range p) 0)
    have := congrFun this k
    simpa [hp, vecMulₗ, Matrix.single_one_vecMul] using this
  let b := Module.Free.chooseBasis R (LinearMap.range p)
  obtain ⟨i0⟩ := b.index_nonempty
  set v : Fin 2 → R := (b i0 : Fin 2 → R) with hv
  have hpv : v ᵥ* e = v := (LinearMap.IsIdempotentElem.mem_range_iff hpp).mp (b i0).property
  let g : (Fin 2 → R) →ₗ[R] R := b.coord i0 ∘ₗ p.rangeRestrict
  set w : Fin 2 → R := fun k => g (Pi.single k 1) with hw
  have hg : ∀ x : Fin 2 → R, g x = ∑ k, x k * w k := by
    intro x
    conv_lhs => rw [show x = ∑ k, x k • (Pi.single k 1 : Fin 2 → R) from by
      ext m; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_smul, smul_eq_mul, hw]
  have hgv : g v = 1 := by
    change b.coord i0 (p.rangeRestrict v) = 1
    have : p.rangeRestrict v = b i0 := Subtype.ext hpv
    rw [this, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  have hs : ∑ k, (∑ m, v m * e m k) * w k = 1 := by
    have : ∑ k, (v ᵥ* e) k * w k = 1 := by rw [hpv, ← hg, hgv]
    exact this
  refine ⟨fun j => Matrix.of fun i k => if i = j then v k else 0,
    fun j => Matrix.of fun i k => if k = j then w i else 0, ?_⟩
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.one_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hs]

/-! ### The free algebra -/

theorem fa_hfree {K σ : Type*} [Field K] : ∀ I : Ideal (FA K σ), I.FG → Module.Free (FA K σ) I :=
  fun I _ => FA.free_of_ideal I

end MatrixFirIdempotents

end DartLean
