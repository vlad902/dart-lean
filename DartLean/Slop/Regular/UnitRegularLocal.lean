module

public import DartLean.Slop.Regular.StableRange
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.TensorProduct.Pi

@[expose] public section

namespace DartLean

/-! # Local unit-regularity

* `UnitRegularLocal.isUnitRegular_of_forall_mem_range`: if every element of `R` is hit by a ring
  homomorphism `B → R` from a unit-regular ring `B`, then `R` is unit-regular (a unit of `B` maps
  to a unit of `R`). Typical use: every element lies in a unital subring that is semisimple.
* `UnitRegularLocal.blockHom`: for `V = E ⊕ E'` over a field `K`, the `K`-algebra map
  `End E × K → End V`, `(g, λ) ↦ g ⊕ λ·1_{E'}`.
* `UnitRegularLocal.exists_isCompl_of_fg`: finitely many finite-rank endomorphisms `f` of a vector
  space admit `V = E ⊕ E'` with `E` finite-dimensional, `range f ≤ E` and `E' ≤ ker f`.
* `UnitRegularLocal.isSemisimpleRing_tensor_matrix_prod`: `(Mₙ(K) × K) ⊗_K (Mₙ(K) × K)` is
  semisimple.
-/

namespace UnitRegularLocal

universe u v

/-- **Unit-regularity from unit-regular "local" pieces.** If every `x : R` lies in the range of a
ring homomorphism from a unit-regular ring, then `R` is unit-regular. -/
theorem isUnitRegular_of_forall_mem_range {R : Type u} [Ring R]
    (h : ∀ x : R, ∃ (B : Type v) (_ : Ring B) (φ : B →+* R), IsUnitRegular B ∧ x ∈ Set.range φ) :
    IsUnitRegular R := by
  intro x
  obtain ⟨B, _, φ, hB, b, rfl⟩ := h x
  obtain ⟨u, hu⟩ := hB b
  refine ⟨Units.map φ.toMonoidHom u, ?_⟩
  conv_lhs => rw [hu]
  simp [map_mul]

/-! ## Block endomorphisms -/

section Block

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {E E' : Submodule K V} (h : IsCompl E E')

/-- The underlying linear map of `blockHom`: `v ↦ g(π v) + λ (v - π v)`, `π` the projection onto
`E` along `E'`. -/
noncomputable def blockFun (p : Module.End K E × K) : Module.End K V :=
  E.subtype ∘ₗ p.1 ∘ₗ E.projectionOnto E' h +
    p.2 • (LinearMap.id - E.subtype ∘ₗ E.projectionOnto E' h)

theorem blockFun_apply (p : Module.End K E × K) (v : V) :
    blockFun h p v = (p.1 (E.projectionOnto E' h v) : V) +
      p.2 • (v - (E.projectionOnto E' h v : V)) := rfl

theorem projectionOnto_blockFun (p : Module.End K E × K) (v : V) :
    E.projectionOnto E' h (blockFun h p v) = p.1 (E.projectionOnto E' h v) := by
  rw [blockFun_apply, map_add, map_smul, map_sub, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_left, sub_self, smul_zero, add_zero]

/-- `(g, λ) ↦ g ⊕ λ·1_{E'}` as a `K`-algebra homomorphism `End E × K → End V`. -/
noncomputable def blockHom : Module.End K E × K →ₐ[K] Module.End K V where
  toFun := blockFun h
  map_one' := by
    ext v
    simp [blockFun_apply]
  map_mul' p q := by
    ext v
    change blockFun h (p * q) v = blockFun h p (blockFun h q v)
    rw [blockFun_apply h p (blockFun h q v), projectionOnto_blockFun]
    simp only [blockFun_apply, Prod.fst_mul, Prod.snd_mul, mul_apply_eq_comp, smul_sub,
      smul_add, mul_smul]
    abel
  map_zero' := by
    ext v
    simp [blockFun_apply]
  map_add' p q := by
    ext v
    simp only [LinearMap.add_apply, blockFun_apply, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, add_smul]
    abel
  commutes' c := by
    ext v
    simp [blockFun_apply, Algebra.algebraMap_eq_smul_one, smul_sub]

theorem blockHom_apply (p : Module.End K E × K) (v : V) :
    blockHom h p v = (p.1 (E.projectionOnto E' h v) : V) +
      p.2 • (v - (E.projectionOnto E' h v : V)) := rfl

/-- `blockHom (g, λ) - λ` has range inside `E`. -/
theorem range_blockHom_sub_le (p : Module.End K E × K) :
    LinearMap.range (blockHom h p - algebraMap K (Module.End K V) p.2) ≤ E := by
  rintro _ ⟨v, rfl⟩
  have : (blockHom h p - algebraMap K (Module.End K V) p.2) v =
      (p.1 (E.projectionOnto E' h v) : V) - p.2 • (E.projectionOnto E' h v : V) := by
    rw [LinearMap.sub_apply, blockHom_apply, Module.algebraMap_end_apply, smul_sub]
    abel
  rw [this]
  exact E.sub_mem (Submodule.coe_mem _) (E.smul_mem _ (Submodule.coe_mem _))

/-- A map with range in `E` killing `E'` is `blockHom (f|_E, 0)`. -/
theorem blockHom_restrict {f : Module.End K V} (hr : LinearMap.range f ≤ E)
    (hk : E' ≤ LinearMap.ker f) :
    blockHom h (f.restrict (p := E) (q := E) (fun x _ => hr ⟨x, rfl⟩), 0) = f := by
  ext v
  rw [blockHom_apply, zero_smul, add_zero, LinearMap.coe_restrict_apply]
  have h1 : v - (E.projectionOnto E' h v : V) ∈ E' := by
    have := E.sub_projection_mem h v
    rwa [Submodule.projection_apply] at this
  have h2 : f (v - (E.projectionOnto E' h v : V)) = 0 := hk h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

variable {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n K E)

/-- `blockHom` precomposed with `Mₙ(K) ≅ End E` (from a basis `b` of `E`). -/
noncomputable def blockHomMat : Matrix n n K × K →ₐ[K] Module.End K V :=
  (blockHom h).comp ((Matrix.toLinAlgEquiv b).toAlgHom.prodMap (AlgHom.id K K))

theorem blockHomMat_apply (p : Matrix n n K × K) :
    blockHomMat h b p = blockHom h (Matrix.toLinAlgEquiv b p.1, p.2) := rfl

theorem range_blockHomMat_sub_le (p : Matrix n n K × K) :
    LinearMap.range (blockHomMat h b p - algebraMap K (Module.End K V) p.2) ≤ E :=
  range_blockHom_sub_le h _

theorem exists_blockHomMat_eq {f : Module.End K V} (hr : LinearMap.range f ≤ E)
    (hk : E' ≤ LinearMap.ker f) : ∃ p, blockHomMat h b p = f :=
  ⟨((Matrix.toLinAlgEquiv b).symm (f.restrict (p := E) (q := E) (fun x _ => hr ⟨x, rfl⟩)), 0), by
    rw [blockHomMat_apply, AlgEquiv.apply_symm_apply, blockHom_restrict h hr hk]⟩

end Block

/-! ## Splitting off finitely many finite-rank maps -/

section Split

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Finitely many finite-rank endomorphisms live on a finite-dimensional block.** For a finite
set `s` of endomorphisms with finitely generated range, `V = E ⊕ E'` with `E` finitely generated,
`range f ≤ E` and `E' ≤ ker f` for all `f ∈ s`. -/
theorem exists_isCompl_of_fg (s : Finset (Module.End K V))
    (hs : ∀ f ∈ s, (LinearMap.range f).FG) :
    ∃ E E' : Submodule K V, E.FG ∧ IsCompl E E' ∧
      ∀ f ∈ s, LinearMap.range f ≤ E ∧ E' ≤ LinearMap.ker f := by
  classical
  set W : Submodule K V := s.sup fun f => LinearMap.range f with hW
  have hWfg : W.FG := Submodule.fg_finset_sup s _ hs
  have hfW : ∀ f ∈ s, LinearMap.range f ≤ W := fun f hf => Finset.le_sup (f := fun f =>
    LinearMap.range f) hf
  have : Module.Finite K W := Module.Finite.iff_fg.mpr hWfg
  let F : V →ₗ[K] (s → W) := LinearMap.pi fun f : s =>
    LinearMap.codRestrict W f.val fun v => hfW f.val f.property ⟨v, rfl⟩
  set Kr := LinearMap.ker F with hKr
  have hKrf : ∀ f ∈ s, Kr ≤ LinearMap.ker f := by
    intro f hf v hv
    have := congrFun (LinearMap.mem_ker.mp hv) ⟨f, hf⟩
    simpa [F] using congrArg Subtype.val this
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Kr
  have hCfg : C.FG := by
    have e : C ≃ₗ[K] LinearMap.range F :=
      (Submodule.quotientEquivOfIsCompl Kr C hC).symm ≪≫ₗ F.quotKerEquivRange
    have : Module.Finite K C := Module.Finite.equiv e.symm
    exact Module.Finite.iff_fg.mp inferInstance
  set E := W ⊔ C with hE
  obtain ⟨⟨E', hE'Kr⟩, hc⟩ := exists_isCompl (⟨E ⊓ Kr, (inf_le_right : E ⊓ Kr ≤ Kr)⟩ : Set.Iic Kr)
  rw [Set.Iic.isCompl_iff] at hc
  obtain ⟨hdis, hsup⟩ := hc
  simp only at hdis hsup
  refine ⟨E, E', hWfg.sup hCfg, ⟨?_, ?_⟩, fun f hf => ⟨(hfW f hf).trans le_sup_left,
    (Set.mem_Iic.mp hE'Kr).trans (hKrf f hf)⟩⟩
  · rw [disjoint_iff] at hdis ⊢
    rw [← hdis, inf_assoc, inf_eq_right.mpr (Set.mem_Iic.mp hE'Kr)]
  · rw [codisjoint_iff, eq_top_iff, ← hC.sup_eq_top]
    refine sup_le ?_ (le_sup_of_le_left (le_sup_right : C ≤ E))
    rw [← hsup]
    exact sup_le_sup_right inf_le_left _
end Split

/-! ## `(Mₙ(K) × K) ⊗ (Mₙ(K) × K)` is semisimple -/

section Tensor

open scoped TensorProduct

variable (K : Type*) [Field K] (n : ℕ)

/-- `Mₙ(K) ⊗_K Mₙ(K) ≅ M_{n²}(K)` is semisimple. -/
theorem isSemisimpleRing_matrix_tensor_matrix :
    IsSemisimpleRing (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) :=
  (Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K).symm.toRingEquiv.isSemisimpleRing

/-- `(Mₙ(K) × K) ⊗_K (Mₙ(K) × K)` is semisimple. -/
theorem isSemisimpleRing_tensor_matrix_prod :
    IsSemisimpleRing ((Matrix (Fin n) (Fin n) K × K) ⊗[K] (Matrix (Fin n) (Fin n) K × K)) := by
  let M := Matrix (Fin n) (Fin n) K
  have h1 : IsSemisimpleRing (M ⊗[K] M) := isSemisimpleRing_matrix_tensor_matrix K n
  have h2 : IsSemisimpleRing (M ⊗[K] K) :=
    (Algebra.TensorProduct.rid K K M).symm.toRingEquiv.isSemisimpleRing
  have h3 : IsSemisimpleRing (M ⊗[K] (M × K)) :=
    (Algebra.TensorProduct.prodRight K K M M K).symm.toRingEquiv.isSemisimpleRing
  have h4 : IsSemisimpleRing ((M × K) ⊗[K] M) :=
    (Algebra.TensorProduct.comm K M (M × K)).toRingEquiv.isSemisimpleRing
  have h5 : IsSemisimpleRing ((M × K) ⊗[K] K) :=
    (Algebra.TensorProduct.rid K K (M × K)).symm.toRingEquiv.isSemisimpleRing
  exact (Algebra.TensorProduct.prodRight K K (M × K) M K).symm.toRingEquiv.isSemisimpleRing

end Tensor

end UnitRegularLocal

end DartLean
