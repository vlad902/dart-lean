module

public import DartLean.Slop.Dimension.FlatDimensionChangeOfRings

@[expose] public section

/-!
# Weak global dimension `≤ 2` of a directed union

* `weakGlobalDim_le_of_fg_flat_comm` (commutative `R`): `fd (R/I) < n + 1` for every finitely
  generated ideal `I` gives `w.gl.dim R ≤ n` (the flat form of `weakGlobalDim_le_of_fg_comm`).
* `isFlat_ker_of_cover`, `weakGlobalDim_le_two_of_cover`: if every finite subset of a commutative
  ring `R` lies in the image of an injective ring map from a commutative ring of weak global
  dimension `≤ 2`, then `w.gl.dim R ≤ 2`.  The syzygy module `K = ker (Rᵐ → R)` of a finitely
  generated ideal is flat: a relation in `K` involves finitely many elements, which come from such
  a subring `P`, where the corresponding syzygy module is flat (`w.gl.dim P ≤ 2`) and the relation
  is trivial.  This is the case `n = 2` of I. Berstein, *On the dimension of modules and algebras
  IX: direct limits*, Nagoya Math. J. 13 (1958) 83–84 (`w.gl.dim lim Rᵢ ≤ sup w.gl.dim Rᵢ`),
  proved without `Tor`; no flatness of `R` over the subrings is needed.
-/

universe u

open CategoryTheory

namespace DartLean

namespace DirectedUnionWGD

open FlatChangeOfRings

variable {R : Type u} [CommRing R]

/-- **Flat form of `weakGlobalDim_le_of_fg_comm`**: if `fd (R/I) < n + 1` for every finitely
generated ideal `I` of the commutative ring `R`, then `w.gl.dim R ≤ n`. -/
theorem weakGlobalDim_le_of_fg_flat_comm (n : ℕ)
    (h : ∀ I : Ideal R, I.FG → HasFlatDimensionLT (n + 1) (ModuleCat.of R (R ⧸ I))) :
    weakGlobalDim R ≤ n := by
  rw [weakGlobalDim_le_natCast_iff]
  intro M
  refine WeakGlobalDimFG.hasFlatDimensionLT_of_ext n M fun J hJ x ↦ ?_
  refine WeakGlobalDimSymm.ext_rightDual_eq_zero_of_hasFlatDimensionLT n _ ?_ M x
  let e : R ≃+* Rᵐᵒᵖ := RingEquiv.toOpposite R
  let I : Ideal R := J.comap e
  have hI : I.FG := by
    rw [show I = J.map e.symm from (Ideal.map_symm e).symm]
    exact Ideal.FG.map hJ (e.symm : Rᵐᵒᵖ →+* R)
  have hIJ : I = J.map (e.symm : Rᵐᵒᵖ →+* R) := (Ideal.map_symm e).symm
  let q : (Rᵐᵒᵖ ⧸ J) ≃+* (R ⧸ I) := Ideal.quotientEquiv J I e.symm hIJ
  refine WeakGlobalDimSymm.hasFlatDimensionLT_of_semilinear e.symm (n + 1)
    (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) (ModuleCat.of R (R ⧸ I)) q.toAddEquiv
    (fun a m ↦ ?_) (h I hI)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
  change q (Ideal.Quotient.mk J (a * r)) = Ideal.Quotient.mk I (e.symm a * e.symm r)
  rw [Ideal.quotientEquiv_mk, map_mul]

/-- `x ↦ ∑ⱼ xⱼ gⱼ` on `Rᵐ`. -/
noncomputable abbrev L {S : Type u} [CommRing S] {m : ℕ} (g : Fin m → S) : (Fin m → S) →ₗ[S] S :=
  Fintype.linearCombination S g

/-- Over a commutative ring of weak global dimension `≤ 2`, syzygy modules of finitely generated
ideals are flat. -/
theorem isFlat_ker_of_weakGlobalDim_le_two {S : Type u} [CommRing S]
    (hS : weakGlobalDim S ≤ 2) {m : ℕ} (g : Fin m → S) : IsFlat S (LinearMap.ker (L g)) := by
  have h3 := (weakGlobalDim_le_natCast_iff S 2).mp hS (ModuleCat.of S (S ⧸ LinearMap.range (L g)))
  have hI : HasFlatDimensionLT 2 (ModuleCat.of S (LinearMap.range (L g))) :=
    hasFlatDimensionLT_of_exact (LinearMap.range (L g)).subtype (LinearMap.range (L g)).mkQ
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) 1
      (hasFlatDimensionLT_of_isFlat ((isFlat_iff_flat S).mpr inferInstance) 1) h3
  have hF : IsFlat S (Fin m → S) := (isFlat_iff_flat _).mpr inferInstance
  have h : IsFlat S (LinearMap.ker (L g).rangeRestrict) :=
    CountableWeakGlobalDimTwo.isFlat_ker_of_hasFlatDimensionLT_two hI hF
    (L g).rangeRestrict (LinearMap.surjective_rangeRestrict _)
  rw [LinearMap.ker_rangeRestrict] at h
  exact @h

/-- **Syzygies in a union of subrings of weak global dimension `≤ 2` are flat.** -/
theorem isFlat_ker_of_cover
    (hcov : ∀ s : Finset R, ∃ (P : Type u) (_ : CommRing P) (φ : P →+* R),
      Function.Injective φ ∧ (∀ y ∈ s, y ∈ Set.range φ) ∧ weakGlobalDim P ≤ 2)
    {m : ℕ} (g : Fin m → R) : IsFlat R (LinearMap.ker (L g)) := by
  classical
  intro l f x hx
  let s : Finset R := Finset.univ.image g ∪ Finset.univ.image f ∪
    Finset.univ.image (fun p : Fin l × Fin m ↦ (x p.1 : Fin m → R) p.2)
  obtain ⟨P, _, φ, hφ, hs, hP⟩ := hcov s
  have pre : ∀ y ∈ s, ∃ z, φ z = y := fun y hy ↦ hs y hy
  choose! ψ hψ using pre
  have hgs : ∀ j, g j ∈ s := fun j ↦ by simp [s]
  have hfs : ∀ i, f i ∈ s := fun i ↦ by simp [s]
  have hxs : ∀ i j, (x i : Fin m → R) j ∈ s := fun i j ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(i, j), rfl⟩
  let g' : Fin m → P := fun j ↦ ψ (g j)
  let f' : Fin l → P := fun i ↦ ψ (f i)
  let x₀ : Fin l → Fin m → P := fun i j ↦ ψ ((x i : Fin m → R) j)
  have hg' : ∀ j, φ (g' j) = g j := fun j ↦ hψ _ (hgs j)
  have hf' : ∀ i, φ (f' i) = f i := fun i ↦ hψ _ (hfs i)
  have hx' : ∀ i j, φ (x₀ i j) = (x i : Fin m → R) j := fun i j ↦ hψ _ (hxs i j)
  have hmem : ∀ i, x₀ i ∈ LinearMap.ker (L g') := fun i ↦ by
    rw [LinearMap.mem_ker]
    apply hφ
    have := (x i).property
    rw [LinearMap.mem_ker] at this
    simp only [L, Fintype.linearCombination_apply, smul_eq_mul, map_sum, map_mul, hg', hx',
      map_zero] at this ⊢
    exact this
  let x' : Fin l → LinearMap.ker (L g') := fun i ↦ ⟨x₀ i, hmem i⟩
  have hrel : ∑ i, f' i • x' i = 0 := by
    refine Subtype.ext (funext fun j ↦ hφ ?_)
    have := congrArg (fun v : LinearMap.ker (L g) ↦ (v : Fin m → R) j) hx
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
    simp only [x', Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, map_sum, map_mul, hf', hx', map_zero]
    exact this
  obtain ⟨k, a, y, hxa, ha⟩ := isFlat_ker_of_weakGlobalDim_le_two hP g' hrel
  have hyR : ∀ j, (fun t ↦ φ ((y j : Fin m → P) t)) ∈ LinearMap.ker (L g) := fun j ↦ by
    have := (y j).property
    rw [LinearMap.mem_ker] at this ⊢
    simp only [L, Fintype.linearCombination_apply, smul_eq_mul] at this ⊢
    simp_rw [← hg', ← map_mul, ← map_sum, this, map_zero]
  refine ⟨k, fun i j ↦ φ (a i j), fun j ↦ ⟨_, hyR j⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Subtype.ext (funext fun t ↦ ?_)
    have := congrArg (fun v : LinearMap.ker (L g') ↦ φ ((v : Fin m → P) t)) (hxa i)
    simp only [x', Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, hx'] at this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact this
  · have := congrArg φ (ha j)
    simp only [map_sum, map_mul, hf', map_zero] at this
    exact this

/-- **A union of subrings of weak global dimension `≤ 2` has weak global dimension `≤ 2`.** -/
theorem weakGlobalDim_le_two_of_cover
    (hcov : ∀ s : Finset R, ∃ (P : Type u) (_ : CommRing P) (φ : P →+* R),
      Function.Injective φ ∧ (∀ y ∈ s, y ∈ Set.range φ) ∧ weakGlobalDim P ≤ 2) :
    weakGlobalDim R ≤ 2 := by
  refine weakGlobalDim_le_of_fg_flat_comm 2 fun I hI ↦ ?_
  obtain ⟨m, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : Submodule.span R (Set.range g) = LinearMap.range (L g) := by
    rw [Fintype.range_linearCombination]
  rw [hrange]
  -- `0 → K → Rᵐ → I → 0` and `0 → I → R → R/I → 0`
  have hK : IsFlat R (LinearMap.ker (L g)) := isFlat_ker_of_cover hcov g
  have hI2 : HasFlatDimensionLT 2 (ModuleCat.of R (LinearMap.range (L g))) := by
    refine (hasFlatDimensionLT_succ_iff_ker 1 _).mpr ⟨ModuleCat.of R (Fin m → R),
      ModuleCat.ofHom (L g).rangeRestrict, (isFlat_iff_flat _).mpr inferInstance,
      LinearMap.surjective_rangeRestrict _, ?_⟩
    refine (hasFlatDimensionLT_one_iff' _).mpr ?_
    change IsFlat R (LinearMap.ker (L g).rangeRestrict)
    rw [LinearMap.ker_rangeRestrict]
    exact @hK
  refine (hasFlatDimensionLT_succ_iff_ker 2 _).mpr ⟨ModuleCat.of R R,
    ModuleCat.ofHom (LinearMap.range (L g)).mkQ, (isFlat_iff_flat _).mpr inferInstance,
    Submodule.mkQ_surjective _, ?_⟩
  change HasFlatDimensionLT 2 (ModuleCat.of R (LinearMap.ker (LinearMap.range (L g)).mkQ))
  rw [Submodule.ker_mkQ]
  exact hI2

end DirectedUnionWGD

end DartLean
