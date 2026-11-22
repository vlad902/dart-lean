module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric

@[expose] public section

universe u

open CategoryTheory Limits

namespace DartLean

/-! # Flatness over a noncommutative ring: kernels, products, f.p. flat ⟹ projective

Flatness of a left module over an arbitrary ring is `DartLean.IsFlat` (Lazard's equational
criterion, `DartLean/Slop/Dimension/GlobalDimension.lean`).  This file adds:

* `IsFlat.exists_matrix` — the *multi-relation* equational criterion: a family of relations
  `∑ⱼ A i j • y j = 0` (`i : Fin m`) in a flat module is trivialised by one factorisation
  `y = B z` with `A B = 0` (induction on `m`);
* `IsFlat.of_exact` — the kernel of a surjection from a flat module onto a flat module is flat;
* `IsFlat.prod` — a product of two flat modules is flat;
* `isFlat_ideal_of_weakGlobalDim_le_one` — weak global dimension `≤ 1` makes every left ideal
  flat (noncommutative port of `flat_ideal_of_weakGlobalDim_le_one`);
* `projective_of_isFlat_of_finitePresentation` — a finitely presented flat left module is
  projective (Lambek's `F⁺` injective + `projective_of_baer_rightDual`). -/

variable {R : Type u} [Ring R]

/-- **Multi-relation equational criterion.** In a flat left module, if `∑ⱼ A i j • y j = 0` for
every `i`, then `y j = ∑ₗ B j l • z l` with `∑ⱼ A i j * B j l = 0` for all `i, l`. -/
theorem IsFlat.exists_matrix {F : Type*} [AddCommGroup F] [Module R F] (hF : IsFlat R F) :
    ∀ {m n : ℕ} (A : Fin m → Fin n → R) (y : Fin n → F), (∀ i, ∑ j, A i j • y j = 0) →
      ∃ (k : ℕ) (B : Fin n → Fin k → R) (z : Fin k → F),
        (∀ j, y j = ∑ l, B j l • z l) ∧ ∀ i l, ∑ j, A i j * B j l = 0 := by
  intro m
  induction m with
  | zero =>
    intro n A y _
    refine ⟨n, fun j l ↦ if j = l then 1 else 0, y, fun j ↦ ?_, fun i ↦ i.elim0⟩
    simp
  | succ m ih =>
    intro n A y hA
    obtain ⟨k₁, a, y₁, hya, ha⟩ := hF (hA 0)
    set A' : Fin m → Fin k₁ → R := fun i l ↦ ∑ j, A i.succ j * a j l with hA'
    have hA'y : ∀ i, ∑ l, A' i l • y₁ l = 0 := by
      intro i
      have := hA i.succ
      simp_rw [hya, Finset.smul_sum, smul_smul] at this
      rw [Finset.sum_comm] at this
      simpa [A', Finset.sum_smul] using this
    obtain ⟨k, B', z, hyB, hB⟩ := ih A' y₁ hA'y
    refine ⟨k, fun j p ↦ ∑ l, a j l * B' l p, z, fun j ↦ ?_, fun i p ↦ ?_⟩
    · rw [hya j]
      simp_rw [hyB, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    · have key : ∑ j, A i j * ∑ l, a j l * B' l p = ∑ l, (∑ j, A i j * a j l) * B' l p := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [key]
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [ha]
      · exact hB i p

/-- **The kernel of a surjection between flat modules is flat** (any ring): if
`0 → M → N → P → 0` is exact with `N`, `P` flat, then `M` is flat. -/
theorem IsFlat.of_exact {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (hN : IsFlat R N) (hP : IsFlat R P)
    (g : M →ₗ[R] N) (f : N →ₗ[R] P) (hg : Function.Injective g) (hf : Function.Surjective f)
    (H : Function.Exact g f) : IsFlat R M := by
  intro l c x hx
  have hx' : ∑ i, c i • g (x i) = 0 := by
    have := congrArg g hx
    simpa [map_sum] using this
  obtain ⟨k, a, y, hya, hca⟩ := hN hx'
  have hfy : ∀ i, ∑ j, a i j • f (y j) = 0 := by
    intro i
    have := congrArg f (hya i)
    rw [show f (g (x i)) = 0 from H.apply_apply_eq_zero _] at this
    simpa [map_sum] using this.symm
  obtain ⟨q, B, z, hyB, hB⟩ := hP.exists_matrix a (fun j ↦ f (y j)) hfy
  choose w hw using fun p ↦ hf (z p)
  have hmem : ∀ j, ∃ u, g u = y j - ∑ p, B j p • w p := by
    intro j
    apply (H _).mp
    simp [map_sum, hw, ← hyB j]
  choose u hu using hmem
  refine ⟨k, a, u, fun i ↦ hg ?_, hca⟩
  have hsplit : ∑ j, a i j • (∑ p, B j p • w p) = 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hB i, zero_smul, Finset.sum_const_zero]
  simp only [map_sum, map_smul, hu, smul_sub, Finset.sum_sub_distrib, hsplit, sub_zero]
  exact hya i

/-- **A product of two flat modules is flat** (any ring). -/
theorem IsFlat.prod {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsFlat R M) (hN : IsFlat R N) : IsFlat R (M × N) := by
  intro l c x hx
  obtain ⟨k₁, a₁, y₁, hy₁, ha₁⟩ := hM (f := c) (x := fun i ↦ (x i).1)
    (by simpa [Prod.fst_sum] using congrArg Prod.fst hx)
  obtain ⟨k₂, a₂, y₂, hy₂, ha₂⟩ := hN (f := c) (x := fun i ↦ (x i).2)
    (by simpa [Prod.snd_sum] using congrArg Prod.snd hx)
  refine isTrivialRelation_of_fintype (κ := Fin k₁ ⊕ Fin k₂)
    (fun i ↦ Sum.elim (a₁ i) (a₂ i)) (Sum.elim (fun j ↦ ((y₁ j, 0) : M × N)) fun j ↦ (0, y₂ j))
    (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Fintype.sum_sum_type]
    ext
    · simp [hy₁ i, Prod.fst_sum]
    · simp [hy₂ i, Prod.snd_sum]
  · cases j with
    | inl j => exact ha₁ j
    | inr j => exact ha₂ j

/-- **Weak global dimension `≤ 1` ⟹ every left ideal is flat** (any ring).  From a flat
resolution `0 → K → F → R/I → 0` and a lift `f₀ ∈ F` of `1`, the sequence
`0 → I → K × R → F → 0`, `r ↦ (-r f₀, r)`, `(k, r) ↦ k + r f₀`, is exact with flat middle and
right terms, so `I` is flat by `IsFlat.of_exact`. -/
theorem isFlat_ideal_of_weakGlobalDim_le_one (h : weakGlobalDim R ≤ 1) (I : Ideal R) :
    IsFlat R I := by
  have h' : weakGlobalDim R ≤ ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
  obtain ⟨F, f, hF, hepi, hK⟩ :=
    (weakGlobalDim_le_natCast_iff R 1).mp h' (ModuleCat.of R (R ⧸ I))
  have hK' : IsFlat R (kernel f : ModuleCat.{u} R) := (hasFlatDimensionLT_one_iff' _).mp hK
  have hKflat : IsFlat R (LinearMap.ker f.hom) :=
    hK'.of_linearEquiv (ModuleCat.kernelIsoKer f).toLinearEquiv
  have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hepi
  set K := LinearMap.ker f.hom
  obtain ⟨f₀, hf₀⟩ := hsurj (I.mkQ 1)
  have hmem : ∀ r : I, -((r : R) • f₀) ∈ K := fun r => by
    have : I.mkQ (r : R) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr r.property
    simp only [K, LinearMap.mem_ker, map_neg, map_smul, hf₀, neg_eq_zero]
    rw [← map_smul, smul_eq_mul, mul_one]
    exact this
  let g : I →ₗ[R] K × R :=
    LinearMap.prod (LinearMap.codRestrict K (-(LinearMap.toSpanSingleton R F f₀ ∘ₗ I.subtype))
      hmem) I.subtype
  let ψ : K × R →ₗ[R] F := K.subtype.coprod (LinearMap.toSpanSingleton R F f₀)
  have hKR : IsFlat R (K × R) := hKflat.prod (isFlat_of_projective R)
  have hgi : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (congrArg Prod.snd hxy)
  have hψs : Function.Surjective ψ := by
    intro z
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (f.hom z)
    refine ⟨(⟨z - r • f₀, ?_⟩, r), ?_⟩
    · simp only [K, LinearMap.mem_ker, map_sub, map_smul, hf₀]
      rw [← hr]
      change Submodule.Quotient.mk r - r • Submodule.Quotient.mk (p := I) 1 = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, sub_self]
    · simp [ψ]
  have hex : Function.Exact g ψ := by
    rintro ⟨k, r⟩
    constructor
    · intro h0
      have h1 : (k : F) + r • f₀ = 0 := by simpa [ψ] using h0
      have hrI : r ∈ I := by
        have := congrArg f.hom h1
        have hk : f.hom k = 0 := k.property
        rw [map_add, hk, map_smul, hf₀, zero_add, map_zero] at this
        rw [← Submodule.Quotient.mk_eq_zero I]
        change r • Submodule.Quotient.mk (p := I) (1 : R) = 0 at this
        rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
      refine ⟨⟨r, hrI⟩, Prod.ext (Subtype.ext ?_) rfl⟩
      exact neg_eq_of_add_eq_zero_left h1
    · rintro ⟨i, hi⟩
      rw [← hi]
      simp [g, ψ, LinearMap.codRestrict]
  intro l c x hx
  exact IsFlat.of_exact hKR hF g ψ hgi hψs hex hx

/-- **A finitely presented flat left module is projective** (any ring). -/
theorem projective_of_isFlat_of_finitePresentation {M : Type u} [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] (hM : IsFlat R M) : Module.Projective R M := by
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R M
  refine projective_of_baer_rightDual f hf g ?_ (baer_rightDual_of_isFlat hM)
  exact (LinearMap.exact_iff.mp hfg).symm

end DartLean
