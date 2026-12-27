module

public import DartLean.Slop.RingTheorems.T_100034
public import DartLean.Slop.Dimension.CountableWeakGlobalDimTwo

@[expose] public section

universe u

open CategoryTheory Limits

namespace DartLean

/-! # Weak global dimension `≤ 1` from flat (principal) left ideals

* `WeakGlobalDimPrincipalFlat.isFlat_supported` — if every left ideal is flat, so is every
  submodule of a free module supported on finitely many coordinates (induction on the support,
  peeling off one coordinate with `IsFlat.of_extension`).
* `weakGlobalDim_le_one_of_isFlat_fg_ideal` — **every f.g. left ideal flat ⟹ `w.gl.dim ≤ 1`**
  (Lam, *Lectures on Modules and Rings*, Lemma (4.66) and footnote 37: these are exactly the rings
  of weak dimension `≤ 1`).
* `isFlat_span_singleton_of_pf` — **a principal left ideal `Rx` is flat as soon as every
  `a ∈ l.ann(x)` has a `c` with `a c = 0`, `c x = x`**: a relation `∑ fᵢ (rᵢ x) = 0` is trivialized
  through the single generator `x` with coefficients `rᵢ c`.
* `weakGlobalDim_le_one_of_isBezout_of_pf` — the two together for a left Bezout ring.
-/

namespace WeakGlobalDimPrincipalFlat

variable {R : Type u} [Ring R]

/-- Every left ideal is flat as soon as every finitely generated one is. -/
theorem isFlat_ideal_of_fg (h : ∀ I : Ideal R, I.FG → IsFlat R I) (I : Ideal R) :
    IsFlat R I :=
  isFlat_of_injective_of_forall_fg_isFlat I.subtype Subtype.val_injective h

/-- **Submodules of finitely supported free modules are flat** when all left ideals are. -/
theorem isFlat_supported (h : ∀ I : Ideal R, IsFlat R I) {ι : Type u} (s : Finset ι) :
    ∀ N : Submodule R (ι →₀ R), N ≤ Finsupp.supported R R (s : Set ι) → IsFlat R N := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro N hN
      have hbot : N = ⊥ := by
        refine eq_bot_iff.mpr fun v hv => ?_
        have := hN hv
        rw [Finset.coe_empty, Finsupp.supported_empty] at this
        exact this
      subst hbot
      intro _ _ _ hx
      exact isFlat_of_subsingleton (R := R) ↥(⊥ : Submodule R (ι →₀ R)) hx
  | insert t s ht ih =>
      intro N hN
      -- the coordinate `t`, restricted to `N`
      obtain ⟨I, f, hf, hfv⟩ : ∃ (I : Ideal R) (f : N →ₗ[R] I), Function.Surjective f ∧
          ∀ v : N, (f v : R) = (v : ι →₀ R) t :=
        ⟨_, ((FunLike.evalLinearMap R (ι →₀ R) t).comp N.subtype).rangeRestrict,
          LinearMap.surjective_rangeRestrict _, fun _ => rfl⟩
      -- the kernel, as a submodule of the ambient free module
      let N' : Submodule R (ι →₀ R) := N ⊓ LinearMap.ker (FunLike.evalLinearMap R (ι →₀ R) t)
      have hN' : N' ≤ Finsupp.supported R R (s : Set ι) := by
        rintro v ⟨hvN, hvK⟩
        have hvt : v t = 0 := hvK
        rw [Finsupp.mem_supported]
        intro j hj
        have hj' : j ∈ (insert t s : Finset ι) := by
          have := hN hvN
          rw [Finsupp.mem_supported] at this
          exact_mod_cast this hj
        rcases Finset.mem_insert.mp hj' with rfl | hjs
        · exact absurd hvt (Finsupp.mem_support_iff.mp hj)
        · exact_mod_cast hjs
      have hle : N' ≤ N := inf_le_left
      have hex : Function.Exact (Submodule.inclusion hle)
          ({ toFun := f, map_add' := f.map_add, map_smul' := f.map_smul } : N →ₗ[R] I) := by
        intro y
        change f y = 0 ↔ _
        constructor
        · intro hy
          have hyt : (y : ι →₀ R) t = 0 := by
            rw [← hfv, hy]
            rfl
          exact ⟨⟨y, y.property, hyt⟩, rfl⟩
        · rintro ⟨z, rfl⟩
          refine Subtype.ext ?_
          rw [hfv]
          exact z.property.2
      intro _ _ _ hrel
      exact CountableWeakGlobalDimTwo.IsFlat.of_extension (ih N' hN') (h I)
        (Submodule.inclusion hle) _ (Submodule.inclusion_injective hle) (fun y => hf y) hex hrel

/-- **Every finitely generated left ideal flat ⟹ weak global dimension `≤ 1`.** -/
theorem weakGlobalDim_le_one_of_isFlat_fg_ideal (h : ∀ I : Ideal R, I.FG → IsFlat R I) :
    weakGlobalDim R ≤ 1 := by
  classical
  have hI := isFlat_ideal_of_fg h
  have hcast : ((1 : ℕ) : WithBot ℕ∞) = 1 := by norm_num
  rw [← hcast, weakGlobalDim_le_natCast_iff]
  intro M
  refine ⟨ModuleCat.of R (M →₀ R),
    ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)), isFlat_finsupp _, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.linearCombination_id_surjective R M
  · rw [hasFlatDimensionLT_one_iff']
    refine isFlat_of_injective_of_forall_fg_isFlat
      (kernel.ι (ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)))).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance) fun N hN => ?_
    obtain ⟨G, hG⟩ := hN
    refine isFlat_supported hI (G.biUnion Finsupp.support) N ?_
    rw [← hG, Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro j hj
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, hj⟩)

/-- **A principal left ideal `Rx` is flat** if for every `a` with `a x = 0` there is `c` with
`a c = 0` and `c x = x`. -/
theorem isFlat_span_singleton_of_pf {x : R}
    (h : ∀ a : R, a * x = 0 → ∃ c : R, a * c = 0 ∧ c * x = x) :
    IsFlat R (Ideal.span ({x} : Set R)) := by
  intro l f m hm
  choose r hr using fun i => Submodule.mem_span_singleton.mp (m i).property
  have hrel : (∑ i, f i * r i) * x = 0 := by
    have := congrArg Subtype.val hm
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, ZeroMemClass.coe_zero] at this
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [mul_assoc, ← smul_eq_mul (r i), hr i]
  obtain ⟨c, hac, hcx⟩ := h _ hrel
  refine ⟨1, fun i _ => r i * c, fun _ => ⟨x, Ideal.subset_span rfl⟩, fun i => ?_, fun _ => ?_⟩
  · refine Subtype.ext ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, Submodule.coe_smul, smul_eq_mul]
    rw [mul_assoc, hcx, ← smul_eq_mul, hr i]
  · rw [← hac, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- **A left Bezout ring whose principal left ideals satisfy the annihilator condition of
`isFlat_span_singleton_of_pf` has weak global dimension `≤ 1`.** -/
theorem weakGlobalDim_le_one_of_isBezout_of_pf [IsBezout R]
    (h : ∀ x a : R, a * x = 0 → ∃ c : R, a * c = 0 ∧ c * x = x) : weakGlobalDim R ≤ 1 := by
  refine weakGlobalDim_le_one_of_isFlat_fg_ideal fun I hI => ?_
  obtain ⟨x, hx⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  rw [hx]
  exact isFlat_span_singleton_of_pf (h x)

end WeakGlobalDimPrincipalFlat

end DartLean
