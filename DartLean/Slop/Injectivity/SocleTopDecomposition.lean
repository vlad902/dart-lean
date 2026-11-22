module

public import DartLean.Slop.Injectivity.NakayamaPermutation
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

universe u

/-! # Socle and top of a semiprimary left self-injective ring as products over idempotents

For a semiprimary ring `R` with `_R R` injective (e.g. a quasi-Frobenius ring), write
`1 = ∑ eᵢ` with orthogonal idempotents whose tops `R ⧸ topKernel eᵢ` are simple.  Then each
`Reᵢ` has a simple essential socle `Sᵢ`, `soc(_R R) ≅ ∏ᵢ Sᵢ` (via `s ↦ (s eᵢ)ᵢ`, using that
`soc(R) = r(J)` is a right ideal), and `R ⧸ J ≅ ∏ᵢ R ⧸ topKernel eᵢ` (via `x ↦ (x̄)ᵢ`).  This
is the common first step of the "Frobenius" criteria `T_100890` and `T_100932`.
-/

variable {R : Type u} [Ring R]

/-- For a semiprimary ring with `_R R` injective, decompose `1 = ∑ eᵢ` with simple tops; then
`soc(_R R) ≅ ∏ᵢ Sᵢ` with `Sᵢ` the simple essential socle of `Reᵢ`, and
`R ⧸ J ≅ ∏ᵢ R ⧸ topKernel eᵢ`. -/
theorem exists_socle_equiv_pi_of_injective [IsSemiprimaryRing R] (hinj : Module.Injective R R) :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧
      (∀ i, (topKernel R (e i)).IsMaximal) ∧
      ∃ S : Fin n → Ideal R, (∀ i, IsSimpleModule R ↥(S i)) ∧
        (∀ i, IsEssentialIn (S i) (Ideal.span {e i})) ∧
        Nonempty (↥(Ring.socle R) ≃ₗ[R] ∀ i, ↥(S i)) ∧
        Nonempty ((R ⧸ Ring.jacobson R) ≃ₗ[R] ∀ i, R ⧸ topKernel R (e i)) := by
  classical
  obtain ⟨n, e, hcomp, hmaxi⟩ := exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := fun i =>
    isPrimitiveIdempotent_of_isMaximal_topKernel (hcomp.idem i) (hmaxi i)
  choose S hSsimple hSess using fun i => exists_isSimpleModule_isEssentialIn hinj (hprim i)
  have hspan : ∀ i {x : R}, x ∈ (Ideal.span {e i} : Ideal R) ↔ x * e i = x := fun i _ =>
    TauCeti.mem_span_singleton_iff_mul_eq_self (hcomp.idem i)
  have hsum : ∀ x : R, x = ∑ i, x * e i := fun x => by
    rw [← Finset.mul_sum, hcomp.complete, mul_one]
  have hsoc := socle_eq_rightAnnihilatorIdeal_jacobson R
  have hsocR : ∀ {s : R} (r : R), s ∈ Ring.socle R → s * r ∈ Ring.socle R := by
    intro s r hs
    rw [hsoc, mem_rightAnnihilatorIdeal] at hs ⊢
    intro j hj
    rw [← mul_assoc, hs j hj, zero_mul]
  -- `W i = soc ∩ R eᵢ` is the simple socle `Sᵢ` of `R eᵢ`.
  set W : Fin n → Ideal R := fun i => Ring.socle R ⊓ Ideal.span {e i} with hWdef
  have hW : ∀ i, W i = S i := by
    intro i
    refine le_antisymm ?_ (le_inf (TauCeti.le_socle (hSsimple i)) (hSess i).le)
    intro x hx
    set N : Submodule R ↥(Ring.socle R) :=
      Submodule.comap (Ring.socle R).subtype (Ideal.span {e i} : Submodule R R)
    have hxN : (⟨x, hx.1⟩ : ↥(Ring.socle R)) ∈ N := hx.2
    rw [← IsSemisimpleModule.sSup_simples_le N] at hxN
    have hle : sSup {m : Submodule R ↥(Ring.socle R) | IsSimpleModule R m ∧ m ≤ N} ≤
        Submodule.comap (Ring.socle R).subtype (S i : Submodule R R) := by
      refine sSup_le fun m ⟨hm, hmN⟩ => ?_
      set T : Ideal R := Submodule.map (Ring.socle R).subtype m
      have hTsimple : IsSimpleModule R ↥T :=
        IsSimpleModule.congr (Submodule.equivMapOfInjective _
          (Ring.socle R).injective_subtype m).symm
      have hTle : T ≤ Ideal.span {e i} := Submodule.map_le_iff_le_comap.mpr hmN
      have hT0 : T ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hTsimple).1
      have hST := (hSess i).2 T hTle hT0
      have hatom := isSimpleModule_iff_isAtom.mp hTsimple
      have heq : S i ⊓ T = T := (hatom.le_iff.mp inf_le_right).resolve_left hST
      exact Submodule.map_le_iff_le_comap.mp (heq.symm.le.trans inf_le_left)
    exact hle hxN
  -- `soc ≅ ∏ W i`.
  have hmemW : ∀ i (s : ↥(Ring.socle R)), (s : R) * e i ∈ W i := fun i s =>
    ⟨hsocR _ s.property, (hspan i).mpr (by rw [mul_assoc, (hcomp.idem i).eq])⟩
  let G : ↥(Ring.socle R) →ₗ[R] (∀ i, ↥(W i)) := LinearMap.pi fun i =>
    LinearMap.codRestrict (W i)
      ((LinearMap.toSpanSingleton R R (e i)).comp (Ring.socle R).subtype) (hmemW i)
  have hG : ∀ s i, ((G s i : ↥(W i)) : R) = (s : R) * e i := fun s i => rfl
  have hGbij : Function.Bijective G := by
    refine ⟨fun s t hst => ?_, fun w => ?_⟩
    · apply Subtype.ext
      rw [hsum (s : R), hsum (t : R)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hG, ← hG, hst]
    · have hmem : (∑ i, (w i : R)) ∈ Ring.socle R :=
        Submodule.sum_mem _ fun i _ => (w i).property.1
      refine ⟨⟨_, hmem⟩, funext fun j => Subtype.ext ?_⟩
      rw [hG, Finset.sum_mul, Finset.sum_eq_single j]
      · exact (hspan j).mp (w j).property.2
      · intro k _ hkj
        rw [← (hspan k).mp (w k).property.2, mul_assoc, hcomp.ortho hkj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  -- `R ⧸ J ≅ ∏ R ⧸ topKernel eᵢ`.
  let g : R →ₗ[R] (∀ i, R ⧸ topKernel R (e i)) := LinearMap.pi fun i => (topKernel R (e i)).mkQ
  have hker : LinearMap.ker g = Ring.jacobson R := by
    ext x
    simp only [LinearMap.mem_ker, g]
    constructor
    · intro hx
      rw [hsum x]
      refine Submodule.sum_mem _ fun i _ => ?_
      have := congrFun hx i
      simpa [Submodule.Quotient.mk_eq_zero, mem_topKernel] using this
    · intro hx
      funext i
      simpa [Submodule.Quotient.mk_eq_zero, mem_topKernel] using Ideal.mul_mem_right _ _ hx
  have hgsurj : Function.Surjective g := by
    intro q
    choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
    refine ⟨∑ i, y i * e i, funext fun j => ?_⟩
    simp only [g, LinearMap.pi_apply, Submodule.mkQ_apply]
    rw [← hy j, Submodule.Quotient.eq, mem_topKernel, sub_mul, Finset.sum_mul,
      Finset.sum_eq_single j]
    · rw [mul_assoc, (hcomp.idem j).eq, sub_self]
      exact Submodule.zero_mem _
    · intro k _ hkj
      rw [mul_assoc, hcomp.ortho hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  let F : (R ⧸ Ring.jacobson R) ≃ₗ[R] (∀ i, R ⧸ topKernel R (e i)) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hgsurj)
  refine ⟨n, e, hcomp, hmaxi, S, hSsimple, hSess, ⟨(LinearEquiv.ofBijective G hGbij).trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.ofEq _ _ (hW i))⟩, ⟨F⟩⟩

end DartLean
