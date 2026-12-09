module

public import DartLean.Slop.FPF.SemicommutativeFPFINHelpers
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingTheorems.T_100015
public import DartLean.Slop.PI.PISurjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_101688`: a semicommutative PI left FPF ring is left Ikeda-Nakayama

**Proof.**  `⊇` always holds.  Let `I, L` be left ideals, `d` with `(I ∩ L) d = 0`, and
`A = r(I) + r(L)`, a two-sided ideal since `R` is semicommutative.  Put
`T = {t | d t ∈ A}`, a right ideal, and suppose `d ∉ A`, so `T` is proper.  Choose a maximal
right ideal `M ⊇ T` and let `V = R/M`, a simple *right* `R`-module, with annihilator `P`.
`R/P` is right primitive and PI, hence simple Artinian (Kaplansky, `Kaplansky.P_4_of_P_74_of_P_51`),
so by the descending chain condition on the annihilators of finite subsets of `V` (a faithful
`R/P`-module) there is a finite set `{v_j = f_j + M}` with `v_j p = 0 ∀ j ⟹ p ∈ P`.  If
`d f_j p ∈ A` for all `j` then `f_j p ∈ T ⊆ M`, i.e. `v_j p = 0`, so `p ∈ P`.  Thus the
left ideal `P` (proper) contains `{p | ∀ j, d f_j p ∈ A}`, contradicting the simultaneous trace
lemma `SemicommFPFIN.eq_top_of_forall_annSum`.

This is this project's own argument (the finite-dimensional-simple-module test); no published
source is known.  PI is used only to make every simple module over a quotient finitely generated
over its endomorphism ring.
-/

namespace SemicommFPFIN

variable {R : Type u} [Ring R]

/-- In a left Artinian ring `S` with a faithful module `V`, finitely many vectors of `V` have zero
common annihilator. -/
theorem exists_finset_faithful {S V : Type u} [Ring S] [AddCommGroup V] [Module S V]
    [FaithfulSMul S V] [IsArtinianRing S] :
    ∃ F : Finset V, ∀ s : S, (∀ v ∈ F, s • v = 0) → s = 0 := by
  classical
  let K : Finset V → Ideal S := fun F =>
    { carrier := {s | ∀ v ∈ F, s • v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_smul, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_smul S v
      smul_mem' := fun c s hs v hv => by rw [smul_eq_mul, mul_smul, hs v hv, smul_zero] }
  obtain ⟨_, ⟨F, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (R := S) (M := S)
    (Set.range K) ⟨K ∅, ⟨∅, rfl⟩⟩
  refine ⟨F, fun s hs => ?_⟩
  refine FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v => ?_
  have hle : K (insert v F) ≤ K F := fun s hs' w hw => hs' w (Finset.mem_insert_of_mem hw)
  have heq : K (insert v F) = K F := by
    by_contra hne
    exact hmin _ ⟨insert v F, rfl⟩ (lt_of_le_of_ne hle hne)
  have hsK : s ∈ K (insert v F) := by rw [heq]; exact hs
  rw [zero_smul]
  exact hsK v (Finset.mem_insert_self v F)

/-- **Finite test set for a simple module over a PI ring.**  If `B` is PI and `M` is a maximal
left ideal, then finitely many vectors of the simple module `B/M` have the same annihilator in
`B` as the whole module. -/
theorem exists_finset_ann_of_PI {B : Type u} [Ring B] (hpi : P_51 B) (M : Ideal B)
    (hM : M.IsMaximal) :
    ∃ F : Finset (B ⧸ M), ∀ b : B, (∀ v ∈ F, b • v = 0) → ∀ v : B ⧸ M, b • v = 0 := by
  classical
  have hsimV : IsSimpleModule B (B ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  let ρ : B →+* AddMonoid.End (B ⧸ M) := Module.toAddMonoidEnd B (B ⧸ M)
  let σ : B →+* ρ.range := ρ.rangeRestrict
  have hσ : Function.Surjective σ := ρ.rangeRestrict_surjective
  let _ : Module ρ.range (B ⧸ M) := Module.compHom (B ⧸ M) (ρ.range.subtype : ρ.range →+* _)
  have hsmul : ∀ (r : B) (k : B ⧸ M), σ r • k = r • k := fun _ _ => rfl
  have hsimS : IsSimpleModule ρ.range (B ⧸ M) := by
    have : RingHomSurjective σ := ⟨hσ⟩
    refine (LinearMap.isSimpleModule_iff_of_bijective (σ := σ) (N := B ⧸ M)
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun r k => (hsmul r k).symm } Function.bijective_id).mp hsimV
  have hfaith : FaithfulSMul ρ.range (B ⧸ M) :=
    ⟨fun {a b} h => Subtype.ext (AddMonoidHom.ext fun k => h k)⟩
  have h74 : P_74.left ρ.range := ⟨B ⧸ M, inferInstance, inferInstance, hsimS, hfaith⟩
  have hart : IsArtinianRing ρ.range :=
    (Kaplansky.P_4_of_P_74_of_P_51 h74 (P51.P_51_of_surjective σ hσ hpi)).2
  obtain ⟨F0, hF0⟩ := exists_finset_faithful (S := ρ.range) (V := B ⧸ M)
  refine ⟨F0, fun b hb v => ?_⟩
  have h0 : σ b = 0 := hF0 _ fun w hw => by rw [hsmul]; exact hb w hw
  have : σ b • v = 0 := by rw [h0]; exact zero_smul ρ.range v
  rwa [hsmul] at this

/-- A semicommutative PI left FPF ring is left Ikeda-Nakayama. -/
theorem P_106_left_of_PI (hsc : P_32 R) (hfpf : P_79.left R) (hpi : P_51 R) : P_106.left R := by
  classical
  refine P_106_left_of_test hsc hfpf fun I L d hd hA => ?_
  have hT := colonIdeal_ne_top (I := I) (L := L) hA
  obtain ⟨M, hM, hTM⟩ := Ideal.exists_le_maximal _ hT
  obtain ⟨F0, hF0⟩ := exists_finset_ann_of_PI (P_51.symmetric hpi) M hM
  -- lifts `fⱼ` of the finitely many vectors
  have hlift : ∀ v : Rᵐᵒᵖ ⧸ M, ∃ r : R, v = Submodule.Quotient.mk (MulOpposite.op r) := fun v => by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M v
    exact ⟨b.unop, rfl⟩
  choose lift hlift using hlift
  let J : Ideal R :=
    { carrier := {p | ∀ v : Rᵐᵒᵖ ⧸ M, (MulOpposite.op p) • v = 0}
      add_mem' := fun {a b} ha hb v => by
        rw [MulOpposite.op_add, add_smul, ha v, hb v, add_zero]
      zero_mem' := fun v => by rw [MulOpposite.op_zero, zero_smul]
      smul_mem' := fun c p hp v => by
        rw [smul_eq_mul, MulOpposite.op_mul, mul_smul, hp] }
  refine ⟨F0.card, fun j => lift (F0.equivFin.symm j).val, J, fun h1 => ?_, fun p hp v => ?_⟩
  · have h : (1 : R) ∈ J := by rw [h1]; trivial
    have h2 := h (Submodule.Quotient.mk 1)
    rw [MulOpposite.op_one, one_smul] at h2
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h2))
  · -- `p` kills the finite set `F0`, hence everything
    refine hF0 (MulOpposite.op p) (fun w hw => ?_) v
    have hw' := hp (F0.equivFin ⟨w, hw⟩)
    simp only [Equiv.symm_apply_apply] at hw'
    have hmem : MulOpposite.op (lift w * p) ∈ M := hTM (mem_colonIdeal.mpr (by
      simpa [mul_assoc] using hw'))
    conv_lhs => rw [hlift w]
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← MulOpposite.op_mul]
    exact (Submodule.Quotient.mk_eq_zero M).mpr hmem

end SemicommFPFIN

variable {R : Type u} [Ring R]

/-- **T_101688** (matching `T_101688/LOG.yaml`, side codes `0 ∧ 2 ∧ 0 ⟹ 2`): *semicommutative ∧
left FPF ∧ PI ⟹ left Ikeda-Nakayama*. -/
@[dart_ring_theorem]
theorem T_101688 : P_32 R ∧ P_79.left R ∧ P_51 R → P_106.left R :=
  fun ⟨h32, h79, h51⟩ => SemicommFPFIN.P_106_left_of_PI h32 h79 h51

/-- **T_101688, mirror** (side codes `0 ∧ 3 ∧ 0 ⟹ 3`). -/
theorem T_101688_right : P_32 R ∧ P_79.right R ∧ P_51 R → P_106.right R :=
  fun ⟨h32, h79, h51⟩ => SemicommFPFIN.P_106_left_of_PI (R := Rᵐᵒᵖ) (P_32.symmetric h32) h79
    (P_51.symmetric h51)

end DartLean
