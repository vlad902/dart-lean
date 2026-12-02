module

public import DartLean.Slop.ChainConditions.ReducedRank
public import DartLean.Slop.Injectivity.VRingNoetherian
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_49
public import DartLean.Slop.RingTheorems.T_233

@[expose] public section

/-! # Principal left ideals in Bézout V rings with opposite ACCP

Fix a regular element `a` of an essential left ideal. For each principal left ideal `Rb`
above `Ra`, choose `c` with `a = cb`. The right ideals `cR` strictly reverse inclusion:
one-sided regularity of each cofactor gives an essential principal left ideal, hence a
regular left multiple, which permits cancellation in the comparison. Opposite ACCP thus
gives DCC on the finitely generated submodules of `R/Ra`. Simple injectivity then makes
that quotient Noetherian.

The conclusion strengthens Noetherianity to a principal left ideal ring, and the converse
under the same V and ACCP assumptions follows from Noetherianity. Faith's *When are proper
cyclics injective?* (1973), Proposition 21, concerns a domain case. The ring-theoretic
argument here uses essential ideals and does not require the domain assumption.
-/

namespace DartLean

open MulOpposite
open scoped nonZeroDivisors

universe u

variable {R : Type u} [Ring R]

private theorem leftNoetherian (hV : P_75.left R) (hB : P_67.left R)
    (hG : P_86.left R) (hA : P_88.right R) : P_64.left R := by
  classical
  have : IsBezout R := hB
  have hsemi := Goldie.semiprime_of_jacobson_eq_bot
    (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV)
  have hreg := essentialContainsRegular_of_goldie hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi hG.2) hG.1
  apply VRingNoetherian.noetherianRing_of_fg_essential
  intro J hJ
  obtain ⟨a, ha, haReg⟩ := hreg _ hJ
  let A : Ideal R := Ideal.span {a}
  let F := {X : Submodule R (R ⧸ A) // X.FG}
  have hAfg : A.FG := Submodule.fg_span_singleton a
  have hf (X : F) : (X.val.comap A.mkQ).FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ
    · rw [Submodule.map_comap_eq_of_surjective A.mkQ_surjective]
      exact X.property
    · rwa [Submodule.ker_mkQ, inf_eq_right.mpr (A.le_comap_mkQ X.val)]
  have hb₀ (X : F) : ∃ b : R, Ideal.span {b} = X.val.comap A.mkQ := by
    obtain ⟨b, hb⟩ := IsBezout.isPrincipal_of_FG _ (hf X) |>.principal
    exact ⟨b, hb.symm⟩
  choose b hb using hb₀
  have hc₀ (X : F) : ∃ c : R, c * b X = a := by
    apply Ideal.mem_span_singleton'.mp
    rw [hb]
    exact A.le_comap_mkQ X.val (Ideal.mem_span_singleton_self a)
  choose c hc using hc₀
  have hess (X : F) : IsEssential (Ideal.span {c X}) := by
    have hr : IsRightRegular (c X * b X) := by
      rw [hc]
      exact isRightRegular_iff_mem_nonZeroDivisorsRight.mpr haReg.2
    exact IsEssential.mono (by
      rintro x ⟨y, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩)
      (Goldie.isEssential_range_mulRight hG.1 (IsRightRegular.of_mul hr).mem_nonZeroDivisorsRight)
  have hcancel (X : F) : IsLeftRegular (c X) := by
    obtain ⟨z, hz, hzReg⟩ := hreg _ (hess X)
    obtain ⟨t, htz⟩ := Ideal.mem_span_singleton'.mp hz
    have htzReg : IsLeftRegular (t * c X) := by
      rw [htz]
      exact isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr hzReg.1
    exact IsLeftRegular.of_mul htzReg
  have hbReg (X : F) : IsRightRegular (b X) := by
    apply isRightRegular_iff_mem_nonZeroDivisorsRight.mpr
    intro x hx
    obtain ⟨t, ht, htx⟩ := exists_mem_nonZeroDivisors_smul_mem hreg
      (isEssentialIn_top_iff.mpr (hess X)) (Submodule.mem_top (x := x))
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp htx
    change v * c X = t * x at hv
    have hva : v * a = 0 := by
      rw [← hc X, ← mul_assoc, hv, mul_assoc, hx, mul_zero]
    have hv₀ := (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr haReg.2).mul_right_eq_zero_iff.mp hva
    apply (isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr ht.1).mul_left_eq_zero_iff.mp
    rw [← hv, hv₀, zero_mul]
  let f (X : F) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨Ideal.span {op (c X)}, ⟨_, rfl⟩⟩
  have hle (X Y : F) (hXY : X ≤ Y) : f Y ≤ f X := by
    have hbmem : b X ∈ Ideal.span {b Y} := by
      rw [hb Y]
      exact Submodule.comap_mono hXY (hb X ▸ Ideal.mem_span_singleton_self (b X))
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hbmem
    have hcd : c X * d = c Y := by
      apply hbReg Y
      change (c X * d) * b Y = c Y * b Y
      rw [mul_assoc, hd, hc, hc]
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨op d, congrArg op hcd⟩)
  have hgt : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hA
  have hw : WellFoundedLT F := by
    refine Subrelation.wf ?_ (InvImage.wf f hgt)
    intro X Y hXY
    refine lt_of_le_of_ne (hle X Y hXY.le) ?_
    intro heq
    have hcmem : op (c X) ∈ (f Y).val := by
      rw [heq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hcmem
    have hd' : c Y * d.unop = c X := congrArg unop hd
    have hdb : d.unop * b X = b Y := hcancel Y (by
      change c Y * (d.unop * b X) = c Y * b Y
      rw [← mul_assoc, hd', hc, hc])
    have hlev : Y.val.comap A.mkQ ≤ X.val.comap A.mkQ := by
      rw [← hb Y, ← hb X]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨_, hdb⟩)
    apply hXY.not_ge
    intro x hx
    obtain ⟨y, rfl⟩ := A.mkQ_surjective x
    exact hlev hx
  have : Module.Finite R (R ⧸ A) := Module.Finite.of_surjective A.mkQ A.mkQ_surjective
  have : IsNoetherian R (R ⧸ A) := VRingNoetherian.noetherian_of_wellFounded_fg hV hw
  exact Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ (IsNoetherian.noetherian _)
    (by rwa [Submodule.ker_mkQ, inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)])

/-- For a left V ring with right ACCP, being left Bézout and left Goldie is equivalent to being
a principal left ideal ring. -/
@[dart_ring_theorem]
theorem T_101669 : (P_75.left R ∧ P_67.left R ∧ P_86.left R ∧ P_88.right R) ↔
    (P_75.left R ∧ P_66.left R ∧ P_88.right R) :=
  ⟨fun ⟨hV, hB, hG, hA⟩ => ⟨hV, T_49.mpr ⟨leftNoetherian hV hB hG hA, hB⟩, hA⟩,
   fun ⟨hV, hP, hA⟩ => ⟨hV, (T_49.mp hP).2, T_10 (T_49.mp hP).1, hA⟩⟩

/-- The opposite-ring form of `T_101669`. -/
theorem T_101669_mirror : (P_75.right R ∧ P_67.right R ∧ P_86.right R ∧ P_88.left R) ↔
    (P_75.right R ∧ P_66.right R ∧ P_88.left R) := by
  simpa only [← RingProperty.left_iff_right_op R] using (T_101669 (R := Rᵐᵒᵖ))

end DartLean
