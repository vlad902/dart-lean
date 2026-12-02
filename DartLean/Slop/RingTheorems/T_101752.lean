module

public import DartLean.Slop.RingTheorems.T_101750
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.Socle.VRingSimpleInjective

@[expose] public section

/-! # Semiprime FI-injective, semi-Artinian rings

Semiprimeness and the essential socle give zero Jacobson radical. The FI-injective
semi-Artinian result for the Jacobson top then gives regularity, both semi-Artinian signs,
and both max conditions. On the FI-injective side, a simple module on which the socle acts
nontrivially is isomorphic to a simple ideal, and FI-injectivity supplies Baer extensions.
For a simple module killed by the socle, an idempotent on which the map is nonzero supplies
the extension, because off-diagonal elements are in the socle.

Semi-Artinianness can be on either side.
-/

namespace DartLean
namespace FISemiArtinian

universe u

variable {R : Type u} [Ring R]

private theorem jacobson_eq_bot_of_essential_socle (hsp : P_11 R) (hess : P_101.left R) :
    Ring.jacobson R = ⊥ := by
  refine le_antisymm (fun j hj => ?_) bot_le
  rw [Ideal.mem_bot]
  by_contra hne
  have hspan : (Ideal.span {j} : Ideal R) ≠ ⊥ := by simpa using hne
  obtain ⟨x, ⟨hs, hx⟩, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hess (Ideal.span {j}) hspan)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  apply hx0
  apply hsp
  intro r
  have hja : a * j ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ hj
  rw [mul_assoc]
  exact jacobson_mul_socle_eq_zero hja ((Ring.socle R).mul_mem_left r hs)

private theorem baer_simple_of_offDiagonal (hreg : IsVonNeumannRegular R)
    (hfi : P_108.left R)
    (hoff : ∀ e : R, IsIdempotentElem e → ∀ r : R, e * r * (1 - e) ∈ Ring.socle R)
    (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    Module.Baer R M := by
  classical
  by_cases hkill : ∀ x ∈ Ring.socle R, ∀ m : M, x • m = 0
  · intro I f
    by_cases hf : f = 0
    · exact ⟨0, fun x hx => by simp [hf]⟩
    obtain ⟨x, hx⟩ : ∃ x : I, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    obtain ⟨y, hy⟩ := hreg (x : R)
    let e := y * (x : R)
    let eI : I := ⟨e, I.mul_mem_left _ x.property⟩
    have hxe : (x : R) * e = x := by rw [← mul_assoc, ← hy]
    have he : IsIdempotentElem e := by
      change y * (x : R) * e = e
      rw [mul_assoc, hxe]
    have hefix : e • f eI = f eI := by
      rw [← map_smul]
      exact congrArg f (Subtype.ext he.eq)
    have hfe : f eI ≠ 0 := by
      intro hz
      apply hx
      have hh : (x : R) • eI = x := Subtype.ext hxe
      rw [← hh, map_smul, hz, smul_zero]
    have hoc (r : R) : e * r - r * e ∈ Ring.socle R := by
      have h := (Ring.socle R).sub_mem (hoff e he r) (hoff (1 - e) he.one_sub r)
      rw [sub_sub_cancel] at h
      convert h using 1
      noncomm_ring
    have heall (m : M) : e • m = m := by
      have hs : Submodule.span R {f eI} = ⊤ :=
        (eq_bot_or_eq_top _).resolve_left (by simpa using hfe)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hs ▸ Submodule.mem_top (x := m))
      rw [← hr, ← mul_smul]
      have h := hkill _ (hoc r) (f eI)
      rw [sub_smul, sub_eq_zero] at h
      rw [h, mul_smul, hefix]
    have hzero (z : I) (hz : (z : R) ∈ Ring.socle R) : f z = 0 := by
      obtain ⟨v, hv⟩ := hreg (z : R)
      have hzv : (z : R) * v ∈ Ring.socle R := Ideal.mul_mem_right _ _ hz
      have hfix : ((z : R) * v) • z = z := Subtype.ext hv.symm
      calc f z = ((z : R) * v) • f z := by rw [← map_smul, hfix]
        _ = 0 := hkill _ hzv _
    refine ⟨LinearMap.toSpanSingleton R M (f eI), fun z hz => ?_⟩
    let zI : I := ⟨z, hz⟩
    let w : I := zI - z • eI
    have hw : (w : R) = z * (1 - e) := by change z - z * e = _; rw [mul_sub, mul_one]
    have hfz : f (e • w) = 0 := hzero _ (by
      change e * (w : R) ∈ Ring.socle R
      rw [hw, ← mul_assoc]
      exact hoff e he z)
    rw [map_smul, heall, show w = zI - z • eI from rfl, map_sub, map_smul, sub_eq_zero] at hfz
    exact hfz.symm
  · push Not at hkill
    obtain ⟨s, hs, m, hsm⟩ := hkill
    let action : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
    obtain ⟨J, hJ, hJnz⟩ : ∃ J : Ideal R, IsSimpleModule R J ∧
        ∃ x ∈ J, action x ≠ 0 := by
      by_contra! h
      apply hsm
      change s ∈ LinearMap.ker action
      apply (show Ring.socle R ≤ LinearMap.ker action from ?_) hs
      rw [Ring.socle_def]
      exact sSup_le fun J hJ x hx => LinearMap.mem_ker.mpr (h J hJ x hx)
    have := hJ
    let F : J →ₗ[R] M := action.comp J.subtype
    obtain ⟨x, hx, hx0⟩ := hJnz
    have hF : F ≠ 0 := fun h => hx0 (LinearMap.congr_fun h ⟨x, hx⟩)
    let E : J ≃ₗ[R] M := LinearEquiv.ofBijective F
      ⟨LinearMap.injective_of_ne_zero hF, LinearMap.surjective_of_ne_zero hF⟩
    obtain ⟨e, he, hJe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg J
      (Module.Finite.iff_fg.mp inferInstance)
    have heJ : e ∈ J := hJe ▸ Ideal.mem_span_singleton_self e
    let proj : R →ₗ[R] J := (LinearMap.mulRight R e).codRestrict J
      fun x => J.mul_mem_left x heJ
    have hproj (x : J) : proj x = x := by
      apply Subtype.ext
      apply (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      rw [← hJe]
      exact x.property
    intro I f
    let g : I →ₗ[R] R := J.subtype ∘ₗ E.symm.toLinearMap ∘ₗ f
    have hfg : (LinearMap.range g).FG := by
      have hle : LinearMap.range g ≤ J := by
        rintro _ ⟨x, rfl⟩
        exact (E.symm (f x)).property
      rcases eq_or_ne (LinearMap.range g) J with heq | hne
      · rw [heq, hJe]
        exact Submodule.fg_span_singleton _
      · have hJatom := isSimpleModule_iff_isAtom.mp hJ
        rw [hJatom.2 _ (lt_of_le_of_ne hle hne)]
        exact Submodule.fg_bot
    obtain ⟨G, hG⟩ := hfi I g hfg
    refine ⟨E.toLinearMap ∘ₗ proj ∘ₗ G, fun z hz => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hG z hz]
    change E (proj (E.symm (f ⟨z, hz⟩) : R)) = _
    rw [hproj, E.apply_symm_apply]

private theorem leftFI_of_semiprime_oneSidedSA (hsp : P_11 R) (hfi : P_108.left R)
    (hsa : P_177.left R ∨ P_177.right R) :
    P_14 R ∧ P_177.left R ∧ P_177.right R ∧ P_148.left R ∧ P_148.right R ∧ P_75.left R := by
  have hj : Ring.jacobson R = ⊥ := by
    rcases hsa with h | h
    · exact jacobson_eq_bot_of_essential_socle hsp (T_552_mirror h)
    · have hjo := jacobson_eq_bot_of_essential_socle (P_11.symmetric hsp) (T_552_mirror h)
      refine le_antisymm (fun x hx => ?_) bot_le
      have hmem := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx
      rw [hjo, Ideal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (MulOpposite.op_injective (by simpa using hmem))
  let E : (R ⧸ Ring.jacobson R) ≃+* R := (Ideal.quotEquivOfEq hj).trans (RingEquiv.quotientBot R)
  obtain ⟨hreg, hnil⟩ := regularTop hfi hsa
  obtain ⟨hsaL, hsaR⟩ := topSemiArtinian hreg hsa
  obtain ⟨_, hmaxL, hmaxR⟩ := topMax hfi hsa
  refine ⟨P_14.well_defined E hreg, P_177.well_defined E hsaL,
    P_177.well_defined (RingEquiv.op E) hsaR, P_148.well_defined E hmaxL,
    P_148.well_defined (RingEquiv.op E) hmaxR, ?_⟩
  have hoff (e : R) (he : IsIdempotentElem e) (r : R) : e * r * (1 - e) ∈ Ring.socle R := by
    have he' : IsIdempotentElem (E.symm e) := by
      rw [IsIdempotentElem, ← map_mul, he.eq]
    have h := offDiagonal_mem_socle hfi hnil hreg hsaR he' (E.symm r)
    have hm : E (E.symm e * E.symm r * (1 - E.symm e)) ∈ Ring.socle R := by
      have hs := socle_comap E
      change E.idealComapOrderIso (Ring.socle R) = _ at hs
      rw [← hs] at h
      exact h
    simpa only [map_mul, map_sub, map_one, E.apply_symm_apply] using hm
  intro M _ _
  apply sInf_coatoms_eq_bot_of_baer_quotient _ M
  intro J hJ
  have := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
  exact baer_simple_of_offDiagonal (P_14.well_defined E hreg) hfi hoff (R ⧸ J)

end FISemiArtinian

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101752 : P_11 R ∧ P_108.right R ∧ (P_177.left R ∨ P_177.right R) →
    P_14 R ∧ P_177.left R ∧ P_177.right R ∧ P_148.left R ∧ P_148.right R ∧ P_75.right R := by
  rintro ⟨hsp, hfi, hsa⟩
  have hsaOp : P_177.left Rᵐᵒᵖ ∨ P_177.right Rᵐᵒᵖ :=
    hsa.elim (fun h => Or.inr (P_177.right_op_of_left R h)) Or.inl
  obtain ⟨hreg, hsaR, hsaL, hmaxR, hmaxL, hV⟩ :=
    FISemiArtinian.leftFI_of_semiprime_oneSidedSA (P_11.symmetric hsp) hfi hsaOp
  exact ⟨(P_14.symmetric_iff R).mpr hreg, (P_177.left_iff_right_op R).mpr hsaL, hsaR,
    (P_148.left_iff_right_op R).mpr hmaxL, hmaxR, hV⟩

/-- The left FI-injective form. -/
theorem T_101752_mirror : P_11 R ∧ P_108.left R ∧ (P_177.left R ∨ P_177.right R) →
    P_14 R ∧ P_177.left R ∧ P_177.right R ∧ P_148.left R ∧ P_148.right R ∧ P_75.left R :=
  fun ⟨hsp, hfi, hsa⟩ => FISemiArtinian.leftFI_of_semiprime_oneSidedSA hsp hfi hsa

end DartLean
