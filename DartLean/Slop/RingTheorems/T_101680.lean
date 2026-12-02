module

public import DartLean.Slop.CSContinuous.CSIsotypicComponentAction
public import DartLean.Slop.PI.PICentralDimension
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Left Kasch, left CS PI rings are semiperfect

The finite isotypic decomposition of the socle gives a bijection from its
components to the simple types supported by their right-action quotients.
Each primitive corner acts on just one simple socle type. Its image in the
corresponding primitive factor is a matrix ring, and as a subquotient of the
socle's Schur division ring it has at most that division ring's central
dimension. Along the finite permutation all central dimensions agree, so
each such matrix corner has size one.

The CS property suffices to obtain the projections on isotypic components.
Kaplansky's paper gives the primitive PI ingredient. The dimension comparison uses
Razmyslov's central polynomial as presented by McConnell–Robson, §13.5. No published source
for the exact implication is known.
-/

namespace DartLean

open TauCeti
open scoped BigOperators

universe u

namespace KaschCSPI

open SimpleModuleCorner PIRowen

variable {R : Type u} [Ring R]

abbrev SchurType (c : Components R) := Schur R (simpleRep c)
noncomputable abbrev CenterType (c : Components R) := Subring.center (SchurType c)

noncomputable def centralDim (c : Components R) := Module.finrank (CenterType c) (SchurType c)

private theorem finite_schur_center (c : Components R) (hPI : P_51 R) :
    Module.Finite (CenterType c) (SchurType c) := by
  let : Field (CenterType c) := (IsSimpleRing.isField_center (SchurType c)).toField
  let : Algebra.IsCentral (CenterType c) (SchurType c) := PICentralSimple.isCentral_center _
  exact PICentralSimple.finiteDimensional_of_P_51 (CenterType c) (D := SchurType c)
    (schur_pi (M := simpleRep c) hPI)

private theorem centralDim_pos (c : Components R) (hPI : P_51 R) : 0 < centralDim c := by
  let : Field (CenterType c) := (IsSimpleRing.isField_center (SchurType c)).toField
  let : Module.Finite (CenterType c) (SchurType c) := finite_schur_center c hPI
  exact Module.finrank_pos

private theorem mem_jacobson_of_corner_support (hK : P_81.left R)
    (σ : Components R ≃ Components R)
    (hmatch : ∀ c, actionKernel c ≤ Module.annihilator R (simpleRep (σ c)))
    (hcover : ∀ P : FPFKaschFT.primSet R,
      ∃ c, Module.annihilator R (simpleRep (σ c)) = P.val)
    {e : R} (η : IsIdempotentElem e)
    (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R)) {S : Ideal R} [IsSimpleModule R S]
    (hS : S ≤ Ideal.span {e}) (c : Components R) (hc : c.val = isotypicComponent R R S)
    (x : η.Corner) (hx : x.val ∈ Module.annihilator R (simpleRep (σ c))) :
    x.val ∈ Ring.jacobson R := by
  classical
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  let P : FPFKaschFT.primSet R :=
    ⟨_, FPFKaschFT.annihilator_mem_primSet hK hM⟩
  obtain ⟨d, hd⟩ := hcover P
  apply FPFKaschFT.annihilator_quot_le M
  change x.val ∈ P.val
  rw [← hd]
  by_cases hdc : d = c
  · subst d
    exact hx
  · have hne : d.val ≠ isotypicComponent R R S := fun h => hdc (Subtype.ext (h.trans hc.symm))
    have hdmem := hmatch d (mem_actionKernel_of_ne η hU hS d hne)
    simpa only [Corner.mul_val η x] using
      (Module.annihilator R (simpleRep (σ d))).mul_mem_right x.val hdmem

/-- The nonzero image of a primitive corner has size bounded by the central
dimensions of the two relevant Schur rings. If its size is one the corner is local. -/
private theorem corner_comparison (hK : P_81.left R) (hPI : P_51 R) (σ : Components R ≃ Components R)
    (hmatch : ∀ c, actionKernel c ≤ Module.annihilator R (simpleRep (σ c)))
    (hcover : ∀ P : FPFKaschFT.primSet R,
      ∃ c, Module.annihilator R (simpleRep (σ c)) = P.val)
    {e : R} (he : TauCeti.IsPrimitiveIdempotent e)
    (hU : IsUniformSubmodule (Ideal.span {e} : Ideal R)) {S : Ideal R} [IsSimpleModule R S]
    (hS : S ≤ Ideal.span {e}) (c : Components R) (hc : c.val = isotypicComponent R R S) :
    ∃ k : ℕ, 0 < k ∧ k * k * centralDim (σ c) ≤ centralDim c ∧
      (k = 1 → IsLocalIdempotent e) := by
  classical
  let η := he.isIdempotentElem
  let V := simpleRep (σ c)
  let : Module.Finite (Module.End R V) V := finite_end_of_pi hPI
  have hjac := mem_jacobson_of_corner_support hK σ hmatch hcover η hU hS c hc
  have heann : e ∉ Module.annihilator R V := by
    intro h
    exact he.ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson η
      (show e ∈ Ring.jacobson R from hjac 1 h))
  obtain ⟨k, q, hk, hq, hqker, hlocal⟩ := exists_matrix_corner_action η he.ne_zero heann hjac
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hSc : S ≤ isotypicComponent R R (simpleRep c) :=
    ((component_eq_isotypic c).symm.trans hc) ▸ S.le_isotypicComponent
  obtain ⟨g⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R R (simpleRep c)) S hSc
  let f : η.Corner →+* SchurType c :=
    g.conjRingEquiv.op.toRingHom.comp (rightAction η hU hS)
  have hker : RingHom.ker f ≤ RingHom.ker q := by
    intro x hx
    apply (RingHom.mem_ker (f := q)).mpr
    apply (hqker x).mpr
    apply hmatch c
    apply (rightAction_ker η hU hS c hc x).mp
    apply g.conjRingEquiv.op.injective
    change f x = g.conjRingEquiv.op 0
    rw [map_zero]
    exact (RingHom.mem_ker (f := f)).mp hx
  let : Module.Finite (CenterType c) (SchurType c) := finite_schur_center c hPI
  let : Module.Finite (CenterType (σ c)) (SchurType (σ c)) := finite_schur_center (σ c) hPI
  have hdim := matrixDimension_le_of_kernel f q hq hker
  exact ⟨k, hk, hdim, hlocal⟩

theorem semiperfect (hK : P_81.left R) (hCS' : P_110.left R) (hPI : P_51 R) : P_25 R := by
  classical
  have hCS := isCSRing_of_P_110 hCS'
  obtain ⟨σ, hmatch, hcover⟩ := exists_primitive_match hK hCS'
  let : Finite (Components R) := finite_components hK hCS'
  let : Fintype (Components R) := Fintype.ofFinite _
  obtain ⟨l, _, hprim, -, hsum, -, -⟩ :=
    KaschCSQuasiDuo.exists_primitive_simple_representatives hK hCS'
  have compare (e : R) (he : e ∈ l) (S : Ideal R) (hS : IsSimpleModule R S)
      (hle : S ≤ Ideal.span {e}) (c : Components R) (hc : c.val = isotypicComponent R R S) :
      ∃ k : ℕ, 0 < k ∧ k * k * centralDim (σ c) ≤ centralDim c ∧
        (k = 1 → IsLocalIdempotent e) :=
    corner_comparison hK hPI σ hmatch hcover (hprim e he)
      (CSOrthFinite.isUniformSubmodule_span hCS (hprim e he)) hle c hc
  have hle (c : Components R) : centralDim (σ c) ≤ centralDim c := by
    let V := simpleRep c
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (isSimpleModule_iff_isAtom.mp (simpleRep_simple c)).ne_bot
    let E : Fin l.length → R := fun i => l.get i
    have hsumE : ∑ i, E i = 1 := by
      simpa [E, ← List.sum_ofFn, List.ofFn_get] using hsum
    obtain ⟨i, hi⟩ : ∃ i, x * E i ≠ 0 := by
      by_contra! h
      apply hx0
      rw [← mul_one x, ← hsumE, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ => h j
    let f := LinearMap.mulRight R (E i)
    obtain ⟨hS, ⟨g⟩⟩ := CSKasch.map_simple (simpleRep_simple c) f hx hi
    have hSle : Submodule.map f V ≤ Ideal.span {E i} := by
      rintro _ ⟨z, _, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hc : c.val = isotypicComponent R R (Submodule.map f V) :=
      (component_eq_isotypic c).trans g.symm.isotypicComponent_eq
    obtain ⟨k, hk, hdim, -⟩ := compare (E i) (l.get_mem i) (Submodule.map f V) hS hSle c hc
    exact (by
      have hh := Nat.mul_le_mul_right (centralDim (σ c)) (show 1 ≤ k * k from Nat.succ_le_iff.mpr (Nat.mul_pos hk hk))
      simpa only [one_mul] using hh : centralDim (σ c) ≤ k * k * centralDim (σ c)).trans hdim
  have heq (c : Components R) : centralDim (σ c) = centralDim c :=
    (Finset.sum_eq_sum_iff_of_le fun d _ => hle d).mp (Equiv.sum_comp σ centralDim) c (Finset.mem_univ _)
  obtain ⟨-, hess⟩ := CSKasch.p99_p101_left_of_cs_kasch hCS' hK
  have hl (e : R) (he : e ∈ l) : IsLocalIdempotent e := by
    have hU := CSOrthFinite.isUniformSubmodule_span hCS (hprim e he)
    obtain ⟨S, hS, hle⟩ := SocleAtom.exists_isAtom_le_of_le_socle
      (K := Ring.socle R ⊓ Ideal.span {e}) inf_le_left (hess _ hU.1)
    have hs := isSimpleModule_iff_isAtom.mpr hS
    let c : Components R := ⟨_, S, hs, rfl⟩
    obtain ⟨k, hk, hdim, hloc⟩ := compare e he S hs (hle.trans inf_le_right) c rfl
    apply hloc
    rw [← heq c] at hdim
    have h1 : k * k ≤ 1 := Nat.le_of_mul_le_mul_right
      (show k * k * centralDim (σ c) ≤ 1 * centralDim (σ c) by simpa only [one_mul] using hdim)
      (centralDim_pos (σ c) hPI)
    nlinarith
  exact KaschACCP.P_25_of_isSemiperfectRing
    (isSemiperfectRing_of_sum_local (fun e he => Or.inr (hl e he)) hsum)

end KaschCSPI

/-- Left Kasch, left CS PI rings are semiperfect. -/
@[dart_ring_theorem]
theorem T_101680 {R : Type u} [Ring R] : P_81.left R ∧ P_110.left R ∧ P_51 R → P_25 R :=
  fun ⟨hK, hCS, hPI⟩ => KaschCSPI.semiperfect hK hCS hPI

/-- The opposite-ring form. -/
theorem T_101680_mirror {R : Type u} [Ring R] :
    P_81.right R ∧ P_110.right R ∧ P_51 R → P_25 R :=
  fun ⟨hK, hCS, hPI⟩ => (P_25.symmetric_iff' R).mpr
    (T_101680 (R := Rᵐᵒᵖ) ⟨hK, hCS, (P_51.symmetric_iff' R).mp hPI⟩)

end DartLean
