module

public import DartLean.Slop.RingTheorems.T_101424.SocleTrace
public import DartLean.Slop.ChainConditions.GoldieDimension
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Finite orthogonal actions on a homogeneous socle ideal -/

universe u

variable {R : Type u} [Ring R]

noncomputable def idealMulRight (W : Ideal R) [W.IsTwoSided] (a : R) : W →ₗ[R] W :=
  LinearMap.codRestrict W ((LinearMap.mulRight R a).comp W.subtype)
    fun x => Ideal.mul_mem_right a W x.property

theorem idealMulRight_val (W : Ideal R) [W.IsTwoSided] (a : R) (x : W) :
    ((idealMulRight W a x : W) : R) = (x : R) * a := rfl

private theorem iSupIndep_range_of_orthogonal_end {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ → M →ₗ[R] M) (hid : ∀ i x, p i (p i x) = p i x)
    (horth : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0) :
    iSupIndep fun i => LinearMap.range (p i) := by
  rw [iSupIndep_def]
  intro i
  refine Submodule.disjoint_def.mpr fun x ⟨y, hy⟩ hx => ?_
  have hle : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (p j)) ≤ LinearMap.ker (p i) := by
    refine iSup₂_le fun j hj _ ⟨z, hz⟩ => ?_
    rw [← hz, LinearMap.mem_ker]
    exact horth i j hj.symm z
  have hz := LinearMap.mem_ker.mp (hle hx)
  rwa [← hy, hid, hy] at hz

private theorem exists_simple_le {M : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] (W : Submodule R M) (hW : W ≠ ⊥) :
    ∃ U : Submodule R M, U ≤ W ∧ IsSimpleModule R U := by
  obtain ⟨U, hU, hUW⟩ := (eq_bot_or_exists_atom_le W).resolve_left hW
  exact ⟨U, hUW, isSimpleModule_iff_isAtom.mpr hU⟩

private theorem exists_map_nonzero_each {M V : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] [IsSemisimpleModule R M] [IsSimpleModule R V]
    (U : ℕ → Submodule R M) (hs : ∀ i, IsSimpleModule R (U i))
    (hind : iSupIndep U) (hiso : ∀ i, Nonempty (U i ≃ₗ[R] V)) :
    ∃ f : M →ₗ[R] V, ∀ i, ∃ x ∈ U i, f x ≠ 0 := by
  classical
  let equiv (i : ℕ) := (hiso i).some
  let A := ⨆ i, U i
  obtain ⟨B, hB⟩ := exists_isCompl A
  let g : (Π₀ i, U i) →ₗ[R] V := DFinsupp.lsum ℕ fun i => (equiv i).toLinearMap
  let L : (Π₀ i, U i) →ₗ[R] M := DFinsupp.lsum ℕ fun i => (U i).subtype
  have hL : L.range = A := (Submodule.iSup_eq_range_dfinsupp_lsum U).symm
  let e : (Π₀ i, U i) ≃ₗ[R] A :=
    (LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective).trans (LinearEquiv.ofEq _ _ hL)
  let f : M →ₗ[R] V := g.comp (e.symm.toLinearMap.comp (A.projectionOnto B hB))
  refine ⟨f, fun i => ?_⟩
  have htr : Nontrivial (U i) := (hs i).nontrivial
  obtain ⟨z, hz⟩ := exists_ne (0 : U i)
  have hA : (z : M) ∈ A := le_iSup U i z.property
  have hproj : A.projectionOnto B hB (z : M) = ⟨z.val, hA⟩ :=
    Submodule.projectionOnto_apply_left (p := A) (q := B) hB ⟨z.val, hA⟩
  have hcoord : e.symm (⟨z.val, hA⟩ : A) = DFinsupp.single i z := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change z.val = L (DFinsupp.single i z)
    simp [L]
  refine ⟨z.val, z.property, ?_⟩
  change g (e.symm (A.projectionOnto B hB z.val)) ≠ 0
  rw [hproj, hcoord, DFinsupp.lsum_single]
  exact fun he => hz ((equiv i).injective (by simpa using he))

/-- A left FPF ring has no infinite orthogonal sequence of idempotents all acting
nontrivially on a fixed homogeneous semisimple two-sided ideal. -/
theorem no_infinite_action (hFPF : P_79.left R) (W : Ideal R) [W.IsTwoSided]
    [IsSemisimpleModule R W] (V : Type u) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] (hiso : IsIsotypicOfType R W V)
    (e : ℕ → R) (he : ∀ i, IsIdempotentElem (e i))
    (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hact : ∀ i, ∃ w ∈ W, w * e i ≠ 0) : False := by
  classical
  let p (i : ℕ) := idealMulRight W (e i)
  have hpp (i : ℕ) (x : W) : p i (p i x) = p i x :=
    Subtype.ext (by simp only [p, idealMulRight_val, mul_assoc, (he i).eq])
  have hpo (i j : ℕ) (hij : i ≠ j) (x : W) : p i (p j x) = 0 :=
    Subtype.ext (by
      change ((x : R) * e j) * e i = 0
      rw [mul_assoc, horth j i hij.symm, mul_zero])
  have hpr (i : ℕ) : LinearMap.range (p i) ≠ ⊥ := by
    obtain ⟨w, hw, hne⟩ := hact i
    intro hz
    exact hne (congrArg Subtype.val (LinearMap.congr_fun (LinearMap.range_eq_bot.mp hz) ⟨w, hw⟩))
  choose K hK hs using fun i => exists_simple_le _ (hpr i)
  have hind : iSupIndep K := (iSupIndep_range_of_orthogonal_end p hpp hpo).mono hK
  obtain ⟨f, hf⟩ := exists_map_nonzero_each K hs hind
    (fun i => @hiso (K i) (hs i))
  let H : Ideal R := (LinearMap.ker f).map W.subtype
  have hHW : H ≤ W := Submodule.map_subtype_le W _
  have hker : Submodule.comap W.subtype H = LinearMap.ker f := by
    rw [Submodule.comap_map_eq_of_injective W.injective_subtype]
  have hfs : Function.Surjective f := by
    have hn : f ≠ 0 := by
      obtain ⟨x, _, hx⟩ := hf 0
      exact fun he => hx (by simp [he])
    exact LinearMap.surjective_of_ne_zero hn
  have : IsSimpleModule R (W ⧸ Submodule.comap W.subtype H) :=
    hker ▸ IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective f hfs)
  have hNoeth := isNoetherian_quotient_core hFPF W H hHW
  let C := Module.annihilator R (R ⧸ H)
  let C' := Submodule.comap W.subtype C
  let q := C'.mkQ
  let P (i : ℕ) : (W ⧸ C') →ₗ[R] (W ⧸ C') :=
    C'.liftQ (q.comp (p i)) fun x hx =>
      (Submodule.Quotient.mk_eq_zero C').mpr (Ideal.mul_mem_right _ C hx)
  have hP (i : ℕ) (x : W) : P i (q x) = q (p i x) := rfl
  have hPid (i : ℕ) (x : W ⧸ C') : P i (P i x) = P i x := by
    obtain ⟨y, rfl⟩ := C'.mkQ_surjective x
    rw [hP, hP, hpp]
  have hPo (i j : ℕ) (hij : i ≠ j) (x : W ⧸ C') : P i (P j x) = 0 := by
    obtain ⟨y, rfl⟩ := C'.mkQ_surjective x
    rw [hP, hP, hpo i j hij, map_zero]
  have hPN (i : ℕ) : LinearMap.range (P i) ≠ ⊥ := by
    obtain ⟨x, hx, hxf⟩ := hf i
    obtain ⟨y, hy⟩ := hK i hx
    intro hz
    have hq : q x = 0 := by
      rw [← hy, ← hP, LinearMap.range_eq_bot.mp hz, LinearMap.zero_apply]
    have hxH : (x : R) ∈ H := (annihilator_quotient_le H) ((Submodule.Quotient.mk_eq_zero C').mp hq)
    have hxker : x ∈ LinearMap.ker f :=
      hker ▸ (show x ∈ Submodule.comap W.subtype H from hxH)
    exact hxf hxker
  have hdim : HasFiniteUniformDimension R (W ⧸ C') :=
    hasFiniteUniformDimension_of_isNoetherian
  exact hdim ⟨_, hPN, iSupIndep_range_of_orthogonal_end P hPid hPo⟩

end DartLean.ZornFPFSimpleInjective
