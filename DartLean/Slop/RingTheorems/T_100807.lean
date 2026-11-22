module

public import DartLean.Slop.RingTheorems.T_100808
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100807` — left cogenerator ∧ subdirectly irreducible ⟹ top simple Artinian

**Proof.**  Let `R` be a left cogenerator ring that is subdirectly irreducible.
1. `R` is left Kasch (`p81_left_of_p102`), so for every simple class `c` the homogeneous component
   `H_c` of the left socle (the sum of the minimal left ideals of class `c`) is nonzero.
2. `H_c` is a two-sided ideal (right multiplication maps a minimal left ideal of class `c` to `0`
   or to one of class `c`, `mul_mem_homSoc`), and `H_c ∩ H_{c'} = 0` for `c ≠ c'`.  The monolith
   lies in both, so there is only one simple left module up to isomorphism
   (`subsingleton_simpleClass`).
3. A left cogenerator ring with finitely many simple left modules is left PF (Lam, *Lectures on
   Modules and Rings*, GTM 189, Theorem (19.25) (8) ⟹ (1), mirrored; here
   `CogenOrthFinite.p78_left_of_p102_of_finite`), hence semilocal.
4. Every simple left `R ⧸ J`-module is a simple left `R`-module, so the semisimple ring `R ⧸ J` is
   isotypic, i.e. simple Artinian (Wedderburn–Artin, `isSimpleRing_isArtinianRing_iff`).

The rule is not
stated in the literature (the SI reduction in steps 1–2 is own), so it is uncited.
-/

namespace CogenSI

open CSKasch

variable {R : Type u} [Ring R]

/-- A homogeneous component of the left socle is closed under right multiplication. -/
theorem mul_mem_homSoc {Z : Set (SimpleClass R)} {x : R} (hx : x ∈ homSoc (E := R) Z) (r : R) :
    x * r ∈ homSoc (E := R) Z := by
  set φ : Module.End R R := LinearMap.toSpanSingleton R R r
  have hle : homSoc (E := R) Z ≤ (homSoc (E := R) Z).comap φ := by
    refine sSup_le fun T ⟨hT, hTZ⟩ => ?_
    rw [← Submodule.map_le_iff_le_comap]
    by_cases h : ∀ y ∈ T, φ y = 0
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      rw [h y hy]
      exact zero_mem _
    push Not at h
    obtain ⟨y, hy, hy0⟩ := h
    obtain ⟨hs, ⟨e⟩⟩ := map_simple hT φ hy hy0
    exact le_sSup ⟨hs, hTZ.of_equiv e⟩
  exact hle hx

/-- Homogeneous components of distinct classes meet in `0`. -/
theorem homSoc_inf_eq_bot {c c' : SimpleClass R} (hcc' : c ≠ c') :
    homSoc (E := R) {c} ⊓ homSoc (E := R) {c'} = ⊥ := by
  by_contra hne
  obtain ⟨T, hT, hTs⟩ := hes_homSoc (E := R) {c} _ inf_le_left hne
  exact not_classIn_of_disjoint (Set.disjoint_singleton.mpr hcc')
    (classIn_of_le_homSoc hTs (hT.trans inf_le_left))
    (classIn_of_le_homSoc hTs (hT.trans inf_le_right))

/-- Over a left Kasch ring every homogeneous component is nonzero. -/
theorem exists_mem_homSoc_ne_zero (hk : P_81.left R) (c : SimpleClass R) :
    ∃ x ∈ homSoc (E := R) {c}, x ≠ 0 := by
  obtain ⟨I, hIs, hIc⟩ := exists_ideal_of_class hk c
  have hle : I ≤ homSoc (E := R) {c} := le_sSup ⟨hIs, c, rfl, hIc⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (isSimpleModule_iff_isAtom.mp hIs).1
  exact ⟨x, hle hx, hx0⟩

/-- **A left Kasch, subdirectly irreducible ring has a single simple left module** up to
isomorphism. -/
theorem subsingleton_simpleClass (hk : P_81.left R) (h178 : P_178 R) :
    Subsingleton (SimpleClass R) := by
  obtain ⟨M, hM, hmin⟩ := h178
  obtain ⟨y, hyM, hy0⟩ : ∃ y ∈ M, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (eq_bot_iff.mpr fun z hz => (TwoSidedIdeal.mem_bot R).mpr (h z hz))
  have hmem : ∀ c : SimpleClass R, y ∈ homSoc (E := R) {c} := by
    intro c
    let H : Ideal R := homSoc (E := R) {c}
    have : H.IsTwoSided := ⟨fun b ha => mul_mem_homSoc ha b⟩
    obtain ⟨x, hx, hx0⟩ := exists_mem_homSoc_ne_zero hk c
    have hne : H.toTwoSided ≠ ⊥ := fun hb => hx0 <| by
      have : x ∈ H.toTwoSided := Ideal.mem_toTwoSided.mpr hx
      rwa [hb, TwoSidedIdeal.mem_bot] at this
    exact Ideal.mem_toTwoSided.mp (hmin _ hne hyM)
  refine ⟨fun c c' => by_contra fun hcc' => hy0 ?_⟩
  have := homSoc_inf_eq_bot hcc'
  have hy : y ∈ homSoc (E := R) {c} ⊓ homSoc (E := R) {c'} := ⟨hmem c, hmem c'⟩
  rwa [this, Submodule.mem_bot] at hy

/-- **If `R` has a single simple left module, so does any quotient ring `S`**: `S` is isotypic. -/
theorem isIsotypic_of_surjective [Subsingleton (SimpleClass R)] {S : Type u} [Ring S]
    (π : R →+* S) (hπ : Function.Surjective π) : IsIsotypic S S := by
  have : RingHomSurjective π := ⟨hπ⟩
  intro A _ B _
  let _ : Module R A := Module.compHom A π
  let _ : Module R B := Module.compHom B π
  have hsimp : ∀ (V : Submodule S S) [IsSimpleModule S V],
      letI : Module R V := Module.compHom V π; IsSimpleModule R V := by
    intro V _
    let _ : Module R V := Module.compHom V π
    let l : V →ₛₗ[π] V := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).mpr inferInstance
  obtain ⟨cA, hA⟩ := exists_isOfClass (hsimp A)
  obtain ⟨cB, hB⟩ := exists_isOfClass (hsimp B)
  obtain rfl := Subsingleton.elim cA cB
  obtain ⟨eA⟩ := hA
  obtain ⟨eB⟩ := hB
  let e : B ≃ₗ[R] A := eB.trans eA.symm
  refine ⟨{ e.toAddEquiv with map_smul' := fun s x => ?_ }⟩
  obtain ⟨r, rfl⟩ := hπ s
  exact e.map_smul r x

/-- **Core of T_100807.** -/
theorem p30_of_p102_of_p178 (hcog : P_102.{u}.left R) (h178 : P_178 R) : P_30 R := by
  have hk : P_81.left R := p81_left_of_p102 hcog
  have := subsingleton_simpleClass hk h178
  have h78 : P_78.left R := CogenOrthFinite.p78_left_of_p102_of_finite hcog
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := (T_86.mp h78).2.2
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hart
  have hnt : Nontrivial R := by
    obtain ⟨M, hM, -⟩ := h178
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact hM (eq_bot_iff.mpr fun z _ => (TwoSidedIdeal.mem_bot R).mpr (Subsingleton.elim z 0))
  have hntq : Nontrivial (R ⧸ Ring.jacobson R) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    refine Ideal.Quotient.nontrivial_iff.mpr fun h => hm.ne_top (eq_top_iff.mpr ?_)
    rw [← h]
    exact Ring.jacobson_le_of_isMaximal m
  have hiso : IsIsotypic (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    isIsotypic_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact ⟨(isSimpleRing_isArtinianRing_iff.mpr ⟨hss, hiso, hntq⟩).1, hart⟩

end CogenSI

variable {R : Type u} [Ring R]

/-- **T_100807** (matching `T_100807/LOG.yaml`, side codes `2:102 ∧ 0:178 ⟹ 0:30`): *a subdirectly
irreducible left cogenerator ring is top simple Artinian.* -/
@[dart_ring_theorem]
theorem T_100807 : P_102.{u}.left R ∧ P_178 R → P_30 R := fun ⟨hcog, h178⟩ =>
  CogenSI.p30_of_p102_of_p178 hcog h178

/-- **T_100807, mirror** (side codes `3:102 ∧ 0:178 ⟹ 0:30`): `T_100807` at `Rᵐᵒᵖ`. -/
theorem T_100807_right : P_102.{u}.right R ∧ P_178 R → P_30 R := fun ⟨hcog, h178⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_30).mpr
    (T_100807 (R := Rᵐᵒᵖ) ⟨hcog, (SymmetricRingProperty.symmetric_iff' R P_178).mp h178⟩)

end DartLean
