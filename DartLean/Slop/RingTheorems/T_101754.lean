module

public import DartLean.Slop.Injectivity.ChattersKhuri
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.SocleDivisionQuotient

@[expose] public section

/-! # Baer simple-injective rings with essential socle are CS

Simple-image maps separate each submodule of the socle from the remaining socle elements.
For any left ideal its intersection with the socle is essential. Nonsingularity makes every
multiplier annihilating the intersection annihilate the whole ideal. Thus a left ideal
with zero right annihilator contains the socle and is essential. Chatters–Khuri's
cononsingularity criterion gives CS.

No published source for the full implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

private theorem exists_socle_separator (hsi : P_107.left R) {A : Ideal R}
    (hA : A ≤ Ring.socle R) {x : R} (hx : x ∈ Ring.socle R) (hxA : x ∉ A) :
    ∃ u ∈ rightAnnihilator (A : Set R), x * u ≠ 0 := by
  classical
  let S := Ring.socle R
  let B : Submodule R S := Submodule.comap S.subtype A
  let xS : S := ⟨x, hx⟩
  have x0 : B.mkQ xS ≠ 0 := fun h => hxA ((Submodule.Quotient.mk_eq_zero B).mp h)
  have hn : ∃ J : Submodule R (S ⧸ B), IsCoatom J ∧ B.mkQ xS ∉ J := by
    by_contra! h
    have hmem : B.mkQ xS ∈ Module.jacobson R (S ⧸ B) :=
      Submodule.mem_sInf.mpr fun J hJ => h J hJ
    rw [IsSemisimpleModule.jacobson_eq_bot, Submodule.mem_bot] at hmem
    exact x0 hmem
  obtain ⟨J, hJ, hxJ⟩ := hn
  let K := Submodule.comap B.mkQ J
  have hK : IsCoatom K := SocleDiv.isCoatom_comap_mkQ hJ
  obtain ⟨C, hC⟩ := exists_isCompl K
  have : IsSimpleModule R (S ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  have : IsSimpleModule R C := IsSimpleModule.congr (K.quotientEquivOfIsCompl C hC).symm
  let p := C.projectionOnto K hC.symm
  let i : C →ₗ[R] R := S.subtype.comp C.subtype
  let f : S →ₗ[R] R := i.comp p
  have hsurj : Function.Surjective p := Submodule.projectionOnto_surjective hC.symm
  have hinj : Function.Injective i := S.injective_subtype.comp C.injective_subtype
  have hrange : LinearMap.range f = LinearMap.range i := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hsimple : IsSimpleModule R (LinearMap.range f) := by
    rw [hrange]
    exact IsSimpleModule.congr (LinearEquiv.ofInjective i hinj).symm
  obtain ⟨u, hu⟩ := (P_107_left_iff R).mp hsi S f hsimple
  have hzero (y : S) (hy : y ∈ K) : f y = 0 := by
    have hp : p y = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).mpr hy
    change i (p y) = 0
    rw [hp, map_zero]
  refine ⟨u, ?_, ?_⟩
  · intro y hy
    have hyS := hA hy
    rw [← hu y hyS]
    apply hzero
    change B.mkQ ⟨y, hyS⟩ ∈ J
    have : B.mkQ ⟨y, hyS⟩ = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hy
    rw [this]
    exact J.zero_mem
  · intro h
    apply hxJ
    have hf : f xS = 0 := (hu x hx).trans h
    have hp : p xS = 0 := hinj (by rw [map_zero]; exact hf)
    exact (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).mp hp

private theorem leftCS_of_baer_simpleInjective_essentialSocle
    (hB : P_7 R) (hsi : P_107.left R) (hess : P_101.left R) : P_110.left R := by
  apply ChattersKhuri.P_110_left_of_P_7_of_isLeftCononsingular hB
  intro L hL
  let S := Ring.socle R
  let A : Ideal R := L ⊓ S
  have hAL : IsEssentialIn A L := by
    refine ⟨inf_le_left, fun K hKL hK hbot => hess K hK ?_⟩
    apply le_bot_iff.mp
    rw [← hbot]
    intro x hx
    exact ⟨⟨hKL hx.2, hx.1⟩, hx.2⟩
  apply hess.mono
  intro x hx
  by_contra hxL
  obtain ⟨u, hu, hxu⟩ := exists_socle_separator hsi (show A ≤ S from inf_le_right)
    hx (fun hxA => hxL hxA.1)
  apply hxu
  rw [hL u ?_, mul_zero]
  intro y hy
  apply ChattersKhuri.isLeftNonsingular_of_P_7 hB
  let F : R →ₗ[R] R := LinearMap.mulRight R y
  apply (isEssential_comap_of_isEssentialIn F hAL (fun r => L.mul_mem_left r hy)).mono
  intro r hr
  apply mem_leftAnnihilator_singleton.mpr
  change r * y ∈ A at hr
  rw [← mul_assoc]
  exact hu _ hr

@[dart_ring_theorem]
theorem T_101754 : P_7 R ∧ P_107.left R ∧ P_101.left R → P_110.left R :=
  fun ⟨hB, hsi, hess⟩ => leftCS_of_baer_simpleInjective_essentialSocle hB hsi hess

/-- The right-handed form. -/
theorem T_101754_mirror : P_7 R ∧ P_107.right R ∧ P_101.right R → P_110.right R :=
  fun ⟨hB, hsi, hess⟩ => T_101754 (R := Rᵐᵒᵖ) ⟨P_7.symmetric hB, hsi, hess⟩

end DartLean
