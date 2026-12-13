module

public import DartLean.Slop.FPF.FPFKaschFiniteTypes
public import DartLean.Slop.RingTheorems.T_100180

@[expose] public section

universe u

namespace DartLean

/-! # `T_101048` — left FPF ∧ left Kasch ∧ PI ⟹ semilocal

**Citation.**  No published source is known; the proof is this project's own.  It uses
Kaplansky's theorem (a left primitive PI ring is simple Artinian, `Kaplansky.P_4_of_P_74_of_P_51`).

**Proof.**
1. `FPFKaschFT.finite_primSet`: a left FPF, left Kasch ring has only finitely many
   left primitive ideals.  For a set `E` of annihilators of minimal left ideals, left FPF applied
   to the faithful module `R ⧸ H_E × R ⧸ H_{Eᶜ}` gives `e_E` acting on the right as the identity
   on `H_E` and as `0` on `H_{Eᶜ}`.  For each ultrafilter `U` on the primitive ideals, a maximal
   left ideal over `{g : V g = 0 for all V with ann V in some member of U}` has primitive
   annihilator `P_U` (left Kasch) with `e_E ∈ P_U ⟺ E ∉ U`; so `U ↦ P_U` is injective, which
   is impossible for an infinite index set (`2 ^ 2 ^ κ > κ` ultrafilters).
2. *Kaplansky*: each `R ⧸ ann(R ⧸ M)` is left primitive and PI, hence simple Artinian.
3. `R ⧸ J` embeds in the finite product of the Artinian modules `R ⧸ P`
   (`FPFKaschFT.P_24_of_fpf_kasch`).

The mirror `T_101048_right` is the same theorem for
`Rᵐᵒᵖ`.
-/

namespace FPFKaschFT

variable {R : Type u} [Ring R]

/-- **PI**: each left primitive factor `R ⧸ ann(R ⧸ M)` is simple Artinian (Kaplansky). -/
theorem artinian_of_P_51 (h51 : P_51 R) (M : Ideal R) (hM : M.IsMaximal) :
    IsArtinian R (R ⧸ Module.annihilator R (R ⧸ M)) := by
  let A := R ⧸ Module.annihilator R (R ⧸ M)
  let _ : Module A (R ⧸ M) := Module.quotientAnnihilator
  have hsR : IsSimpleModule R (R ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM.out
  have hs : IsSimpleModule A (R ⧸ M) := by
    have : RingHomSurjective (Ideal.Quotient.mk (Module.annihilator R (R ⧸ M))) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator R (R ⧸ M)).semilinearMap Function.bijective_id).mp hsR
  have hfaith : FaithfulSMul A (R ⧸ M) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have := hab m
    change a • m = b • m at this
    rw [sub_smul, this, sub_self]
  have h74 : P_74.left A := ⟨R ⧸ M, inferInstance, inferInstance, hs, hfaith⟩
  have h51' : P_51 A := P_51_of_surjective _ Ideal.Quotient.mk_surjective h51
  obtain ⟨-, hart⟩ := Kaplansky.P_4_of_P_74_of_P_51 h74 h51'
  exact isArtinian_of_isArtinianRing_quot _

end FPFKaschFT

variable {R : Type u} [Ring R]

/-- **T_101048** (side codes `2:79 ∧ 2:81 ∧ 0:51 ⟹ 0:24`): *left FPF ∧ left Kasch ∧ PI ⟹
semilocal.* -/
@[dart_ring_theorem]
theorem T_101048 : P_79.{u}.left R ∧ P_81.{u}.left R ∧ P_51 R → P_24 R :=
  fun ⟨hfpf, hK, h51⟩ =>
    FPFKaschFT.P_24_of_fpf_kasch hfpf hK (FPFKaschFT.artinian_of_P_51 h51)

/-- **T_101048, mirror** (side codes `3:79 ∧ 3:81 ∧ 0:51 ⟹ 0:24`). -/
theorem T_101048_right : P_79.{u}.right R ∧ P_81.{u}.right R ∧ P_51 R → P_24 R :=
  fun ⟨hfpf, hK, h51⟩ =>
    P_24.well_defined (RingEquiv.opOp R).symm
      (P_24.symmetric (T_101048 (R := Rᵐᵒᵖ) ⟨hfpf, hK, P_51.symmetric h51⟩))

end DartLean
