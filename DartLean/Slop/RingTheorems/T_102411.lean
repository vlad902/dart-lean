module

public import DartLean.Slop.Injectivity.RightSIHelpers
public import DartLean.Slop.Injectivity.OsofskySmith
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingTheorems.T_102553
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean
namespace RightSIFgSocle

open MulOpposite
open SICountableSocle

variable {A : Type u} [Ring A]

/-! # `T_102411` — NI ∧ f.g. left socle ∧ right simple-injective ⟹ f.g. right socle

The first part `isotypicComponent_simple` is the multiplicity-free part: two independent
isomorphic minimal left ideals would let maximal-complement projections produce a square-zero
element carrying one generator to the other. The second part, `finite_isotypicComponents`, uses
that under left mininjectivity every isotypic component of the left socle maps, under `op`, to a
nonzero ideal inside the right socle; if there were infinitely many, the right socle would not be
Noetherian. `fg_socle` combines both with the isotypic decomposition of the left socle.  No
published source is known; the proof is this project's own. -/

theorem isotypicComponent_simple (hNI : P_33 A) (hsi : P_107.left A)
    (c : isotypicComponents A A) : IsSimpleModule A c.val := by
  classical
  have hc_le : c.val ≤ Ring.socle A := by
    rw [socle_eq_sSup_isotypicComponents]
    exact le_sSup c.property
  have hc_ne : c.val ≠ ⊥ := (bot_lt_isotypicComponents c.property).ne'
  have hc_ss : IsSemisimpleModule A c.val :=
    isSemisimpleModule_of_le (isSemisimpleModule_socle A) hc_le
  obtain ⟨S, hS, hcS⟩ := c.property
  have hIso : IsIsotypicOfType A c.val S := by
    rw [hcS]
    exact IsIsotypicOfType.isotypicComponent A A S
  rw [isSimpleModule_iff_isAtom]
  refine ⟨hc_ne, fun K hK => ?_⟩
  by_contra hKne
  have hKle : K ≤ c.val := le_of_lt hK
  obtain ⟨m, hmK, hmS⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule hc_ss hKle hKne
  obtain ⟨D, hDc, hKD, hdisjKD⟩ :=
    exists_compl_le_of_isSemisimpleModule hc_ss hKle (le_refl c.val)
  have hDne : D ≠ ⊥ := by
    intro hDbot
    apply hK.ne
    rw [← hKD, hDbot, sup_bot_eq]
  obtain ⟨n, hnD, hnS⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule hc_ss hDc hDne
  have hmc : m ≤ c.val := hmK.trans hKle
  have hnc : n ≤ c.val := hnD.trans hDc
  let : IsSimpleModule A S := hS
  let : IsSimpleModule A m := hmS
  let : IsSimpleModule A n := hnS
  obtain ⟨em⟩ := (isIsotypicOfType_submodule_iff.mp hIso) m hmc
  obtain ⟨en⟩ := (isIsotypicOfType_submodule_iff.mp hIso) n hnc
  have hdisj : Disjoint m n :=
    hdisjKD.mono hmK hnD
  exact RightSIHelpers.false_of_independent_isomorphic_isSimpleModule hNI hsi hmS hnS hdisj
    (em.trans en.symm)

theorem finite_isotypicComponents (hsi : P_107.left A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (isotypicComponents A A).Finite := by
  classical
  by_contra hinf
  rw [Set.not_finite] at hinf
  set s := isotypicComponents A A
  set ε : ℕ ↪ s := hinf.natEmbedding _
  let d : ℕ → isotypicComponents A A := fun n => ⟨(ε n).val, (ε n).property⟩
  have hd_inj : Function.Injective d := fun m n h =>
    ε.injective (Subtype.ext (congrArg Subtype.val h))
  have hindAll : iSupIndep (fun x : isotypicComponents A A => x.val) :=
    (sSupIndep_iff (isotypicComponents A A)).mp (sSupIndep_isotypicComponents A A)
  have hind_d : iSupIndep (fun n => (d n).val) :=
    hindAll.comp hd_inj
  have hrc : ∀ n, FPFSocle.RightClosed (d n).val := by
    intro n x hx r
    have htwo := isFullyInvariant_iff_isTwoSided.mp
      (Submodule.IsFullyInvariant.of_mem_isotypicComponents (d n).property)
    exact htwo.mul_mem_of_left r hx
  let D : ℕ → Ideal Aᵐᵒᵖ := fun n => FPFSocle.opIdeal (d n).val (hrc n)
  have hDind : iSupIndep D := FPFSocle.iSupIndep_opIdeal (fun n => (d n).val) hrc hind_d
  have hDle : ∀ n, D n ≤ Ring.socle Aᵐᵒᵖ := by
    intro n y hy
    have hmi : P_179.left A := MinInjKasch.P_179_left_of_P_107 hsi
    have hySoc : y.unop ∈ Ring.socle A := by
      have hle : (d n).val ≤ Ring.socle A := by
        rw [socle_eq_sSup_isotypicComponents]
        exact le_sSup (d n).property
      exact hle (show y.unop ∈ (d n).val from hy)
    have hop : op y.unop ∈ Ring.socle Aᵐᵒᵖ := MinInjHelpers.op_mem_socle hmi hySoc
    simpa using hop
  have hDne : ∀ n, D n ≠ ⊥ := by
    intro n hbot
    have hne := (bot_lt_isotypicComponents (d n).property).ne'
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hopx : op x ∈ D n := by
      change op x ∈ FPFSocle.opIdeal (d n).val (hrc n)
      exact hx
    rw [hbot] at hopx
    exact hx0 (MulOpposite.op_injective (by simpa using hopx))
  have hnoe : IsNoetherian Aᵐᵒᵖ (Ring.socle Aᵐᵒᵖ) :=
    isNoetherian_of_isSemisimpleModule_of_fg (isSemisimpleModule_socle Aᵐᵒᵖ) hfg
  exact not_iSupIndep_of_isNoetherian hnoe hDle hDne hDind

theorem fg_socle (hNI : P_33 A) (hsi : P_107.left A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (Ring.socle A).FG := by
  classical
  have hfin := finite_isotypicComponents hsi hfg
  have hsimple : ∀ c : isotypicComponents A A, IsSimpleModule A c.val :=
    fun c => isotypicComponent_simple hNI hsi c
  have hsup : Ring.socle A = sSup (isotypicComponents A A) :=
    socle_eq_sSup_isotypicComponents (R := A)
  rw [hsup, sSup_eq_iSup']
  have : Finite (isotypicComponents A A) := hfin
  exact Submodule.fg_iSup _ fun c => fg_of_isSimpleModule c.val (hsimple c)

end RightSIFgSocle
end DartLean

namespace DartLean

variable {R : Type u} [Ring R]

/-- **`T_102411`** (`33+ ∧ 99L+ ∧ 107R+ ⟹ 99R+`): an NI right simple-injective ring with
finitely generated left socle has finitely generated right socle. -/
@[dart_ring_theorem]
theorem T_102411 : P_33 R ∧ P_99.left R ∧ P_107.right R → P_99.right R := by
  rintro ⟨h33, h99, h107⟩
  have h99' : (Ring.socle (Rᵐᵒᵖ)ᵐᵒᵖ).FG := P_99.well_defined (RingEquiv.opOp R) h99
  exact RightSIFgSocle.fg_socle (A := Rᵐᵒᵖ) (P_33.symmetric h33) h107 h99'

end DartLean
