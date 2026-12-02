module

public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.RingTheorems.T_100

@[expose] public section

namespace DartLean

/-! # Top regularity and semilocality for coherent Kasch rings

Kasch embeddings and coherence make maximal left ideals finitely generated. Their images in
the radical quotient are therefore finitely generated and split if the quotient is regular.
A maximal left ideal containing the socle would then have a simple complement, a contradiction.
Semilocality always implies top regularity, giving the equivalence.
The maximal-ideal observation also appears in Faith, *Coherent Rings and Annihilator Conditions
in Matrix and Polynomial Rings*, Proposition 2.23A. No published source for the
full equivalence is known.
-/

universe u

variable {R : Type u} [Ring R]

private theorem fg_maximal_of_coherent_kasch
    (hc : P_87.left R) (hk : P_81.left R) (M : Ideal R) (hm : M.IsMaximal) : M.FG := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hk (R ⧸ M) (isSimpleModule_iff_isCoatom.mpr hm.out)
  have := hc I (fg_of_isSimpleModule I hI)
  let f := e.toLinearMap.comp M.mkQ
  have hf : Function.Surjective f := e.surjective.comp (Submodule.mkQ_surjective M)
  have hker : LinearMap.ker f = M := by
    rw [show f = e.toLinearMap.comp M.mkQ from rfl, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective)]
    exact Submodule.ker_mkQ M
  exact hker ▸ Module.FinitePresentation.fg_ker f hf

private theorem semilocal_of_coherent_kasch_regular
    (hc : P_87.left R) (hk : P_81.left R) (hreg : P_31 R) : P_24 R := by
  let B := R ⧸ Ring.jacobson R
  let q : R →+* B := Ideal.Quotient.mk (Ring.jacobson R)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hSoc : Ring.socle B = ⊤ := by
    by_contra hn
    obtain ⟨M, hm, hSM⟩ := Ideal.exists_le_maximal (Ring.socle B) hn
    let L := Ideal.comap q M
    have hL : L.IsMaximal := Ideal.comap_isMaximal_of_surjective q hq (H := hm)
    have hMf : M.FG := by
      have h := (fg_maximal_of_coherent_kasch hc hk L hL).map q
      rwa [Ideal.map_comap_of_surjective q hq] at h
    obtain ⟨N, hN⟩ := CleanContinuous.exists_isCompl_of_fg
      (show IsVonNeumannRegular B from hreg) hMf
    have hNa : IsAtom N := hN.symm.isAtom_iff_isCoatom.mpr hm.out
    exact hNa.ne_bot (hN.disjoint.symm.eq_bot_of_le (le_trans
      (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hNa)) hSM))
  have : IsSemisimpleRing B := (socle_eq_top_iff_isSemisimpleRing B).mp hSoc
  exact (inferInstance : IsArtinianRing B)

/-- For a left coherent left Kasch ring, top regularity and semilocality coincide. -/
@[dart_ring_theorem]
theorem T_101619 :
    (P_87.left R ∧ P_81.left R ∧ P_31 R) ↔ (P_87.left R ∧ P_81.left R ∧ P_24 R) :=
  ⟨fun ⟨hc, hk, hr⟩ => ⟨hc, hk, semilocal_of_coherent_kasch_regular hc hk hr⟩,
    fun ⟨hc, hk, hs⟩ => ⟨hc, hk, T_100 hs⟩⟩

/-- The right-handed form. -/
theorem T_101619_right :
    (P_87.right R ∧ P_81.right R ∧ P_31 R) ↔ (P_87.right R ∧ P_81.right R ∧ P_24 R) := by
  change (P_87.left Rᵐᵒᵖ ∧ P_81.left Rᵐᵒᵖ ∧ P_31.toPred R) ↔
    (P_87.left Rᵐᵒᵖ ∧ P_81.left Rᵐᵒᵖ ∧ P_24.toPred R)
  rw [P_31.symmetric_iff R, P_24.symmetric_iff R]
  exact T_101619 (R := Rᵐᵒᵖ)

end DartLean
