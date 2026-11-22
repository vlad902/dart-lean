module

public import DartLean.Slop.QuasiFrobenius.CogeneratorFiniteSimple
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100661` — left cogenerator ∧ left f.g. socle ⟹ left pseudo-Frobenius

**Citation** (`T_100661/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999),
Theorem 19.25, (8) ⟹ (4) (also F. Kasch, *Modules and Rings*, LMS Monographs 17 (1982),
Theorem 12.5.2, (1) ⟹ (5)).

**Proof** (left modules).
1. A left cogenerator ring is left Kasch (`p81_left_of_p102`): every simple left module is
   isomorphic to a minimal left ideal.
2. All minimal left ideals lie in the socle, which is a finitely generated semisimple (hence
   Noetherian) module.  Minimal left ideals of pairwise distinct isomorphism classes form an
   independent family there, so there are only finitely many classes of simple left modules
   (`finite_simpleClass_of_p81_of_fg_socle`).
3. A left cogenerator ring with finitely many simple classes is left self-injective
   (N–Y Theorem 1.56 (6) ⟹ (1), `CogenFinite.injective_of_p102_of_finite`).
4. Left self-injective + left Kasch is left PF (`p78_left_iff_injective_and_kasch`).
-/

namespace CogenFGSocle

open CogenFinite

variable {R : Type u} [Ring R]

/-- A left Kasch ring with finitely generated left socle has only finitely many isomorphism
classes of simple left modules. -/
theorem finite_simpleClass_of_p81_of_fg_socle (hk : P_81.left R)
    (hfg : (Ring.socle R).FG) : Finite (SimpleClass R) := by
  classical
  choose I hIs hIc using CSKasch.exists_ideal_of_class hk
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr hfg
  have : IsNoetherian R (Ring.socle R) := inferInstance
  have hle : ∀ c, I c ≤ Ring.socle R := fun c => TauCeti.le_socle (hIs c)
  let J : SimpleClass R → Submodule R (Ring.socle R) := fun c =>
    Submodule.comap (Ring.socle R).subtype (I c)
  have hJe : ∀ c, Nonempty (J c ≃ₗ[R] I c) := fun c =>
    ⟨Submodule.comapSubtypeEquivOfLe (hle c)⟩
  have hJs : ∀ c, IsSimpleModule R (J c) := fun c =>
    have := hIs c
    IsSimpleModule.congr (hJe c).some
  have hJc : ∀ c, CSKasch.IsOfClass c (J c) := fun c => (hIc c).of_equiv (hJe c).some
  have hind : iSupIndep J := by
    intro c
    have hat := (isSimpleModule_iff_isAtom.mp (hJs c))
    rcases hat.le_iff.mp (inf_le_left : J c ⊓ ⨆ d, ⨆ (_ : d ≠ c), J d ≤ J c) with h | h
    · exact disjoint_iff.mpr h
    · exfalso
      have hsub : J c ≤ sSup {N | ∃ d, d ≠ c ∧ N = J d} := by
        rw [← h]
        refine inf_le_right.trans (iSup_le fun d => iSup_le fun hd => le_sSup ⟨d, hd, rfl⟩)
      have := hJs c
      have : ∀ N : {N | ∃ d, d ≠ c ∧ N = J d}, IsSimpleModule R (N : Submodule R (Ring.socle R)) := by
        rintro ⟨N, d, -, rfl⟩
        exact hJs d
      obtain ⟨N, ⟨d, hd, rfl⟩, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup (J c) _ hsub
      exact hd ((hJc c).unique ((hJc d).of_equiv e)).symm
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have huniv : {c | J c ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun c => (isSimpleModule_iff_isAtom.mp (hJs c)).1
  rw [huniv] at hfin
  exact Set.finite_univ_iff.mp hfin

end CogenFGSocle

variable {R : Type u} [Ring R]

/-- **T_100661** (matching `T_100661/LOG.yaml`, side codes `2:102 ∧ 2:99 ⟹ 2:78`):
*left cogenerator ∧ finitely generated left socle ⟹ left pseudo-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100661 : P_102.{u}.left R ∧ P_99.left R → P_78.left R := by
  rintro ⟨hcog, hfg⟩
  have hk : P_81.left R := p81_left_of_p102 hcog
  have := CogenFGSocle.finite_simpleClass_of_p81_of_fg_socle hk hfg
  exact p78_left_iff_injective_and_kasch.mpr ⟨CogenFinite.injective_of_p102_of_finite hcog, hk⟩

/-- **T_100661, right-handed mirror** (`3:102 ∧ 3:99 ⟹ 3:78`). -/
theorem T_100661_right : P_102.{u}.right R ∧ P_99.right R → P_78.right R :=
  T_100661 (R := Rᵐᵒᵖ)

end DartLean
