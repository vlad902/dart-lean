module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal
public import DartLean.Slop.Regular.OreIBN
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

universe u

namespace DartLean

/-! # `T_100505` — a semi-Artinian ring has IBN

**Citations.** Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), Theorem (3.10),
pp 36-37 (a simple ring with a minimal left ideal is semisimple); Lam, *Lectures on Modules and
Rings* (GTM 189), Remark (1.5) and Example (1.6)(f), pp 4-5 (IBN pulls back along ring
homomorphisms; nonzero Artinian rings have IBN).

Proof: let `Q` be a maximal two-sided ideal (Zorn, `ChenExchange.exists_maximal_bad`), so
`T = R ⧸ Q` is a simple ring.  Applying the semi-Artinian hypothesis to the proper left ideal `Q`
gives a left ideal `M ⊋ Q` with `M ⧸ Q` minimal, i.e. a minimal left ideal of `T`.  By Lam FC
(3.10) `T` is semisimple, hence Noetherian, hence has IBN; IBN pulls back along `R → T` (Lam LMR
(1.5), `invariantBasisNumber_of_ringHom`).

`Nontrivial R` is added (free: DaRT assumes nontrivial rings); the zero ring is vacuously
semi-Artinian and lacks IBN.

**Strengthening.** The proof only uses that **some** simple quotient of `R` has a minimal
one-sided ideal, which DaRT cannot express.  "Nonzero socle" alone does not suffice: the full
linear ring `R_15` has nonzero socle and no IBN. -/

variable {R : Type u} [Ring R]

open ChenExchange in
/-- **T_100505**, left version: a nontrivial left semi-Artinian ring has IBN. -/
theorem P_44_of_P_177_left [Nontrivial R] (h : P_177.left R) : P_44 R := by
  obtain ⟨Q, hQ1, hQmax⟩ := exists_maximal_bad (R := R) (fun I => (1 : R) ∈ I)
    (by simp [TwoSidedIdeal.mem_bot]) (fun c hc I₀ hI₀ h1 => mem_chainSup.mp h1)
  set q := Ideal.Quotient.mk Q.asIdeal with hq
  have hqs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : Ideal.comap q ⊥ = Q.asIdeal := by
    ext x; simp [hq, Ideal.Quotient.eq_zero_iff_mem]
  have hQtop : Q.asIdeal ≠ ⊤ := fun ht =>
    hQ1 (TwoSidedIdeal.mem_asIdeal.mp (ht ▸ Submodule.mem_top))
  have hnt : Nontrivial (R ⧸ Q.asIdeal) := by
    refine ⟨⟨0, 1, fun h01 => hQ1 ?_⟩⟩
    have : q 1 = 0 := by rw [map_one]; exact h01.symm
    exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  -- `T = R ⧸ Q` is simple.
  have hsimple : IsSimpleRing (R ⧸ Q.asIdeal) := by
    refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨hnt, fun I hI => ?_⟩
    by_cases hb : I = ⊥
    · exact Or.inl hb
    refine Or.inr ?_
    have hT : I.toTwoSided ≠ ⊥ := by
      intro h0
      apply hb
      rw [← Ideal.asIdeal_toTwoSided I, h0, TwoSidedIdeal.bot_asIdeal]
    have h1 := good_comap hQmax I.toTwoSided hT
    rw [TwoSidedIdeal.mem_comap, map_one] at h1
    have : (1 : R ⧸ Q.asIdeal) ∈ I := by
      rw [← Ideal.asIdeal_toTwoSided I]; exact TwoSidedIdeal.mem_asIdeal.mpr h1
    exact (Ideal.eq_top_iff_one I).mpr this
  -- `T` has a minimal left ideal.
  obtain ⟨M, hQM, hMne, hmin⟩ := h Q.asIdeal hQtop
  have hcm : Ideal.comap q (Ideal.map q M) = M := by
    rw [Ideal.comap_map_of_surjective q hqs, hker, sup_eq_left.mpr hQM]
  have hatom : IsAtom (Ideal.map q M) := by
    refine ⟨fun hb => hMne ?_, fun L hL => ?_⟩
    · exact hcm.symm.trans ((congrArg (Ideal.comap q) hb).trans hker)
    · rcases hmin (Ideal.comap q L) (hker.symm.le.trans (Ideal.comap_mono bot_le))
        (by rw [← hcm]; exact Ideal.comap_mono hL.le) with h' | h'
      · rw [← Ideal.map_comap_of_surjective q hqs L, h']
        exact (congrArg (Ideal.map q) hker).symm.trans (Ideal.map_comap_of_surjective q hqs ⊥)
      · exfalso
        apply hL.ne
        rw [← Ideal.map_comap_of_surjective q hqs L, h']
  have hex : ∃ I : Ideal (R ⧸ Q.asIdeal), IsAtom I := ⟨Ideal.map q M, hatom⟩
  have hss : IsSemisimpleRing (R ⧸ Q.asIdeal) :=
    ((IsSimpleRing.tfae (R := R ⧸ Q.asIdeal)).out 3 1).mp hex
  have : InvariantBasisNumber (R ⧸ Q.asIdeal) := inferInstance
  exact invariantBasisNumber_of_ringHom q

/-- **T_100505** (DaRT side codes `2 ⟹ 0`, auto-mirrored): a nontrivial ring that is semi-Artinian on
the left or on the right has IBN. -/
@[dart_ring_theorem]
theorem T_100505 [Nontrivial R] (h : P_177.left R ∨ P_177.right R) : P_44 R := by
  rcases h with hl | hr
  · exact P_44_of_P_177_left hl
  · exact (P_44.symmetric_iff R).mpr (P_44_of_P_177_left (R := Rᵐᵒᵖ) hr)

end DartLean
