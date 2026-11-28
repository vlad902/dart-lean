module

public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingTheorems.T_100533
public import DartLean.Slop.RingTheorems.T_100609
public import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

universe u

namespace DartLean

/-! # An FGC ring with essential socle has stable range one

Use Brandal's factor classification (LNM 723, Main Theorem 9.1). The valuation factors
are local (or trivial), and the torch factors have stable range one by `T_100533`.
An essential socle descends to direct factors, so the domain factors have nonzero socle
and are fields. Stable range one then follows coordinatewise.

This is a consequence of the classification and the torch stable range theorem.
No published source for the combined statement is known.
-/

private theorem stableRangeOne_of_chain {A : Type u} [CommRing A]
    (h : P_76.left A) : P_27 A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro a b x hx
    exact ⟨0, Subsingleton.elim (a + 0 * b) 1 ▸ isUnit_one⟩
  · have : IsLocalRing A := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal A
      refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => ?_⟩
      rcases h N M with hle | hle
      · exact hN.eq_of_le hM.ne_top hle
      · exact (hM.eq_of_le hN.ne_top hle).symm
    exact isStableRange1_of_isLocalRing

@[dart_ring_theorem]
theorem T_101502 {R : Type u} [Ring R] : P_168 R ∧ P_101.left R → P_27 R := by
  rintro ⟨⟨hc, hfgc⟩, hsoc⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  refine IsFGCRing.factor_induction (motive := fun A _ => P_101.left A → P_27 A)
    ?_ ?_ ?_ hfgc hsoc
  · intro A _ hA hs
    rcases hA with hval | ⟨hdom, -, -⟩ | htorch
    · exact stableRangeOne_of_chain hval.1
    · have hs' : Ring.socle A ≠ ⊥ := by
        simpa using hs ⊤ top_ne_bot
      let : Field A := (isField_of_isDomain_of_socle_ne_bot hs').toField
      exact isStableRange1_of_isLocalRing
    · exact T100533.stableRangeOne_of_isTorch htorch
  · intro A B _ _ ihA ihB h a b x hx
    have hA := ihA (MP_100001_P_101 h)
    have hB := ihB (MP_100001_P_101 (P_101.well_defined RingEquiv.prodComm h))
    obtain ⟨y₁, hy₁⟩ := hA a.1 b.1 x.1 (congrArg Prod.fst hx)
    obtain ⟨y₂, hy₂⟩ := hB a.2 b.2 x.2 (congrArg Prod.snd hx)
    exact ⟨(y₁, y₂), Prod.isUnit_iff.mpr ⟨hy₁, hy₂⟩⟩
  · intro A B _ _ e ih h
    exact P_27.well_defined e (ih (P_101.well_defined e.symm h))

theorem T_101502_right {R : Type u} [Ring R] : P_168 R ∧ P_101.right R → P_27 R := by
  rintro ⟨hfgc, hsoc⟩
  exact T_101502 ⟨hfgc, (RingProperty.left_iff_right_of_isMulCommutative hfgc.1).mpr hsoc⟩

end DartLean
