module

public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

@[expose] public section

universe u

namespace DartLean

/-- **A Noetherian domain of dimension `≤ 1` is an almost maximal ring.** For `I ≠ 0`, every
prime of `R ⧸ I` comes from a nonzero prime of `R`, which is maximal; so `R ⧸ I` is Noetherian of
dimension `0`, i.e. Artinian, and an Artinian ring is linearly compact
(`isLinearlyCompact_of_isArtinianRing`). -/
theorem P_174_of_dimensionLEOne (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] : P_174 R := by
  refine ⟨⟨⟨mul_comm⟩⟩, fun I hI => ?_⟩
  have : Ring.KrullDimLE 0 (R ⧸ I) := by
    refine Ring.krullDimLE_zero_iff.mpr fun Q hQ => ?_
    have hP : (Q.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
    have hIP : I ≤ Q.comap (Ideal.Quotient.mk I) := fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    have hne : Q.comap (Ideal.Quotient.mk I) ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIP))
    have hmax := Ring.DimensionLEOne.maximalOfPrime hne hP
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le (Ideal.Quotient.mk_surjective (I := I))
      (m := Q.comap (Ideal.Quotient.mk I)) (by rw [Ideal.mk_ker]; exact hIP)
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  have : IsNoetherianRing (R ⧸ I) := Ideal.Quotient.isNoetherianRing I
  have : IsArtinianRing (R ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact ⟨⟨⟨mul_comm⟩⟩, isLinearlyCompact_of_isArtinianRing⟩

/-- **T_100489** (not a DaRT `LOG` id; the proposed row is `T_100489/LOG.yaml`): *"ring is Dedekind
domain `===>` ring is almost maximal ring."*

**Source.** H. Matsumura, *Commutative Ring Theory*, Exercise 5.2, p. 37 (solution p. 289: a
Noetherian ring of dimension `0` is Artinian), applied to `R ⧸ I` for `I ≠ 0`; T. Y. Lam, *Lectures on Modules and Rings*,
Proposition (19.64), p. 529 (an Artinian module is linearly compact).

**Generalization.** The proof (`P_174_of_dimensionLEOne`) uses only that `R` is a Noetherian
domain of Krull dimension `≤ 1`; integral closure is not needed (e.g. `k⟦t², t³⟧` is almost
maximal too). That generalization is not recorded as the row: with `ring_dim_deduced("1",0,1)` in
place of "Dedekind" it is already derivable from DaRT + adopted rows. The
Dedekind row is new because it also covers the dimension-`0` case (fields), which the engine cannot
split off. Statement as in the entry. -/
@[dart_ring_theorem]
theorem T_100489 {R : Type u} [Ring R] (h : P_111 R) : P_174 R := by
  obtain ⟨hc, hd⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDedekindDomain R := hd
  exact P_174.well_defined (RingEquiv.refl R) (P_174_of_dimensionLEOne R)

end DartLean
