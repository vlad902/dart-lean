module

public import DartLean.Slop.Divisibility.PIRUniformFactors
public import DartLean.Slop.RingProperties.P_162.Meta
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.RingProperties.P_94.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100924` — NI ∧ PIR (L) ∧ CS (R) ⟹ coherent (R) ∧ Bezout (R) ∧ Ore (R)

**Proof.**  This project's own argument; DaRT's publications were searched (Goldie, Cohn,
Jategaonkar, principal ideal / CS rings) and none states it.  The engine is
`DartLean/Slop/Divisibility/PIRUniformFactors.lean`.
1. *Decomposition* (T_100733/T_100734, `PIRNIDecomposition.exists_decomposition`): an NI left PIR is a
   finite product of left PIRs `T` with a nilpotent completely prime ideal `N`.  Such a factor has
   only the idempotents `0`, `1`, so right CS of the product makes each factor **right uniform**
   (`rightUniform_factor`).  The three conclusions pass to finite products (`MP_5`).
2. *`N = 0`*: `T` is a right uniform left PID domain.  Cohn's 2-fir trick (`exists_gen`) shows
   `a₁ T + a₂ T` is principal, so `T` is a right Bezout domain, hence right coherent and right Ore.
3. *`N ≠ 0`*: with `W = Nᵐ` the top nonzero power, the left annihilator of `W` lies in `N`
   (else `{y ∈ N | yN = 0} = W` gives `aᵐ N = 0` for some `a ∉ N`, against uniformity); this
   makes every `a ∉ N` a unit (`isUnit_of_notMem`), so `T` is local with nilpotent `J = N = T a₀`.
   Right uniformity at the top layer and `a₀ T ⊆ T a₀` give `Nᵏ = a₀ᵏ T` for every `k`, so the
   right ideals are exactly the `Nᵏ` (`isPrincipalIdealRing_op`): `T` is a right PIR (hence right
   Noetherian, coherent and Bezout) whose regular elements are units (hence right Ore).

The hypothesis NI is used for the decomposition; whether it can be dropped is open.
-/

variable {R : Type u} [Ring R]

/-- **T_100924** (matching `T_100924/LOG.yaml`, `0:33 ∧ 2:66 ∧ 3:110 ⟹ 3:87 ∧ 3:67 ∧ 3:94`):
*an NI left principal ideal ring that is right CS is right coherent, right Bezout and right Ore.* -/
@[dart_ring_theorem]
theorem T_100924 :
    P_33 R ∧ P_66.left R ∧ P_110.right R → P_87.right R ∧ P_67.right R ∧ P_94.right R := by
  rintro ⟨h33, h66, h110⟩
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : IsPrincipalIdealRing Rᵐᵒᵖ := ⟨fun I => ⟨⟨0, by
      ext x
      simp [Subsingleton.elim x 0]⟩⟩⟩
    obtain ⟨h87, h67⟩ := PIRUniform.P_87_P_67_right_of_isPIR_op (T := R)
    exact ⟨h87, h67,
      (P_94_left_right_of_forall_isUnit fun s _ => isUnit_of_subsingleton s).2⟩
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ := PIRNIDecomposition.exists_decomposition h33
  have hcs : P_110.right (∀ i, R ⧸ I i) := P_110.well_defined (RingEquiv.op E) h110
  let E' : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ I i)ᵐᵒᵖ :=
    (RingEquiv.op E).trans (piMulOppositeRingEquiv fun i => R ⧸ I i)
  have hfactor : ∀ i, P_87.right (R ⧸ I i) ∧ P_67.right (R ⧸ I i) ∧ P_94.right (R ⧸ I i) := by
    intro i
    obtain ⟨hnt, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
    have : IsPrincipalIdealRing (R ⧸ I i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    exact PIRUniform.concl_factor Q ht hdom
      (PIRUniform.rightUniform_factor _ hcs i (PIRUniform.idem_trivial Q ht hdom))
  refine ⟨?_, ?_, ?_⟩
  · exact (RingProperty.right_iff_left_op R).mpr
      (PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_87 _ E' fun i =>
        (RingProperty.right_iff_left_op _).mp (hfactor i).1)
  · exact (RingProperty.right_iff_left_op R).mpr
      (PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_67 _ E' fun i =>
        (RingProperty.right_iff_left_op _).mp (hfactor i).2.1)
  · exact (RingProperty.right_iff_left_op R).mpr
      (PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_94 _ E' fun i =>
        (RingProperty.right_iff_left_op _).mp (hfactor i).2.2)

/-- Mirror of **T_100924** (`0:33 ∧ 3:66 ∧ 2:110 ⟹ 2:87 ∧ 2:67 ∧ 2:94`), applied to `Rᵐᵒᵖ`. -/
theorem T_100924_left :
    P_33 R ∧ P_66.right R ∧ P_110.left R → P_87.left R ∧ P_67.left R ∧ P_94.left R := by
  rintro ⟨h33, h66, h110⟩
  obtain ⟨h87, h67, h94⟩ := T_100924 (R := Rᵐᵒᵖ)
    ⟨(P_33.symmetric_iff R).mp h33, h66, (RingProperty.left_iff_right_op R).mp h110⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr h87, (RingProperty.left_iff_right_op R).mpr h67,
    (RingProperty.left_iff_right_op R).mpr h94⟩

end DartLean
