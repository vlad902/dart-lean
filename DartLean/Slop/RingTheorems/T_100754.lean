module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Excellence.J2NoetherianHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100754` — an arithmetical J-2 ring is Noetherian

**Proof** (`J2Noetherian.isNoetherianRing_of_isJ2_of_distrib`).  Let `R` be commutative with
distributive ideal lattice (`P_159`) and J-2.
1. Every `R_P` is a chain ring (Jensen; `Arithmetical.total_of_isLocalRing`) and J-2, hence
   Noetherian (T_100730, `JTwoValuation.isNoetherianRing_of_isJ2`).
2. `S = R_red` is Noetherian.  In an arithmetical ring the primes below a prime form a chain, so
   no prime contains two minimal primes.  IDEM at a minimal prime `P` of the reduced J-2 ring `S`
   gives `f_P ∉ P` with `D(f_P) ⊆ V(P)`; for distinct minimal primes `f_P f_{P'} = 0`.  An
   infinite family is refuted by the t-trick (`S[t] ⧸ (aₙ(aₙ t - 1))` has the nonzero orthogonal
   idempotents `aₙ t`, against T_100520).  So `S` has finitely many minimal primes, and `S` embeds in
   `∏ S/P`, a finite product of J-2 Prüfer domains, which are Dedekind
   (`NotJ2.isDedekindDomain_of_isJ2_of_valuationRing`).
3. Hence every prime is the radical of a finitely generated ideal, and J-2 ∧ locally Noetherian
   ⟹ Noetherian (`J2Noetherian.isNoetherianRing_of_isJ2_of_locally`: a Cohen prime `Q`,
   `F ⊆ Q` finitely generated with `Q ⊆ √F` and `F R_Q = Q R_Q`, the J-2 point `Q` of `R ⧸ F`,
   and Nakayama at the maximal ideals containing the separating element).

The statement is exactly the entry; the distributive (L)/(R) forms follow in DaRT's base.

**Citation.**  None: C. U. Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. 17 (1966)
115–123 gives step 1's "locally a chain ring" (already formalized here), but a search of Stacks'
J-2 sections, Matsumura and DaRT's publications found no statement for J-2 rings without a
Noetherian hypothesis (the literal `P_134`); the rest is this project's. -/

/-- **`T_100754`**: "ring is arithmetical AND ring is J-2 ===> ring is Noetherian on the left and
right". -/
@[dart_ring_theorem]
theorem T_100754 {R : Type u} [Ring R] (h : P_159 R ∧ P_134 R) :
    P_64.left R ∧ P_64.right R := by
  obtain ⟨⟨hc, hd⟩, ⟨_, hJ⟩⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN : IsNoetherianRing R := J2Noetherian.isNoetherianRing_of_isJ2_of_distrib hJ hd
  exact ⟨hN, (RingProperty.left_iff_right_of_isMulCommutative hc').mp hN⟩

end DartLean
