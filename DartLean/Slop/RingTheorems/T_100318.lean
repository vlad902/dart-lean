module

public import DartLean.Slop.Regular.EndUnitRegular
public import DartLean.Slop.Socle.SemiArtinianComparability
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.RingProperties.P_13.Def
public import DartLean.RingProperties.P_41.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100318` — fully prime right semi-Artinian right V-rings: unit regular ⟺ Dedekind finite

**Citation** (`T_100318/CITE.yaml`): A. A. Tuganbaev, *Rings whose nonzero modules have maximal
submodules*, J. Math. Sci. **109** (2002), no. 3, 1589–1640, **Remark 2.31**, which is G.
Baccella, *Semiartinian V-rings and semiartinian von Neumann regular rings*, J. Algebra **173**
(1995) 587–612, **Theorem 3.8** (for "strongly primitive" right SV-rings: every `L_α`, `α < ξ`,
of the Loewy chain prime — implied by fully prime).  Baccella's Example 3.1 shows the fully prime
hypothesis cannot simply be dropped.

**Statement vs. the entry.**  Same row.  `⟹` (unit regular ⟹ Dedekind finite) holds in every
ring.  `⟸` (`T_100318_unitRegular`) goes through the generalization
`T_100318_unitRegular_of_fullyPrime`, which drops the V-ring hypothesis: fully prime already makes
every factor ring semiprime, and with semi-Artinian that forces regularity.  The proof is a short
elementwise route (`SemiArtinianComparability.lean`): such a ring satisfies Goodearl's
comparability axiom (Loewy induction, peeling minimal left ideals off the socle of each prime
factor `R ⧸ I`), and comparability + Dedekind finite gives unit regular directly. -/

variable {R : Type u} [Ring R]

/-- Hard direction of **T_100318**, without the V-ring hypothesis: a fully prime right semi-Artinian
Dedekind-finite ring is unit regular. -/
theorem T_100318_unitRegular_of_fullyPrime (hsa : P_177.right R) (hfp : P_17 R) (hdf : P_41 R) :
    P_13 R := by
  have hfp' : P_17 Rᵐᵒᵖ := P_17.symmetric hfp
  have _ : IsDedekindFiniteMonoid Rᵐᵒᵖ := P_41.symmetric hdf
  refine (SymmetricRingProperty.symmetric_iff R P_13).mpr ?_
  refine SemiArtinianComparability.unitRegular_of_fullyPrime hsa ?_
  intro I hI hItop a b hab
  have hJ : I.toTwoSided ≠ ⊤ := by
    intro h
    apply hItop
    rw [← Ideal.asIdeal_toTwoSided I, h]
    exact (Ideal.eq_top_iff_one _).mpr (by simp)
  have := (prime_quotient_iff I.toTwoSided).mp
    (by simpa only [Ideal.asIdeal_toTwoSided] using hfp' I.toTwoSided hJ) a b
    (fun r => Ideal.mem_toTwoSided.mpr (hab r))
  simpa only [Ideal.mem_toTwoSided] using this

/-- Hard direction of **T_100318** (Baccella, Thm 3.8). -/
theorem T_100318_unitRegular (hsa : P_177.right R) (_hV : P_75.right R) (hfp : P_17 R)
    (hdf : P_41 R) : P_13 R :=
  T_100318_unitRegular_of_fullyPrime hsa hfp hdf

/-- **T_100318** (DaRT side codes `3 ∧ 3 ∧ 0`: `0 ⟺ 0`): for a fully prime (`PROP_000017`) right
semi-Artinian (`PROP_000177`) right V-ring (`PROP_000075`), unit regular (`PROP_000013`) ⟺
Dedekind finite (`PROP_000041`). -/
theorem T_100318_iff :
    P_177.right R ∧ P_75.right R ∧ P_17 R ∧ P_13 R ↔ P_177.right R ∧ P_75.right R ∧ P_17 R ∧ P_41 R :=
  and_congr_right_iff.mpr fun hsa => and_congr_right_iff.mpr fun hV => and_congr_right_iff.mpr fun hfp => ⟨fun h => EndUnitRegular.isDedekindFiniteMonoid_of_P_13 h,
    T_100318_unitRegular hsa hV hfp⟩

/-- **T_100318, generalized** (the LOG row; DaRT side codes `3 ∧ 0`: `0 ⟺ 0`): the right V-ring
hypothesis is not needed — for a fully prime right semi-Artinian ring, unit regular ⟺ Dedekind
finite (fully prime makes every factor ring semiprime, which with right semi-Artinian forces
regularity). -/
@[dart_ring_theorem]
theorem T_100318 :
    P_177.right R ∧ P_17 R ∧ P_13 R ↔ P_177.right R ∧ P_17 R ∧ P_41 R :=
  and_congr_right_iff.mpr fun hsa => and_congr_right_iff.mpr fun hfp => ⟨fun h => EndUnitRegular.isDedekindFiniteMonoid_of_P_13 h,
    T_100318_unitRegular_of_fullyPrime hsa hfp⟩

end DartLean
