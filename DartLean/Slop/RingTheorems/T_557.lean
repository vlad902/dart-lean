module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Socle.SemiArtinian
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

universe u

namespace DartLean

open MulOpposite

variable {R : Type u} [Ring R]

/-- DART `LOG_000557`: *"ring is commutative AND ring is semi-Artinian on the right `===>` ring is
max ring on the right."*

**Sides.** `P_177` (semi-Artinian) and `P_148` (max ring) are plain `RingProperty`s; both occurrences
here carry DART side code `3` ("on the right"), which is this repo's `.right` directly (`.right :=
toPred Rᵐᵒᵖ`; see the corrected note in `T_417`'s docstring) — the rule is *not* mixed-sided.  `P_1`
(commutative) is symmetric, and in fact makes the two sides coincide anyway
(`RingProperty.left_iff_right_of_isMulCommutative`), so `T_557` below just converts the left-handed
core `T_557_mirror` across that equivalence.

**Citation.** DART's chain is `LOG_000557 → CITE_000567` (location "Theorem 3.1 p 360")
`→ PUB_000316` = **C. Năstăsescu and N. Popescu, *Anneaux semi-artiniens*, Bull. Soc. Math.
France **96** (1968), 357–368**, Théorème 3.1, p. 360.  (The same statement is the "if" half of
Hamsher's theorem — R. Hamsher, *Commutative rings over which every module has a maximal
submodule*, Proc. AMS **18** (1967), 1133–1137.)

The proof is:

1. `J(R)` is left T-nilpotent (`T_555` gives the reverse-order form; commutativity makes the two
   orders agree — `isLeftTNilpotent_jacobson_of_semiArtinian_of_comm`);
2. hence `J • M ≠ M` for every nonzero `M` — Nakayama for a left T-nilpotent ideal,
   `smul_top_ne_top_of_isLeftTNilpotent` (Lam, *FCNR* (23.16), p. 342);
3. `R ⧸ J(R)` is von Neumann regular (`T_556`), so `R` acts von-Neumann-regularly on `M ⧸ J•M`;
4. a nonzero module with a commutative von Neumann regular action has a maximal submodule
   (`exists_isCoatom_of_isVonNeumannRegularOn`, in `DartLean/Slop/Regular/VonNeumannRegular.lean`);
5. that coatom pulls back along `M ↠ M ⧸ J•M` (`exists_isCoatom_of_quotient`).

The zero ring is vacuously semi-Artinian and vacuously a max ring, since it has no nontrivial
modules.
Commutativity *is* used (in steps 1, 3 and 4), and DART's `P_1` hypothesis is **genuinely
load-bearing**, not just an artifact of this proof, as Năstăsescu–Popescu note.  Their
*condition (H) à gauche* (p. 357) is exactly the left max-ring condition; Remarque 1 (p. 361,
right after the cited Théorème 3.1) flags the left semi-Artinian case as an open question rather
than part of the theorem, and the Remarque after Proposition 5.3 (p. 366) settles it negatively —
a right perfect, not left perfect ring is left semi-Artinian and fails (H), since (H) would force
`J` left T-nilpotent (Renault) and `A ⧸ J` is already semisimple.  DART's own table carries that
counterexample as `RING_000044` (Bass's right-not-left perfect ring): semi-Artinian on the left,
not a max ring on the left, not commutative. -/
theorem T_557_mirror : P_1 R ∧ P_177.left R → P_148.left R := by
  dsimp [P_1, P_177, P_148, RingProperty.left]
  rintro ⟨hcomm', hsa⟩
  have hcomm : ∀ a b : R, a * b = b * a := hcomm'.is_comm.comm
  intro M _ _ hnt
  have hT := isLeftTNilpotent_jacobson_of_semiArtinian_of_comm hcomm hsa
  have hne : (Ring.jacobson R) • (⊤ : Submodule R M) ≠ ⊤ :=
    smul_top_ne_top_of_isLeftTNilpotent hT
  set K : Submodule R M := (Ring.jacobson R) • (⊤ : Submodule R M) with hK
  have hntq : Nontrivial (M ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hne
  have hreg : IsVonNeumannRegularOn R (M ⧸ K) := by
    intro a
    obtain ⟨b, hb⟩ := exists_sub_mul_mem_jacobson_of_semiArtinian' hcomm hsa a
    refine ⟨b, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K z
    have hmem : ((a * b * a) - a) • y ∈ K := by
      have hj : ((a * b * a) - a) ∈ Ring.jacobson R := by
        have := (Ideal.neg_mem_iff _).mpr hb
        simpa [neg_sub] using this
      exact Submodule.smul_mem_smul hj Submodule.mem_top
    have heq : (Submodule.Quotient.mk ((a * b * a) • y) : M ⧸ K)
        = (Submodule.Quotient.mk (a • y) : M ⧸ K) :=
      (Submodule.Quotient.eq K).mpr (by rwa [← sub_smul])
    simpa using heq
  exact exists_isCoatom_of_quotient (K := K)
    (exists_isCoatom_of_isVonNeumannRegularOn (M := M ⧸ K) hcomm hreg)

/-- DART `LOG_000557` transcribed literally (side code `3` on both properties). -/
@[dart_ring_theorem]
theorem T_557 : P_1 R ∧ P_177.right R → P_148.right R := fun ⟨hcomm, hsa⟩ =>
  (RingProperty.left_iff_right_of_isMulCommutative hcomm).mp
    (T_557_mirror ⟨hcomm, (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hsa⟩)

end DartLean
