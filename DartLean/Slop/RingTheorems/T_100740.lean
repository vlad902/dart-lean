module

public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.RingTheorems.T_100737
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_61
public import DartLean.Slop.RingTheorems.T_609

@[expose] public section

universe u

namespace DartLean

/-! # `T_100740` — a right semihereditary right FPF ring is Ore on both sides

`T_100740/LOG.yaml`: "ring is finitely pseudo-Frobenius on the right AND ring is semihereditary on
the right ===> ring is Ore ring on the left and right".  The source assumes `R` semiprime, which is
implied: right semihereditary ⟹ right Rickart ⟹ right nonsingular (`T_59`, `T_61`), and a right
nonsingular right FPF ring is semiprime (`T_609`).

**Source** (`T_100740/CITE.yaml`; `CITE_2.yaml`: Faith–Page, *FPF Ring Theory*, LMS LN 88
(1984), Cor. 3.31.1A, `Q` left flat).  W. D. Burgess, *On nonsingular right FPF
rings*, Comm. Algebra 12 (14) (1984) 1729–1750, **Theorem 1.8 (i)**: for a semiprime right
semihereditary right FPF ring, `Q = Q^r_max(R)` is a right and left flat epimorphic extension;
with the remark after **Theorem 1.3** (pp. 1736–1737: the classical right quotient ring exists and
equals `Q` under "any condition assuring that `Q_r(R)` is left flat over `R`, for example right
semihereditary (see [FP; 3.31A])").

**Proof here** (`DartLean/Slop/FPF/FPFSameSideOre.lean`; no Faith–Page 3.16A).  The side "right FPF ⟹
left Ore" is `T_100737`.  Same side, left-handed (`B` left FPF, `Q = Qˡ_max(B)`):
* `FPFSameSideOre.exists_left_denoms` (Faith–Page 3.31A): `B + B q ⊆ Q` is projective
  (`FlatEpi.projective_span`, left semihereditary + flat epimorphism), so the syzygies of `(1, q)`
  are a direct summand of `B²` and the denominator ideal `{d | d q ∈ B}` is finitely generated;
  being dense, its generators `dᵢ` satisfy `∑ wᵢ dᵢ = 1` in the regular ring `Q`;
* `FPFSameSideOre.exists_common_left_denoms`: the same for finite families, from any `HasLeftDenoms`;
* `FPFSameSideOre.stalkOre_of_hasLeftDenoms` (the step of
  `P_94_left_of_hasLeftDenoms`): on each Pierce stalk these left denominators feed Goldie's
  regular-element lemma (`LocalGoldie.exists_left_inv`) on the *opposite* of the semisimple
  stalk, giving a left denominator of `c t⁻¹` that is a unit of the stalk;
* glue over the Pierce spectrum (`FPFSameSideOre.P_94_left_of_stalkOre`).
-/

variable {R : Type u} [Ring R]

/-- **T_100740**: right FPF ∧ right semihereditary ⟹ Ore on both sides. -/
@[dart_ring_theorem]
theorem T_100740 : P_79.{u}.right R ∧ P_71.right R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h71⟩ =>
    have h11 : P_11 R := (T_609.mp ⟨h79, T_61 (R := Rᵐᵒᵖ) (T_59 (R := Rᵐᵒᵖ) h71)⟩).2
    ⟨T_100737 ⟨h79, h11⟩, FPFSameSideOre.P_94_left_of_P_71_left (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79 h71⟩

/-- Mirror of **T_100740**: left FPF ∧ left semihereditary ⟹ Ore on both sides. -/
theorem T_100740_left : P_79.{u}.left R ∧ P_71.left R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h71⟩ =>
    have h11 : P_11 R := P_11_of_P_79_left_of_P_73_left h79 (T_61 (T_59 h71))
    ⟨FPFSameSideOre.P_94_left_of_P_71_left h11 h79 h71, T_100737_right ⟨h79, h11⟩⟩

end DartLean
