module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.CommutativeAlgebra.VamosUniform

@[expose] public section

universe u

namespace DartLean

/-! # `T_100321` — an FGC ring is connected iff it has uniform dimension `1`

**Citation** (`T_100321/CITE.yaml`): P. Vámos, *The decomposition of finitely generated modules
and fractionally self-injective rings*, J. London Math. Soc. (2) 16 (1977) 209–220, **Lemma 10**,
p. 216: *"For a finitary FGC ring `R` the following are equivalent: (i) `R` is indecomposable;
(ii) `R` has a unique minimal prime ideal; (iii) `dim R = 1`."*  `LOG_2.yaml` cites the remark
after Lemma 9, p. 215: *"an FGC ring with only finitely many minimal primes is finite-dimensional
by Lemma 9"*.

**Generalization.**  The entry restricts to *semilocal* FGC rings, because Vámos assumes
"finitary" and notes (p. 210) that semilocal FGC rings are finitary.  Both hypotheses are dropped
here: Vámos needs finitariness only to have finitely many minimal primes, which every FGC ring has
(Brandal–Wiegand; `IsFGCRing.finite_minimalPrimes`, formalized).  So the theorem is
`[FGC] directly irreducible ⟺ uniform dimension 1 (both sides)`, which implies the entry's row.
The companion `T_100321_2` (*FGC ⟹ finite uniform dimension, both sides*) is the cited remark,
again with no finitariness hypothesis.  `Nontrivial R` is DaRT's standing assumption and is needed
for `⟹`: the zero ring is FGC and (vacuously) directly irreducible with `udim = 0`. -/

variable {R : Type u} [Ring R]

/-- **T_100321, generalized** (DaRT `[P_168] P_38 ⟺ DIM_6 (both) = 1`): an FGC ring is directly
irreducible iff it has uniform dimension `1` on both sides.  The entry's semilocal hypothesis is
not needed. -/
@[dart_ring_theorem]
theorem T_100321 [Nontrivial R] :
    P_168 R ∧ P_38 R ↔ P_168 R ∧ (udim R R = 1 ∧ udim Rᵐᵒᵖ Rᵐᵒᵖ = 1) :=
  and_congr_right_iff.mpr fun h168 => by
  obtain ⟨hcomm, hfgc⟩ := h168
  let _ : CommRing R := IsMulCommutative.instCommRing
  constructor
  · intro h38
    exact VamosUniform.udim_both_of_P_105 hcomm
      (VamosUniform.P_105_left_of_isFGCRing hfgc fun e he => h38 e he fun x => mul_comm e x)
  · rintro ⟨h1, -⟩ e he -
    exact VamosUniform.isIdempotentElem_eq_zero_or_one_of_P_105 (T_100032.mpr h1) he

/-- **T_100321 as entered** (DaRT `[P_168 ∧ P_24] P_38 ⟺ DIM_6 (both) = 1`). -/
theorem T_100321_semilocal [Nontrivial R] (h168 : P_168 R) (_h24 : P_24 R) :
    P_38 R ↔ udim R R = 1 ∧ udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  (and_congr_right_iff.mp T_100321 h168)

/-- **Companion rule** (`T_100321/LOG_2.yaml`): *FGC ⟹ finite uniform dimension on both sides*
(Vámos, remark after Lemma 9, p. 215, without the finitariness hypothesis). -/
@[dart_ring_theorem]
theorem T_100321_2 : P_168 R → P_85.left R ∧ P_85.right R := by
  rintro ⟨hcomm, hfgc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h := VamosUniform.P_85_left_of_isFGCRing hfgc
  exact ⟨h, VamosUniform.P_85_right_of_left hcomm h⟩

end DartLean
