module

public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal
public import DartLean.Slop.Matrix.JacobsonMatrixUnits
public import DartLean.Slop.RingTheorems.T_101

@[expose] public section

universe u

namespace DartLean

/-! # `T_100345` — exchange PI rings are clean (and have stable range one)

**Citations.**  `LOG.yaml` (`CITE.yaml`): H. Chen, *Exchange rings with Artinian primitive
factors*, Algebr. Represent. Theory **2** (1999) 201–207, Theorem 1 (an exchange ring with Artinian
primitive factors is clean; PI rings have Artinian primitive factors by Kaplansky's theorem), as
restated in W. K. Nicholson and Y. Zhou, *Clean rings: a survey* (2005), §1.  `LOG_2.yaml`
(`CITE_2.yaml`): H.-P. Yu, *Stable range one for exchange rings*, J. Pure Appl. Algebra **98**
(1995) 105–109, Corollary 2 (via Theorem 1).

**Proof.**  Chen's maximal-bad-ideal reduction (`ChenExchange.isClean_of_quotients`,
`ChenExchange.isStableRange1_of_quotients`) reduces to a nontrivial indecomposable quotient `S` with
`J(S) = 0`.  The sources then invoke Yu's Lemma 3.7 = Menal's Lemma 1 = Jacobson's *Structure of
Rings* Ch. X Thm 3 (via primitive factors of bounded index).  Here that step is done directly
(`JacobsonMU.isSemisimpleRing_of_bound`): a monic polynomial identity bounds the size of systems of
matrix units (`JacobsonMU.exists_bound`), a system of maximal size is full (`u = 1`, by
indecomposability) with a division-ring corner, so `S` is semisimple, hence clean and of stable
range one.  No primitive ideals or Kaplansky's theorem are needed.

**Statement vs. entry.**  Same as the entry (`LOG.yaml`); `LOG_2.yaml` is the companion rule. -/

variable {R : Type u} [Ring R]

/-- A nontrivial indecomposable semiprimitive exchange ring that is a quotient of a PI ring is
semisimple. -/
theorem isSemisimpleRing_quotient_of_P_47_of_P_51 (h47 : P_47 R) (h51 : P_51 R)
    (Q : TwoSidedIdeal R) (hnt : Nontrivial (R ⧸ Q.asIdeal))
    (hJ : Ring.jacobson (R ⧸ Q.asIdeal) = ⊥)
    (hind : ∀ e : R ⧸ Q.asIdeal, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) :
    IsSemisimpleRing (R ⧸ Q.asIdeal) :=
  JacobsonMU.isSemisimpleRing_of_bound
    (ChenExchange.exists_idem_of_jacobson_eq_bot
      (IsExchange.surjective h47 _ Ideal.Quotient.mk_surjective) hJ)
    hind (JacobsonMU.exists_bound h51 _ Ideal.Quotient.mk_surjective)

/-- **T_100345** (`LOG.yaml`): an exchange (`PROP_000047`) PI (`PROP_000051`) ring is clean
(`PROP_000052`).  H. Chen, Algebr. Represent. Theory 2 (1999), Theorem 1 + Kaplansky. -/
@[dart_ring_theorem]
theorem T_100345 :
    P_47 R ∧ P_51 R → P_52 R :=
  fun ⟨h47, h51⟩ => ChenExchange.isClean_of_quotients h47 fun Q hnt hJ hind =>
    haveI := isSemisimpleRing_quotient_of_P_47_of_P_51 h47 h51 Q hnt hJ hind
    T_101.isClean_of_isSemisimpleRing _

/-- **T_100345, companion row** (`LOG_2.yaml`): an exchange PI ring has stable range one
(`PROP_000027`).  H.-P. Yu, J. Pure Appl. Algebra 98 (1995), Corollary 2. -/
@[dart_ring_theorem]
theorem T_100345_2 : P_47 R ∧ P_51 R → P_27 R := fun ⟨h47, h51⟩ =>
  ChenExchange.isStableRange1_of_quotients fun Q hnt hJ hind =>
    haveI := isSemisimpleRing_quotient_of_P_47_of_P_51 h47 h51 Q hnt hJ hind
    isStableRange1_of_isSemisimpleRing _

end DartLean
