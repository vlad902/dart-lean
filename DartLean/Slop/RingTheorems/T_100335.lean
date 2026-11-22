module

public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingTheorems.T_125

@[expose] public section

universe u

namespace DartLean

/-! # `T_100335` — a semilocal PI ring with nil radical is (strongly) π-regular

**Citation** (`T_100335/CITE.yaml`): U. A. First, *Semi-invariant subrings*, J. Algebra **381**
(2013) 209–232, **Remark 2.8** (citing the appendix of Rowen's *Polynomial Identities in Ring
Theory*): a semilocal PI ring with nil Jacobson radical is π-regular.

**Proof.**  The radical `J` is a nil left ideal of a PI ring, so `J ⊆` the prime radical
(`PISemiprimeNil.mem_primeRadical_of_mul_left_closed`, Amitsur/Levitzki), i.e. `J ⊆ P` for every
prime ideal `P`.  Then `R ⧸ P` is an image of the Artinian ring `R ⧸ J`, hence Artinian, hence
strongly π-regular; J. W. Fisher and R. L. Snider, *On the von Neumann regularity of rings with
regular prime factor rings*, Pacific J. Math. **54** (1974) 135–144, Theorem 2.1
(`FisherSnider.P_45_of_forall_isPrimeIdeal`) lifts this to `R`.

**Strengthening.**  The Lean statement concludes strong π-regularity (`PROP_000045`,
`T_100335_P_45`), which is also what First's (stronger) "π-regular" gives; the DaRT row keeps the
entry's `PROP_000046` because `P_45` follows from it and `T_100340`. -/

variable {R : Type u} [Ring R]

/-- **T_100335, strong form**: a PI (`PROP_000051`), semilocal (`PROP_000024`) ring with nil Jacobson
radical (`PROP_000022`) is strongly π-regular (`PROP_000045`). -/
theorem T_100335_P_45 (hPI : P_51 R) (h24 : P_24 R) (h22 : P_22 R) : P_45 R := by
  have hJ : ∀ a ∈ (Ring.jacobson R : Set R), a ∈ primeRadical R :=
    PISemiprimeNil.mem_primeRadical_of_mul_left_closed hPI
      (fun a ha x => (Ring.jacobson R).mul_mem_left x ha) h22
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
  let f : R ⧸ Ring.jacobson R →+* P.ringCon.Quotient :=
    Ideal.Quotient.lift _ P.ringCon.mk' fun a ha =>
      (MarkovMaxPI.mk'_eq_zero_iff P a).mpr (mem_primeRadical.mp (hJ a ha) P hP)
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := P.ringCon.mk'_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have := hf.isArtinianRing
  exact (MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing (A := P.ringCon.Quotient)).2

/-- **T_100335**: a PI (`PROP_000051`), semilocal (`PROP_000024`) ring with nil Jacobson radical
(`PROP_000022`) is π-regular (`PROP_000046`). -/
@[dart_ring_theorem]
theorem T_100335 :
    P_51 R ∧ P_24 R ∧ P_22 R → P_46 R :=
  fun ⟨hPI, h24, h22⟩ => T_125 (T_100335_P_45 hPI h24 h22)

end DartLean
