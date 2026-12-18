module

public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingTheorems.T_101374

@[expose] public section

universe u

namespace DartLean

/-! # `T_102232` — semilocal ∧ nil radical ∧ ACC annihilator (L) ⟹ strongly π-regular

**Citation.**  L. H. Rowen, *Finitely presented modules over semiperfect rings*, Proc. Amer.
Math. Soc. **97** (1986) 1–7, **Proposition 13**: a semilocal ring whose Jacobson radical equals
the lower nilradical is `π_∞`-regular (in particular left π-regular, i.e. strongly π-regular).
The hypothesis `J ⊆` lower nilradical comes from I. N. Herstein and L. Small, *Nil rings
satisfying certain chain conditions*, Canad. J. Math. **16** (1964) 771–776, **Lemma 1**.

**Proof.**  `J` is a nil right ideal and `R` has ACC on left annihilators, so `J` lies in the prime
radical (`SemilocalNilAccSocle.mem_primeRadical_of_nil`, Herstein–Small Lemma 1).  Every prime
factor `R ⧸ P` is then an image of the Artinian ring `R ⧸ J`, hence Artinian and strongly
π-regular, and Fisher–Snider (*Pacific J. Math.* 54 (1974), Theorem 2.1;
`FisherSnider.P_45_of_forall_isPrimeIdeal`) lifts strong π-regularity to `R`.  This is Rowen's
route; the same argument with Amitsur–Levitzki in place of Herstein–Small is `T_100335`.

Neither hypothesis can be dropped: `ℤ₍ₚ₎` is local Noetherian but not strongly π-regular, and `ℤ`
is Noetherian with nil (zero) radical. -/

variable {R : Type u} [Ring R]

/-- **T_102232**: a semilocal (`PROP_000024`) ring with nil Jacobson radical (`PROP_000022`) and ACC
on left annihilators (`PROP_000089` on the left) is strongly π-regular (`PROP_000045`). -/
@[dart_ring_theorem]
theorem T_102232 : P_24 R ∧ P_22 R ∧ P_89.left R → P_45 R := by
  rintro ⟨h24, h22, h89⟩
  have hJ : ∀ a ∈ (Ring.jacobson R : Set R), a ∈ primeRadical R :=
    SemilocalNilAccSocle.mem_primeRadical_of_nil h89
      (fun a ha y => (Ring.jacobson R).mul_mem_right y ha) h22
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

end DartLean
