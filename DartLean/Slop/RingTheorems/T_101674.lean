module

public import DartLean.Slop.RingTheorems.T_101673
public import DartLean.Slop.FPF.FPFPiRegular
public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.RingTheorems.T_100101
public import DartLean.Slop.RingTheorems.T_100165
public import DartLean.Slop.RingTheorems.T_150

@[expose] public section

namespace DartLean

/-! # Strong π-regularity of left FI-injective PI rings with nilpotent radical

Kaplansky's theorem makes every primitive PI factor simple Artinian, and the same multilinear
identity bounds the lengths of those factors uniformly. A nilpotent element therefore has a
uniform power in every maximal left ideal. Nilpotence of the radical yields a uniform bound
in the ring, and the FI projection onto a finite torsion orbit gives strong π-regularity.
The semiprime PI theorem for max rings then applies to the Jacobson quotient, and
T-nilpotence lifts the max condition to the ring on both sides. No published source was found
for the combined rule. The primitive-factor step is Kaplansky's *Rings with a polynomial
identity*, Theorem 1.
-/

open P51

variable {R : Type*} [Ring R]

private theorem exists_pow_mem_jacobson_of_pi (hpi : P_51 R) :
    ∃ d : ℕ, ∀ x : R, IsNilpotent x → x ^ d ∈ Ring.jacobson R := by
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear hpi
  refine ⟨d ^ 2, fun x hx => ?_⟩
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  let I := Module.annihilator R (R ⧸ M)
  let π := Ideal.Quotient.mk I
  let _ : IsSimpleRing (R ⧸ I) := (PISemiprimeNil.P_4_quotient_annihilator hpi hM).1
  have hs : P_51 (R ⧸ I) := P_51_of_surjective π Ideal.Quotient.mk_surjective hpi
  have hlen := FPFPiRegularNil.length_le_of_isSimpleRing hs hf h1
    (fun r => by
      choose s hs' using fun i => Ideal.Quotient.mk_surjective (r i)
      have hr : r = fun i => π (s i) := funext fun i => (hs' i).symm
      rw [hr, ← evalPI_map π, hid, map_zero])
  have hpow : π x ^ (d ^ 2) = 0 := FPFBoundedIndex.pow_eq_zero_of_length_le hlen (hx.map π)
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hpow
  have hz := Module.mem_annihilator.mp hpow (Submodule.Quotient.mk 1)
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hz

/-- Left FI-injective PI rings with nilpotent radical are strongly π-regular and max on both sides. -/
@[dart_ring_theorem]
theorem T_101674 :
    P_108.left R ∧ P_51 R ∧ P_21 R → P_45 R ∧ P_148.left R ∧ P_148.right R := by
  rintro ⟨hfi, hpi, hJ⟩
  obtain ⟨d, hd⟩ := exists_pow_mem_jacobson_of_pi hpi
  have h45 := FIOrbit.p45_of_pow_mem_jacobson hfi hJ hd
  have hqpi := FPFPiRegularNil.P_51_quotient hpi
  have hq46 := FPFPiRegularNil.P_46_quotient (T_125 h45)
  have hqmax := (T_100101.mpr ⟨hqpi, MarkovMaxPI.P_11_quotient_jacobson, hq46⟩).2.2
  have hqleft := (T_100165.mp ⟨hqpi, hqmax⟩).2
  have hleft := MarkovMaxPI.P_148_left_of_quotient_jacobson hqleft (T_150 hJ).1
  exact ⟨h45, hleft, (T_100165.mpr ⟨hpi, hleft⟩).2⟩

/-- Right-handed form of the FI-injective PI rule. -/
theorem T_101674_mirror :
    P_108.right R ∧ P_51 R ∧ P_21 R → P_45 R ∧ P_148.left R ∧ P_148.right R := by
  rintro ⟨hfi, hpi, hJ⟩
  obtain ⟨h45, hr, hl⟩ := T_101674 (R := Rᵐᵒᵖ) ⟨hfi, P_51.symmetric hpi, P_21.symmetric hJ⟩
  exact ⟨(P_45.symmetric_iff R).mpr h45, P_148.well_defined (RingEquiv.opOp R).symm hl, hr⟩

end DartLean
