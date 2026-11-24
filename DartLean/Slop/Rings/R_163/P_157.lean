module

public import DartLean.Slop.Rings.R_163.UGPSandwich
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The unique generator property for the Camillo–Nielsen ring. -/

namespace DartLean.R163UGP


lemma associated_in_retained {S : Finset Let163} (hS : ClosedAlphabet S)
    (a b z t : positiveIdeal hS)
    (hab : (a.val : retainedAlphabetRing hS) = (1 + z.val) * b.val)
    (hba : (b.val : retainedAlphabetRing hS) = (1 + t.val) * a.val) :
    ∃ u : retainedAlphabetRing hS, IsUnit u ∧ a.val = u * b.val := by
  classical
  let T := junctionMatrix S
  obtain ⟨hTp, hTdegree⟩ := junctionMatrix_support S
  have hT0 (j : Final S) (i : Initial S) : (T j i).coeff 1 = 0 := by
    by_contra h
    have he := hTdegree j i 1 (Finsupp.mem_support_iff.mpr h)
    contradiction
  let A := positiveEncode hS a
  let B := positiveEncode hS b
  let Z := positiveEncode hS z
  let W := positiveEncode hS t
  have ha : (1 + Z * T) * B = A := by
    rw [Matrix.add_mul, Matrix.one_mul]
    change positiveEncode hS b + _ = positiveEncode hS a
    rw [show Z * T * B = positiveEncode hS (z * b) from (positiveEncode_mul hS z b).symm,
      ← map_add]
    exact congrArg (positiveEncode hS) (Subtype.ext (by simpa [add_mul] using hab.symm))
  have hb : (1 + W * T) * A = B := by
    rw [Matrix.add_mul, Matrix.one_mul]
    change positiveEncode hS a + _ = positiveEncode hS b
    rw [show W * T * A = positiveEncode hS (t * a) from (positiveEncode_mul hS t a).symm,
      ← map_add]
    exact congrArg (positiveEncode hS) (Subtype.ext (by simpa [add_mul] using hba.symm))
  have hr := tupleMap_range_eq T A B Z W ha hb
  obtain ⟨U, hu, hU⟩ := linear_tuple_change T A B hTdegree hr
  obtain ⟨Y, hy, hY⟩ := exists_multiplier_of_tuple_change T A B U hu hU
  exact (positiveSandwich hS).unit_mul_of_multiplier hTp hT0 a b hy hY

lemma associated_positive (a b z t : R_163) (ha : eps163 a = 0) (hb : eps163 b = 0)
    (hz : eps163 z = 0) (ht : eps163 t = 0) (hab : a = (1 + z) * b) (hba : b = (1 + t) * a) :
    ∃ u : R_163, IsUnit u ∧ a = u * b := by
  obtain ⟨S, hS, h⟩ := exists_closed_alphabet ![a, b, z, t]
  let A : positiveIdeal hS := ⟨⟨a, h 0⟩, ha⟩
  let B : positiveIdeal hS := ⟨⟨b, h 1⟩, hb⟩
  let Z : positiveIdeal hS := ⟨⟨z, h 2⟩, hz⟩
  let W : positiveIdeal hS := ⟨⟨t, h 3⟩, ht⟩
  obtain ⟨u, hu, he⟩ := associated_in_retained hS A B Z W (Subtype.ext hab) (Subtype.ext hba)
  exact ⟨u.val, hu.map (retainedAlphabetRing hS).subtype,
    congrArg (retainedAlphabetRing hS).subtype he⟩

end DartLean.R163UGP

namespace DartLean

@[dart_ring_property]
theorem P_157_left_R_163 : P_157.left R_163 :=
  R163UGP.left_ugp_of_positive R163UGP.associated_positive

@[dart_ring_property]
theorem P_157_right_R_163 : P_157.right R_163 :=
  R163UGP.right_ugp_of_left P_157_left_R_163

end DartLean
