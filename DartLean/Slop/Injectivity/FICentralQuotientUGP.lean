module

public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.Regular.StableRange

@[expose] public section

namespace DartLean.FICentralQuotientUGP

/-! # FI-injectivity and central cyclic projections modulo the Jacobson radical

Two generators of the same principal right ideal have cyclic left-module projections.
If their residues are central idempotents, the relations between the generators show that
the two residues are equal. The multipliers relating the generators are then inverse on
that summand of the radical quotient, and adjoining the complementary idempotent gives a
unit that lifts to the ring.
-/

universe u

variable {R : Type u} [Ring R]

local notation "Q" => R ⧸ Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-- Two elements acting identically on the cyclic generator have the same action after the
projection and passage to the radical quotient. -/
private theorem map_mul_eq (hpi : P_95.left R) {b c x y : R} {K : Ideal R}
    (hK : Maximal (fun L : Ideal R => Disjoint (Ideal.span {b}) L) K)
    (hbc : b * c = b) (hcK : ∀ k ∈ K, k * c = 0) (hxy : b * x = b * y) :
    π c * π x = π c * π y := by
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  refine mem_jacobson_of_kills hpi hK ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [mul_assoc r, mul_sub, ← mul_assoc b, ← mul_assoc b, hbc, hxy, sub_self, mul_zero]
  · intro k hk
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hcK k hk, zero_mul, zero_mul, sub_self]

/-- FI-injectivity gives the right-sided unique generator property if cyclic projections can
be chosen with central residues in the Jacobson quotient. -/
theorem p157_right (hfi : P_108.left R)
    (hproj : ∀ b : R, ∃ (K : Ideal R) (c : R),
      Maximal (fun L : Ideal R => Disjoint (Ideal.span {b}) L) K ∧
      (∀ k ∈ K, k * c = 0) ∧ b * c = b ∧ IsIdempotentElem (π c) ∧
      ∀ x : Q, Commute (π c) x) :
    P_157.right R := by
  refine FIAbelianUGP.exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  obtain ⟨K, c, hK, hcK, hbc, hc, hcc⟩ := hproj b
  obtain ⟨L, d, hL, hdL, had, _, hdc⟩ := hproj a
  have hπ := T_160 hfi
  have hcvd : π c * π v * π d = π c * π v := by
    rw [mul_assoc, ← map_mul]
    exact map_mul_eq hπ hK hbc hcK (by rw [← mul_assoc, ← hv, had, hv])
  have hdwc : π d * π w * π c = π d * π w := by
    rw [mul_assoc, ← map_mul]
    exact map_mul_eq hπ hL had hdL (by rw [← mul_assoc, ← hw, hbc, hw])
  have hcvw : π c * π v * π w = π c := by
    rw [mul_assoc, ← map_mul]
    simpa only [map_one, mul_one] using
      map_mul_eq hπ hK hbc hcK (x := v * w) (y := 1) (by rw [← mul_assoc, ← hv, ← hw, mul_one])
  have hdwv : π d * π w * π v = π d := by
    rw [mul_assoc, ← map_mul]
    simpa only [map_one, mul_one] using
      map_mul_eq hπ hL had hdL (x := w * v) (y := 1) (by rw [← mul_assoc, ← hw, ← hv, mul_one])
  have hcd : π c = π d := by
    have h₁ : π d * π c = π c := by
      calc π d * π c = π d * (π c * π v * π w) := by rw [hcvw]
        _ = π c * π v * π d * π w := by
          rw [← mul_assoc, (hdc _).eq]
        _ = π c := by rw [hcvd, hcvw]
    have h₂ : π c * π d = π d := by
      calc π c * π d = π c * (π d * π w * π v) := by rw [hdwv]
        _ = π d * π w * π c * π v := by
          rw [← mul_assoc, (hcc _).eq]
        _ = π d := by rw [hdwc, hdwv]
    rw [(hdc _).eq, h₂] at h₁
    exact h₁.symm
  have hprod (x y : Q) (hxy : π c * x * y = π c) :
      (π c * x + (1 - π c)) * (π c * y + (1 - π c)) = 1 := by
    have hm (z : Q) : π c * z * π c = π c * z := by
      rw [mul_assoc, ← (hcc z).eq, ← mul_assoc, hc.eq]
    have hxy' : π c * x * (π c * y) = π c := by
      rw [← mul_assoc, hm, hxy]
    calc
      _ = π c * x * (π c * y) + (π c * x - π c * x * π c) +
          (π c * y - π c * (π c * y)) + (1 - π c - π c + π c * π c) := by
            noncomm_ring
      _ = 1 := by rw [hxy', hm, ← mul_assoc (π c) (π c), hc.eq]; abel
  let u := c * v + (1 - c)
  have hu : IsUnit (π u) := by
    have hdwv' : π c * π w * π v = π c := by simpa only [hcd] using hdwv
    refine ⟨⟨π u, π c * π w + (1 - π c), ?_, ?_⟩, rfl⟩
    · simpa only [u, map_add, map_mul, map_sub, map_one] using hprod (π v) (π w) hcvw
    · simpa only [u, map_add, map_mul, map_sub, map_one] using hprod (π w) (π v) hdwv'
  refine ⟨u, isUnit_of_isUnit_quotient_jacobson R hu, ?_⟩
  simpa only [u, mul_add, mul_sub, mul_one, ← mul_assoc, hbc, sub_self, add_zero] using hv

/-- If the radical quotient is Abelian, the FI multipliers already have central idempotent
residues. -/
theorem p157_right_of_abelian_quotient (hfi : P_108.left R) (hab : IsAbelianRing Q) :
    P_157.right R := by
  refine p157_right hfi fun b => ?_
  obtain ⟨K, c, hK, hcK, hbc⟩ := FIAbelianUGP.exists_setup hfi b
  have hc : IsIdempotentElem (π c) := by
    have h := map_mul_eq (T_160 hfi) hK hbc hcK (x := c) (y := 1) (hbc.trans (mul_one b).symm)
    change π c * π c = π c
    simpa only [map_one, mul_one] using h
  exact ⟨K, c, hK, hcK, hbc, hc, fun x => hab _ hc x⟩

/-- Actual idempotents have central residues when all square-zero elements lie in the radical. -/
theorem commute_map_of_sq_zero (hsq : ∀ x : R, x * x = 0 → x ∈ Ring.jacobson R)
    {e : R} (he : IsIdempotentElem e) (x : Q) : Commute (π e) x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h₁ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have h₂ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hx : e * r * (1 - e) ∈ Ring.jacobson R := by
    apply hsq
    rw [mul_assoc (e * r), ← mul_assoc (1 - e), ← mul_assoc (1 - e), h₁, zero_mul,
      zero_mul, mul_zero]
  have hy : (1 - e) * r * e ∈ Ring.jacobson R := by
    apply hsq
    rw [mul_assoc ((1 - e) * r), ← mul_assoc e, ← mul_assoc e, h₂, zero_mul,
      zero_mul, mul_zero]
  change π e * π r = π r * π e
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq,
    show e * r - r * e = e * r * (1 - e) - (1 - e) * r * e by noncomm_ring]
  exact sub_mem hx hy

end DartLean.FICentralQuotientUGP
