module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingTheorems.T_101124

/-! # Fully prime NI rings are strongly connected

For complementary idempotents, every product `e * r * (1 - e)` is square-zero.
In an NI ring these products lie in the two-sided ideal of nilpotent elements.
When the ring is fully prime, that proper ideal is prime, so either `e` or `1 - e`
is nilpotent and therefore zero.
-/

@[expose] public section

namespace DartLean

/-- All idempotents in a fully prime NI ring are zero or one. -/
@[dart_ring_theorem]
theorem T_101840 {R : Type*} [Ring R] : P_17 R ∧ P_33 R → P_37 R := by
  rintro ⟨hp, hNI⟩ e he
  by_cases h10 : (1 : R) = 0
  · exact Or.inl (by rw [← mul_one e, h10, mul_zero])
  let N := nilIdeal hNI
  have hNmem (x : R) : x ∈ N ↔ IsNilpotent x := by simp [N, nilIdeal]
  have hN : N ≠ ⊤ := by
    intro ht
    have hnil : IsNilpotent (1 : R) :=
      (hNmem 1).mp (ht ▸ TwoSidedIdeal.mem_top _)
    obtain ⟨n, hn⟩ := hnil
    exact h10 (by simpa only [one_pow] using hn)
  have hz : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hmem (r : R) : e * r * (1 - e) ∈ N := by
    rw [hNmem]
    refine ⟨2, ?_⟩
    rw [pow_two, show e * r * (1 - e) * (e * r * (1 - e)) =
      e * r * ((1 - e) * e) * r * (1 - e) by noncomm_ring,
      hz, mul_zero, zero_mul, zero_mul]
  rcases (prime_quotient_iff N).mp (hp N hN) e (1 - e) hmem with hn | hn
  · exact Or.inl (he.eq_zero_of_isNilpotent ((hNmem _).mp hn))
  · exact Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent ((hNmem _).mp hn))).symm

end DartLean
