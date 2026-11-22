module

public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100147` — a uniserial ring with nil Jacobson radical is duo

**Citation** (`T_100147/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), remark after Theorem 12.4C' (crediting Osofsky–Smith),
p. 188: a right uniserial ring with nil Jacobson radical is right duo.

**Statement vs. entry.**  Same as the entry (side `3 ∧ 0 ⟹ 3`); the left-handed core
`P_84_left_of_P_76_left_of_P_22` gives the mirror as well.

Proof (left-handed): for `a, b`, the left ideals `Ra` and `R(ab)` are comparable.  If
`ab ∈ Ra` we are done.  Otherwise `a = s a b`.  The ring is local (`T_71`), so either `s` is a
unit, and then `ab = s⁻¹ a ∈ Ra`, or `s ∈ J(R)` is nilpotent, and then `a = sⁿ a bⁿ = 0`. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_100147`: a left uniserial ring with nil Jacobson radical is left duo. -/
theorem P_84_left_of_P_76_left_of_P_22 (h76 : P_76.left R) (h22 : P_22 R) : P_84.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro I
    exact ⟨fun b ha => by rw [Subsingleton.elim (_ * b) 0]; exact I.zero_mem⟩
  have hloc : IsLocalRing R := ((T_71 (R := R)).mp h76).1
  -- the key fact: `a * b ∈ R a`
  have key : ∀ a b : R, a * b ∈ Ideal.span {a} := by
    intro a b
    rcases h76 (Ideal.span {a}) (Ideal.span {a * b}) with hle | hle
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self a))
      by_cases hu : IsUnit s
      · obtain ⟨u, rfl⟩ := hu
        refine Ideal.mem_span_singleton'.mpr ⟨(u⁻¹ : Rˣ), ?_⟩
        conv_lhs => rw [← hs]
        rw [← mul_assoc, Units.inv_mul, one_mul]
      · obtain ⟨n, hn⟩ := h22 s (IsLocalRing.mem_jacobson_of_not_isUnit hu)
        have hpow : ∀ k : ℕ, a = s ^ k * a * b ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            calc a = s * (a * b) := hs.symm
              _ = s * ((s ^ k * a * b ^ k) * b) := by rw [← ih]
              _ = s ^ (k + 1) * a * b ^ (k + 1) := by
                rw [pow_succ', pow_succ]; simp only [mul_assoc]
        have ha : a = 0 := by rw [hpow n, hn, zero_mul, zero_mul]
        simp [ha]
    · exact hle (Ideal.mem_span_singleton_self _)
  intro I
  refine ⟨fun b ha => ?_⟩
  exact (Ideal.span_singleton_le_iff_mem I).mpr ha (key _ b)

/-- **T_100147** (DaRT side codes `3 ∧ 0 ⟹ 3`): *right uniserial ∧ nil Jacobson radical ⟹ right
duo*. -/
@[dart_ring_theorem]
theorem T_100147 : P_76.right R ∧ P_22 R → P_84.right R := by
  rintro ⟨h76, h22⟩
  exact P_84_left_of_P_76_left_of_P_22 (R := Rᵐᵒᵖ) h76 (P_22.symmetric h22)

end DartLean
