module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Rings.R_47.Def

@[expose] public section

namespace DartLean

/-- The exponent `1/2ᵏ`, as an element of the dyadic exponent monoid. -/
def dyadicHalf (k : ℕ) : dyadicMonoid := ⟨(1 : ℚ) / 2 ^ k, dyadicMonoid_inv_two_pow_mem k⟩

/-- The monomial `x^{1/2ᵏ}` of `RING_000047`. -/
noncomputable def t_47 (k : ℕ) : R_47 := π_47 (AddMonoidAlgebra.single (dyadicHalf k) 1)

/-- `(x^{1/2ᵏ})ⁿ = x^{n/2ᵏ}`. -/
theorem t_47_pow (k n : ℕ) :
    t_47 k ^ n = π_47 (AddMonoidAlgebra.single (n • dyadicHalf k) 1) := by
  rw [t_47, ← map_pow, AddMonoidAlgebra.single_pow, one_pow]

/-- `x^{n/2ᵏ} ≠ 0` as soon as `n < 2ᵏ`: its unique exponent is `< 1`, so it is not in `(x)`. -/
theorem t_47_pow_ne_zero {k n : ℕ} (h : (n : ℚ) < 2 ^ k) : t_47 k ^ n ≠ 0 := by
  classical
  rw [t_47_pow, Ne, π_47_eq_zero_iff, mem_I_47_iff]
  intro hall
  have hexp : ((n • dyadicHalf k : dyadicMonoid) : ℚ) = (n : ℚ) / 2 ^ k := by
    change ((n • ((1 : ℚ) / 2 ^ k) : ℚ)) = (n : ℚ) / 2 ^ k
    rw [nsmul_eq_mul]
    ring
  have hsupp : (n • dyadicHalf k) ∈
      (AddMonoidAlgebra.single (n • dyadicHalf k) (1 : ℚ)).coeff.support := by
    simp
  have h1 := hall _ hsupp
  rw [hexp] at h1
  have hpos : (0 : ℚ) < 2 ^ k := by positivity
  rw [le_div_iff₀ hpos, one_mul] at h1
  exact absurd h1 (not_le.mpr h)

/-- The monomials `x^{1/2ᵏ}` all lie in the Jacobson radical: they are nilpotent and `R_47` is
commutative. -/
theorem t_47_mem_jacobson (k : ℕ) : t_47 k ∈ Ring.jacobson R_47 :=
  PiNilIndex.mem_jacobson_of_isNilpotent
    (R_47_isNilpotent_of_ε_eq_zero (by
      rw [t_47, ε_47_π, ε_S_single, dyadicHalf]
      have h : ((1 : ℚ) / 2 ^ k) ≠ 0 := by positivity
      simp []))

/-- **DART records `PROP_000021` (nilpotent radical) as false for `RING_000047`.**

DART's reason, verbatim: *"`x^{1/2ᵏ}` has nilpotency index `2ᵏ`, so there are elements of
arbitrarily high nilpotency index."*  Formalized as: for every `n` the monomial `x^{1/2ᵏ}` with
`2ᵏ > n` lies in `J(R_47)` and its `n`-th power `x^{n/2ᵏ}` is nonzero, so `J(R_47)ⁿ ≠ 0`.  (The
radical is nil — `P_22_R_47` — but idempotent.) -/
@[dart_ring_property]
theorem not_P_21_R_47 : ¬ P_21 R_47 := by
  refine RadicalShape.not_P_21_of_forall_pow_ne_bot fun n hn => ?_
  have hlt : (n : ℚ) < 2 ^ n := by
    have : (n : ℚ) < 2 ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact this
  refine t_47_pow_ne_zero (k := n) (n := n) hlt ?_
  have hmem : t_47 n ^ n ∈ Ring.jacobson R_47 ^ n :=
    Ideal.pow_mem_pow (t_47_mem_jacobson n) n
  rw [hn] at hmem
  exact Ideal.mem_bot.mp hmem

end DartLean
