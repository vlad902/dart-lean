module

public import DartLean.Slop.Rings.R_158.Def

@[expose] public section

namespace DartLean

open MvPolynomial

namespace R_148

/-! # Monomial bookkeeping in `T = ℚ[xᵢ : i ∈ ℤ] / I`

`I` is a *monomial* ideal (`mem_R_158Ideal_iff`), so membership is decided monomial by monomial:
`f ∈ I` iff every exponent vector in `f.support` dominates some arithmetic-progression generator,
i.e. iff every monomial of `f` has a progression *inside its index set*.  The two workhorses here
are

* `gen_le` — the converse direction of that criterion: if the exponent vector `m` is nonzero at
  `z`, `z + a` and `z + 2a` (with `a > 0`) then the generator for `(z, a)` is `≤ m`.  (This is the
  computation buried inside `exists_killOutside_ne_zero`, isolated.)
* `notMem_iff` — `f ∉ I` iff some monomial of `f` has a progression-free index set.

Together with `X_dvd_support` (a variable dividing `p` is visible in every exponent vector of `p`)
these give the two "intersection of principal ideals is zero" facts that DART records for
`RING_000148`. -/

/-- The exponent vector `m` has no three-term progression inside its index set. -/
def ProgFree (m : ℤ →₀ ℕ) : Prop :=
  ∀ z a : ℤ, 0 < a → m z = 0 ∨ m (z + a) = 0 ∨ m (z + 2 * a) = 0

/-- If `m` is nonzero at a whole progression, the corresponding generator divides `m`. -/
theorem gen_le (m : ℤ →₀ ℕ) (z a : ℤ) (ha : 0 < a) (h1 : m z ≠ 0) (h2 : m (z + a) ≠ 0)
    (h3 : m (z + 2 * a) ≠ 0) :
    (Finsupp.single z 1 + Finsupp.single (z + a) 1 + Finsupp.single (z + 2 * a) 1 : ℤ →₀ ℕ)
      ≤ m := by
  intro i
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases h1' : i = z
  · rw [h1']
    simp [show z ≠ z + a from by omega, show z ≠ z + 2 * a from by omega]
    omega
  · by_cases h2' : i = z + a
    · rw [h2']
      simp [show z + a ≠ z from by omega, show z + a ≠ z + 2 * a from by omega]
      omega
    · by_cases h3' : i = z + 2 * a
      · rw [h3']
        simp [show z + 2 * a ≠ z from by omega, show z + 2 * a ≠ z + a from by omega]
        omega
      · simp [h1', h2', h3']

/-- `f ∉ I` exactly when some monomial of `f` has a progression-free index set. -/
theorem notMem_iff {f : MvPolynomial ℤ ℚ} :
    f ∉ R_158Ideal ↔ ∃ m ∈ f.support, ProgFree m := by
  rw [mem_R_158Ideal_iff]
  constructor
  · intro hf
    push Not at hf
    obtain ⟨m, hmf, hm⟩ := hf
    refine ⟨m, hmf, fun z a ha => ?_⟩
    by_contra hcon
    push Not at hcon
    exact hm _ ⟨z, a, ha, rfl⟩ (gen_le m z a ha hcon.1 hcon.2.1 hcon.2.2)
  · rintro ⟨m, hmf, hm⟩ hall
    obtain ⟨g, ⟨z, a, ha, rfl⟩, hle⟩ := hall m hmf
    have h1 := hle z
    have h2 := hle (z + a)
    have h3 := hle (z + 2 * a)
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2 h3
    rcases hm z a ha with h | h | h <;> split_ifs at h1 h2 h3 <;> omega

/-- A variable dividing `p` is visible in every exponent vector of `p`. -/
theorem X_dvd_support {j : ℤ} {p : MvPolynomial ℤ ℚ} (hdvd : (X j : MvPolynomial ℤ ℚ) ∣ p)
    {m : ℤ →₀ ℕ} (hm : p.coeff m ≠ 0) : m j ≠ 0 := by
  classical
  obtain ⟨q, rfl⟩ := hdvd
  intro h0
  rw [coeff_X_mul'] at hm
  rw [ite_eq_right (by simp [Finsupp.mem_support_iff, h0])] at hm
  exact hm rfl

/-! ### The two principal ideals `x_z T` and `x_{z+a} x_{z+2a} T` meet only in `0` -/

/-- **`x_z T ∩ x_{z+a} x_{z+2a} T = 0` in `T = R_158`.**  DART's `PROP_000105` reason for
`RING_000148` is the case `z = 0`, `a = 1`.

`I` is a monomial ideal, so it suffices to look monomial by monomial: a monomial of `x_z u` that
survives in the difference `x_z u − x_{z+a} x_{z+2a} v ∈ I` is already divisible by a generator,
and one that does *not* survive must also be a monomial of `x_{z+a} x_{z+2a} v`, so its index set
contains `z`, `z+a` and `z+2a` — a progression, hence again divisible by a generator. -/
theorem mul_eq_zero_of_eq {z a : ℤ} (ha : 0 < a) (u v : R_158)
    (h : R_158.x z * u = R_158.x (z + a) * R_158.x (z + 2 * a) * v) :
    R_158.x z * u = 0 := by
  classical
  obtain ⟨f, rfl⟩ := R_158.mk_surjective u
  obtain ⟨g, rfl⟩ := R_158.mk_surjective v
  rw [R_158.x, ← map_mul, R_158.x, R_158.x, ← map_mul, ← map_mul, R_158.mk,
    Ideal.Quotient.eq] at h
  rw [R_158.x, ← map_mul, R_158.mk, Ideal.Quotient.eq_zero_iff_mem, mem_R_158Ideal_iff]
  intro m hm
  by_cases hdiff : (X z * f - X (z + a) * X (z + 2 * a) * g).coeff m = 0
  swap
  · exact (mem_R_158Ideal_iff.mp h) m (MvPolynomial.mem_support_iff.mpr hdiff)
  · rw [AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at hdiff
    have hne : (X z * f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hne2 : (X (z + a) * X (z + 2 * a) * g).coeff m ≠ 0 := hdiff ▸ hne
    refine ⟨_, ⟨z, a, ha, rfl⟩, gen_le m z a ha ?_ ?_ ?_⟩
    · exact X_dvd_support ⟨f, rfl⟩ hne
    · exact X_dvd_support ⟨X (z + 2 * a) * g, by ring⟩ hne2
    · exact X_dvd_support ⟨X (z + a) * g, by ring⟩ hne2

end R_148

end DartLean
