module

public import DartLean.Slop.Rings.R_22.Def

@[expose] public section

namespace DartLean

namespace R_22

/-! # The normal form of `ℤ⟨x, y⟩/(y², yx)`

Because `y` right-annihilates both generators (`y·y = 0`, `y·x = 0`), no word survives that has a
`y` anywhere but in its last letter.  So every element of `R_22` is

`p(x) + q(x)·y`

for integer polynomials `p`, `q` (`exists_normalForm`).  Only the *spanning* half is proved here —
that is all the radical computations need — and it is proved by induction over the free algebra,
with no normal-form theorem for free algebras.

Two consequences, which are DART's `PROP_000021` and `PROP_000034` for this ring:

* `ker π = ℤ[x]·y` (`eq_smul_y_of_pi_eq_zero`), where `π : R_22 ↠ ℤ[x]` kills `y`;
* that ideal squares to zero (`mul_eq_zero_of_pi_eq_zero`), and `ℤ[x]` is commutative.
-/

/-- `ℤ[X] → R_22`, `X ↦ x`.  Integer scalars are central, so no commutativity of `R_22` is
needed. -/
noncomputable def evalx : Polynomial ℤ →+* R_22 :=
  Polynomial.eval₂RingHom' (Int.castRingHom R_22) x fun a => Int.cast_commute a x

@[simp] theorem evalx_X : evalx Polynomial.X = x := by
  simp [evalx, Polynomial.eval₂RingHom']

@[simp] theorem evalx_C (c : ℤ) : evalx (Polynomial.C c) = (c : R_22) := by
  simp [evalx, Polynomial.eval₂RingHom']

theorem pi_evalx (p : Polynomial ℤ) : pi (evalx p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalx_C, evalx_X,
        map_mul, map_pow, pi_x, map_intCast]
      simp

/-- `y` kills every positive power of `x`, so `y · p(x) = p(0) · y`. -/
theorem y_mul_evalx (p : Polynomial ℤ) : y * evalx p = (p.coeff 0 : R_22) * y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, mul_add, hp, hq, Polynomial.coeff_add, Int.cast_add, add_mul]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalx_C, evalx_X]
      cases n with
      | zero =>
          have hcoeff : ((Polynomial.C c * Polynomial.X ^ 0).coeff 0) = c := by simp
          rw [hcoeff, pow_zero, mul_one]
          exact (Int.cast_commute c y).symm.eq
      | succ m =>
          have hcoeff : ((Polynomial.C c * Polynomial.X ^ (m + 1)).coeff 0) = 0 := by simp
          have hyx : y * x ^ (m + 1) = 0 := by
            rw [pow_succ', ← mul_assoc, y_mul_x, zero_mul]
          rw [hcoeff, Int.cast_zero, zero_mul, ← mul_assoc,
            (Int.cast_commute c y).symm.eq, mul_assoc, hyx, mul_zero]

/-- The elements of the claimed normal form. -/
def NF : Set R_22 := {z | ∃ p q : Polynomial ℤ, z = evalx p + evalx q * y}

theorem NF_add {z w : R_22} (hz : z ∈ NF) (hw : w ∈ NF) : z + w ∈ NF := by
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨p', q', rfl⟩ := hw
  exact ⟨p + p', q + q', by rw [map_add, map_add, add_mul]; abel⟩

theorem NF_mul {z w : R_22} (hz : z ∈ NF) (hw : w ∈ NF) : z * w ∈ NF := by
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨p', q', rfl⟩ := hw
  refine ⟨p * p', p * q' + q * Polynomial.C (p'.coeff 0), ?_⟩
  have h1 : evalx q * y * (evalx q' * y) = 0 := by
    rw [mul_assoc, ← mul_assoc y, y_mul_evalx, mul_assoc, y_mul_y, mul_zero, mul_zero]
  have h2 : evalx q * y * evalx p' = evalx (q * Polynomial.C (p'.coeff 0)) * y := by
    rw [mul_assoc, y_mul_evalx, map_mul, evalx_C, ← mul_assoc]
  have h3 : evalx p * (evalx q' * y) = evalx (p * q') * y := by
    rw [map_mul, mul_assoc]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, add_zero, map_add, add_mul,
    show evalx (p * p') = evalx p * evalx p' from map_mul evalx p p']
  abel

theorem one_mem_NF : (1 : R_22) ∈ NF := ⟨1, 0, by simp⟩

theorem intCast_mem_NF (n : ℤ) : (n : R_22) ∈ NF :=
  ⟨Polynomial.C n, 0, by simp⟩

theorem x_mem_NF : x ∈ NF := ⟨Polynomial.X, 0, by simp⟩

theorem y_mem_NF : y ∈ NF := ⟨0, 1, by simp⟩

/-- **The normal form**: every element of `R_22` is `p(x) + q(x)·y`. -/
theorem exists_normalForm (z : R_22) : ∃ p q : Polynomial ℤ, z = evalx p + evalx q * y := by
  obtain ⟨a, rfl⟩ := mk_surjective z
  refine FreeAlgebra.induction ℤ (Fin 2) (motive := fun a => mk a ∈ NF) ?_ ?_ ?_ ?_ a
  · intro r
    have h : (algebraMap ℤ DieudonneFree) r = (r : DieudonneFree) := by
      simp []
    rw [h, map_intCast]
    exact intCast_mem_NF r
  · intro i
    fin_cases i
    · exact x_mem_NF
    · exact y_mem_NF
  · intro a b ha hb
    rw [map_mul]
    exact NF_mul ha hb
  · intro a b ha hb
    rw [map_add]
    exact NF_add ha hb

/-- **`ker π = ℤ[x]·y`.**  If `p(x) + q(x)·y` dies under `π` then `p = 0`. -/
theorem eq_evalx_mul_y_of_pi_eq_zero {z : R_22} (hz : pi z = 0) :
    ∃ q : Polynomial ℤ, z = evalx q * y := by
  obtain ⟨p, q, rfl⟩ := exists_normalForm z
  rw [map_add, pi_evalx, map_mul, pi_y, mul_zero, add_zero] at hz
  exact ⟨q, by rw [hz, map_zero, zero_add]⟩

/-- **`(ℤ[x]·y)² = 0`.** -/
theorem mul_eq_zero_of_pi_eq_zero {z w : R_22} (hz : pi z = 0) (hw : pi w = 0) : z * w = 0 := by
  obtain ⟨q, rfl⟩ := eq_evalx_mul_y_of_pi_eq_zero hz
  obtain ⟨q', rfl⟩ := eq_evalx_mul_y_of_pi_eq_zero hw
  rw [mul_assoc, ← mul_assoc y, y_mul_evalx, mul_assoc, y_mul_y, mul_zero, mul_zero]

end R_22

end DartLean
