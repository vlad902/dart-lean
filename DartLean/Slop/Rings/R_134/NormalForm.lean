module

public import DartLean.Slop.Rings.R_134.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

namespace R_134

/-! # The normal form of `𝔽₂⟨a, b, c⟩/(a², b², ab, ba, ac, bc, ca − b, cb − a)`

Every generator right-annihilates `a` and `b` (`a·a = a·b = a·c = 0`, `b·a = b·b = b·c = 0`), so a
word in `a, b, c` vanishes unless `a`/`b` occurs only as its last letter, and `c·a = b`, `c·b = a`
collapse the resulting families.  Hence

`R_134 = 𝔽₂[c] ⊕ 𝔽₂·a ⊕ 𝔽₂·b`   as `𝔽₂`-modules,

with `N = 𝔽₂a ⊕ 𝔽₂b` a square-zero two-sided ideal and `R_134 / N ≅ 𝔽₂[c]`.  Only the *spanning*
half is proved (`exists_normalForm`), by induction over the free algebra; that is enough to
identify `ker toPoly = N` (`mem_N_of_toPoly_eq_zero`) and to see `N² = 0`
(`mul_eq_zero_of_toPoly_eq_zero`), which is DART's `PROP_000021` for this ring. -/

noncomputable instance : Algebra (ZMod 2) R_134 :=
  inferInstanceAs (Algebra (ZMod 2) (RingQuot R_134.Rel))

theorem mk_algebraMap (r : ZMod 2) :
    mk (algebraMap (ZMod 2) NielsenFree r) = algebraMap (ZMod 2) R_134 r := by
  have h : (RingQuot.mkAlgHom (ZMod 2) R_134.Rel) (algebraMap (ZMod 2) NielsenFree r)
      = algebraMap (ZMod 2) (RingQuot R_134.Rel) r :=
    (RingQuot.mkAlgHom (ZMod 2) R_134.Rel).commutes r
  rw [mk, ← RingQuot.mkAlgHom_coe (ZMod 2) R_134.Rel]
  exact h

/-- `𝔽₂[X] → R_134`, `X ↦ c`. -/
noncomputable def evalc : Polynomial (ZMod 2) →+* R_134 :=
  (Polynomial.aeval (R := ZMod 2) c).toRingHom

@[simp] theorem evalc_X : evalc Polynomial.X = c := by simp [evalc]

@[simp] theorem evalc_C (r : ZMod 2) : evalc (Polynomial.C r) = algebraMap (ZMod 2) R_134 r := by
  simp [evalc]

theorem toPoly_evalc (p : Polynomial (ZMod 2)) : toPoly (evalc p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalc_C, evalc_X,
        map_mul, map_pow, toPoly_c]
      congr 1
      have h : algebraMap (ZMod 2) R_134 r = mk (algebraMap (ZMod 2) NielsenFree r) :=
        (mk_algebraMap r).symm
      rw [h, toPoly_mk]
      simp [toPolyFree]

/-- The square-zero ideal `N = 𝔽₂a ⊕ 𝔽₂b`. -/
def N : Set R_134 :=
  {z | ∃ α β : ZMod 2, z = algebraMap (ZMod 2) R_134 α * a + algebraMap (ZMod 2) R_134 β * b}

theorem zero_mem_N : (0 : R_134) ∈ N := ⟨0, 0, by simp⟩

theorem a_mem_N : a ∈ N := ⟨1, 0, by simp⟩

theorem b_mem_N : b ∈ N := ⟨0, 1, by simp⟩

theorem N_add {z w : R_134} (hz : z ∈ N) (hw : w ∈ N) : z + w ∈ N := by
  obtain ⟨α, β, rfl⟩ := hz
  obtain ⟨α', β', rfl⟩ := hw
  exact ⟨α + α', β + β', by rw [map_add, map_add, add_mul, add_mul]; abel⟩

theorem N_mul_N {z w : R_134} (hz : z ∈ N) (hw : w ∈ N) : z * w = 0 := by
  obtain ⟨α, β, rfl⟩ := hz
  obtain ⟨α', β', rfl⟩ := hw
  have key : ∀ u v : R_134, (u = a ∨ u = b) → (v = a ∨ v = b) → u * v = 0 := by
    rintro u v (rfl | rfl) (rfl | rfl) <;> simp
  have e : ∀ (r s : ZMod 2) (u v : R_134), (u = a ∨ u = b) → (v = a ∨ v = b) →
      (algebraMap (ZMod 2) R_134 r * u) * (algebraMap (ZMod 2) R_134 s * v) = 0 := by
    intro r s u v hu hv
    have hc : u * algebraMap (ZMod 2) R_134 s = algebraMap (ZMod 2) R_134 s * u :=
      (Algebra.commutes s u).symm
    rw [mul_assoc, ← mul_assoc u, hc, mul_assoc, key u v hu hv, mul_zero, mul_zero]
  rw [add_mul, mul_add, mul_add, e α α' a a (Or.inl rfl) (Or.inl rfl),
    e α β' a b (Or.inl rfl) (Or.inr rfl), e β α' b a (Or.inr rfl) (Or.inl rfl),
    e β β' b b (Or.inr rfl) (Or.inr rfl), add_zero, add_zero]

/-- `c` permutes `N`: `c·a = b`, `c·b = a`. -/
theorem c_mul_mem_N {z : R_134} (hz : z ∈ N) : c * z ∈ N := by
  obtain ⟨α, β, rfl⟩ := hz
  refine ⟨β, α, ?_⟩
  rw [mul_add, ← mul_assoc, ← mul_assoc, (Algebra.commutes α c).symm, mul_assoc,
    (Algebra.commutes β c).symm, mul_assoc, c_mul_a, c_mul_b]
  abel

theorem algebraMap_mul_mem_N (r : ZMod 2) {z : R_134} (hz : z ∈ N) :
    algebraMap (ZMod 2) R_134 r * z ∈ N := by
  obtain ⟨α, β, rfl⟩ := hz
  exact ⟨r * α, r * β, by rw [mul_add, map_mul, map_mul, mul_assoc, mul_assoc]⟩

theorem c_pow_mul_mem_N : ∀ (n : ℕ) {z : R_134}, z ∈ N → c ^ n * z ∈ N := by
  intro n
  induction n with
  | zero => intro z hz; simpa using hz
  | succ m ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact c_mul_mem_N (ih hz)

theorem evalc_mul_mem_N (p : Polynomial (ZMod 2)) {z : R_134} (hz : z ∈ N) :
    evalc p * z ∈ N := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul]; exact N_add hp hq
  | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalc_C, evalc_X, mul_assoc]
      exact algebraMap_mul_mem_N r (c_pow_mul_mem_N n hz)

/-- `a` and `b` kill every positive power of `c` on the right, so `N · 𝔽₂[c] ⊆ N`. -/
theorem N_mul_evalc {z : R_134} (hz : z ∈ N) (p : Polynomial (ZMod 2)) : z * evalc p ∈ N := by
  have hab : ∀ u : R_134, (u = a ∨ u = b) → ∀ q : Polynomial (ZMod 2),
      u * evalc q = algebraMap (ZMod 2) R_134 (q.coeff 0) * u := by
    intro u hu q
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
        rw [map_add, mul_add, hq, hq', Polynomial.coeff_add, map_add, add_mul]
    | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalc_C, evalc_X]
        have hcoeff : ((Polynomial.C r * Polynomial.X ^ n).coeff 0)
            = if n = 0 then r else 0 := by
          cases n with
          | zero => simp
          | succ m => simp
        rw [hcoeff]
        cases n with
        | zero =>
            rw [ite_eq_left rfl, pow_zero, mul_one]
            exact (Algebra.commutes r u).symm
        | succ m =>
            have huc : u * c = 0 := by rcases hu with rfl | rfl <;> simp
            have : u * c ^ (m + 1) = 0 := by
              rw [pow_succ', ← mul_assoc, huc, zero_mul]
            rw [ite_eq_right (Nat.succ_ne_zero m), map_zero, zero_mul, ← mul_assoc,
              (Algebra.commutes r u).symm, mul_assoc, this, mul_zero]
  obtain ⟨α, β, rfl⟩ := hz
  rw [add_mul]
  refine N_add ?_ ?_
  · rw [mul_assoc, hab a (Or.inl rfl) p, ← mul_assoc, ← map_mul]
    exact ⟨α * p.coeff 0, 0, by simp⟩
  · rw [mul_assoc, hab b (Or.inr rfl) p, ← mul_assoc, ← map_mul]
    exact ⟨0, β * p.coeff 0, by simp⟩

/-- The elements of the claimed normal form. -/
def NF : Set R_134 := {z | ∃ (p : Polynomial (ZMod 2)) (n : R_134), n ∈ N ∧ z = evalc p + n}

theorem NF_add {z w : R_134} (hz : z ∈ NF) (hw : w ∈ NF) : z + w ∈ NF := by
  obtain ⟨p, n, hn, rfl⟩ := hz
  obtain ⟨p', n', hn', rfl⟩ := hw
  exact ⟨p + p', n + n', N_add hn hn', by rw [map_add]; abel⟩

theorem NF_mul {z w : R_134} (hz : z ∈ NF) (hw : w ∈ NF) : z * w ∈ NF := by
  obtain ⟨p, n, hn, rfl⟩ := hz
  obtain ⟨p', n', hn', rfl⟩ := hw
  refine ⟨p * p', evalc p * n' + n * evalc p', N_add (evalc_mul_mem_N p hn') (N_mul_evalc hn p'),
    ?_⟩
  rw [add_mul, mul_add, mul_add, N_mul_N hn hn', map_mul]
  abel

theorem one_mem_NF : (1 : R_134) ∈ NF := ⟨1, 0, zero_mem_N, by simp⟩

theorem algebraMap_mem_NF (r : ZMod 2) : algebraMap (ZMod 2) R_134 r ∈ NF :=
  ⟨Polynomial.C r, 0, zero_mem_N, by simp⟩

/-- **The normal form**: every element of `R_134` is `p(c) + αa + βb`. -/
theorem exists_normalForm (z : R_134) :
    ∃ (p : Polynomial (ZMod 2)) (n : R_134), n ∈ N ∧ z = evalc p + n := by
  obtain ⟨w, rfl⟩ := mk_surjective z
  refine FreeAlgebra.induction (ZMod 2) (Fin 3) (motive := fun w => mk w ∈ NF) ?_ ?_ ?_ ?_ w
  · intro r
    rw [mk_algebraMap]
    exact algebraMap_mem_NF r
  · intro i
    fin_cases i
    · exact ⟨0, a, a_mem_N, by rw [map_zero, zero_add]; rfl⟩
    · exact ⟨0, b, b_mem_N, by rw [map_zero, zero_add]; rfl⟩
    · exact ⟨Polynomial.X, 0, zero_mem_N, by rw [evalc_X, add_zero]; rfl⟩
  · intro u v hu hv
    rw [map_mul]
    exact NF_mul hu hv
  · intro u v hu hv
    rw [map_add]
    exact NF_add hu hv

/-- **`ker toPoly = N`**: if `p(c) + n` dies in `𝔽₂[X]` then `p = 0`. -/
theorem mem_N_of_toPoly_eq_zero {z : R_134} (hz : toPoly z = 0) : z ∈ N := by
  obtain ⟨p, n, hn, rfl⟩ := exists_normalForm z
  obtain ⟨α, β, rfl⟩ := hn
  rw [map_add, toPoly_evalc, map_add, map_mul, map_mul, toPoly_a, toPoly_b, mul_zero,
    mul_zero, add_zero, add_zero] at hz
  rw [hz, map_zero, zero_add]
  exact ⟨α, β, rfl⟩

/-- **`N² = 0`.** -/
theorem mul_eq_zero_of_toPoly_eq_zero {z w : R_134} (hz : toPoly z = 0) (hw : toPoly w = 0) :
    z * w = 0 :=
  N_mul_N (mem_N_of_toPoly_eq_zero hz) (mem_N_of_toPoly_eq_zero hw)

end R_134

end DartLean
