module

public import DartLean.Slop.Rings.R_220.ZeroDivisors

@[expose] public section

/-! # The image of the ghost map of `R_220` (Dwork's lemma, converse direction)

`ψ_ofGhost`: a sequence `g : ℕ+ → ℤ` with `p^{v_p(m)+1} ∣ g(pm) − g(m)` for every prime `p` and
every `m` is the ghost vector of an element, `ofGhost g`. Its necklace coordinates are found by
recursion, `aₙ = (gₙ − ∑_{d ∣ n, d < n} d a_d) / n`. The division is exact: for `p ∣ n = pm` the
congruence `ψ_{pm} ≡ ψ_m (mod p^{v_p(n)})` of the partial element and the hypothesis on `g` give
`p^{v_p(n)} ∣ gₙ − ∑_{d<n} d a_d`, and `natCast_dvd_of_forall_prime_pow_dvd` assembles the primes.
-/

namespace DartLean

namespace R_220

/-- Necklace coordinates of the element with ghost vector `g`. -/
noncomputable def ofGhostCoeff (g : ℕ+ → ℤ) (n : ℕ) : ℤ :=
  if hn : 0 < n then
    (g ⟨n, hn⟩ - ∑ d ∈ n.properDivisors.attach, (d.val : ℤ) * ofGhostCoeff g d.val) / n
  else 0
termination_by n
decreasing_by exact (Nat.mem_properDivisors.1 d.property).2

theorem ofGhostCoeff_zero (g : ℕ+ → ℤ) : ofGhostCoeff g 0 = 0 := by
  rw [ofGhostCoeff]; simp

theorem ofGhostCoeff_pos (g : ℕ+ → ℤ) (n : ℕ+) :
    ofGhostCoeff g n =
      (g n - ∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * ofGhostCoeff g d) / (n : ℕ) := by
  rw [ofGhostCoeff]
  simp only [n.pos, ↓reduceDIte]
  rw [Finset.sum_attach (n : ℕ).properDivisors (fun d ↦ (d : ℤ) * ofGhostCoeff g d)]
  rfl

/-- The element with ghost vector `g` (when `g` satisfies the Dwork congruences). -/
noncomputable def ofGhost (g : ℕ+ → ℤ) : R_220 := fun n ↦ ofGhostCoeff g n

theorem coeff_ofGhost (g : ℕ+ → ℤ) (k : ℕ) : coeff (ofGhost g) k = ofGhostCoeff g k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_index, ofGhostCoeff_zero]
  · simp only [coeff, hk, ↓reduceDIte]; rfl

/-- **Dwork's lemma (converse)**: a sequence satisfying `p^{v_p(m)+1} ∣ g(pm) − g(m)` is a ghost
vector. -/
theorem ψ_ofGhost (g : ℕ+ → ℤ)
    (hg : ∀ (p : ℕ) (m n : ℕ+), p.Prime → (n : ℕ) = p * m →
      (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ g n - g m) (n : ℕ+) :
    ψ n (ofGhost g) = g n := by
  set a := ofGhost g
  have ha : ∀ k, coeff a k = ofGhostCoeff g k := coeff_ofGhost g
  induction hk : (n : ℕ) using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst hk
    set c : ℤ := ∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * ofGhostCoeff g d with hcdef
    have hψ : ψ n a = (n : ℕ) * ofGhostCoeff g n + c := by
      simp only [ψ_eq_add_properDivisors, ha, hcdef]
    have hdvd : ((n : ℕ) : ℤ) ∣ g n - c := by
      refine natCast_dvd_of_forall_prime_pow_dvd n.ne_zero fun p hp ↦ ?_
      by_cases hpn : p ∣ (n : ℕ)
      · obtain ⟨m, hm⟩ := hpn
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
        have hmn : m < (n : ℕ) := by rw [hm]; exact lt_mul_left hm0 hp.one_lt
        set m' : ℕ+ := ⟨m, hm0⟩ with hm'
        have hm'c : (m' : ℕ) = m := rfl
        have hIH : ψ m' a = g m' := ih m hmn m' rfl
        have hv : (n : ℕ).factorization p = (m' : ℕ).factorization p + 1 := by
          rw [hm, hm'c, Nat.factorization_mul hp.ne_zero hm0.ne', Finsupp.add_apply,
            hp.factorization_self]
          ring
        have h1 := ψ_sub_ψ_dvd_pow a hp (n := n) (m := m') hm (Nat.ordProj_dvd (m' : ℕ) p)
        have h2 := hg p m' n hp hm
        have h3 : (p : ℤ) ^ ((n : ℕ).factorization p) ∣ ((n : ℕ) : ℤ) := by
          exact_mod_cast Nat.ordProj_dvd (n : ℕ) p
        have heq : g n - c = (g n - g m') - (ψ n a - ψ m' a) + (n : ℕ) * ofGhostCoeff g n := by
          rw [hψ, hIH]; ring
        rw [heq, hv]
        rw [hv] at h3
        exact dvd_add (dvd_sub h2 h1) (h3.mul_right _)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero]
        exact one_dvd _
    rw [hψ, ofGhostCoeff_pos, ← hcdef, Int.mul_ediv_cancel' hdvd]
    ring

/-- **Dwork's lemma (converse)**, existence form. -/
theorem exists_ψ_eq (g : ℕ+ → ℤ)
    (hg : ∀ (p : ℕ) (m n : ℕ+), p.Prime → (n : ℕ) = p * m →
      (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ g n - g m) :
    ∃ a : R_220, ∀ n, ψ n a = g n :=
  ⟨ofGhost g, ψ_ofGhost g hg⟩

end R_220

end DartLean
