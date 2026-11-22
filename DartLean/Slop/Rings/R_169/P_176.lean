module

public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # `RING_000169` is semi-Noetherian (`PROP_000176`)

By the commutative criterion `P_176_of_forall_exists_maximal_mul_ne` it suffices to show
`𝔪 N ≠ N` for every nonzero ideal `N`, where `𝔪 = ker ε` is the augmentation ideal.

* If `N ⊆ ℚγ`, then `N = ℚγ` and `𝔪 N = 0` (`r γ = ε(r) γ`).
* Otherwise some `n ∈ N` has `F n ≠ 0`.  Filter `D` by order (`low k`: no monomials of degree
  `< k`); since `ε = constantCoeff ∘ F`, `F(𝔪 N) ⊆ low (k + 1)` whenever `F N ⊆ low k`.  Taking
  `k` maximal with `F N ⊆ low k`, an element of `N` with `F n ∉ low (k + 1)` is not in `𝔪 N`. -/

/-- `low k`: polynomials of `D` with no monomials of total degree `< k`. -/
noncomputable def low (k : ℕ) : Ideal D_169 where
  carrier := {p | ∀ d : VarD169 →₀ ℕ, d.degree < k → p.coeff d = 0}
  zero_mem' d _ := by simp
  add_mem' {p q} hp hq d hd := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hd, hq d hd, add_zero]
  smul_mem' c p hp d hd := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have : x.2.degree ≤ d.degree := by rw [← hx, map_add]; omega
    rw [hp x.2 (by omega), mul_zero]

theorem mem_low {k : ℕ} {p : D_169} : p ∈ low k ↔ ∀ d : VarD169 →₀ ℕ, d.degree < k → p.coeff d = 0 :=
  Iff.rfl

theorem mul_mem_low_succ {k : ℕ} {q p : D_169} (hq : constantCoeff q = 0) (hp : p ∈ low k) :
    q * p ∈ low (k + 1) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 = 0
  · rw [h1, ← constantCoeff_eq, hq, zero_mul]
  · have h1' : x.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).mp h)
    have : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

theorem exists_notMem_low {p : D_169} (hp : p ≠ 0) : ∃ k, p ∉ low (k + 1) := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp hp
  exact ⟨d.degree, fun h => hd (h d (Nat.lt_succ_self _))⟩

/-- The augmentation ideal `𝔪 = ker ε`. -/
noncomputable abbrev augIdeal : Ideal R_169 := RingHom.ker ε

theorem augIdeal_isMaximal : augIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ε fun c => ⟨κ c, ε_κ c⟩

theorem augIdeal_mul_ne {N : Ideal R_169} (hN : N ≠ ⊥) : augIdeal * N ≠ N := by
  classical
  by_cases hγ : N ≤ Ideal.span ({γ_R169} : Set R_169)
  · have hNγ : N = Ideal.span ({γ_R169} : Set R_169) := (isAtom_span_γ.le_iff.mp hγ).resolve_left hN
    intro h
    apply hN
    rw [← h, eq_bot_iff]
    refine Ideal.mul_le.mpr fun r hr x hx => ?_
    obtain ⟨c, rfl⟩ := mem_span_γ.mp (hγ hx)
    rw [Ideal.mem_bot, mul_left_comm, mul_γ, RingHom.mem_ker.mp hr, map_zero, zero_mul,
      mul_zero]
  · have hex : ∃ k, ∃ n ∈ N, F n ∉ low (k + 1) := by
      obtain ⟨n, hnN, hnγ⟩ := Set.not_subset.mp hγ
      obtain ⟨k, hk⟩ := exists_notMem_low (mt (F_eq_zero_iff n).mp hnγ)
      exact ⟨k, n, hnN, hk⟩
    set k := Nat.find hex
    obtain ⟨n₀, hn₀N, hn₀⟩ := Nat.find_spec hex
    have hall : ∀ n ∈ N, F n ∈ low k := by
      intro n hn
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk]; intro d hd; omega
      · have := Nat.find_min hex (show k - 1 < k by omega)
        push Not at this
        have h := this n hn
        rwa [show k - 1 + 1 = k by omega] at h
    intro h
    have hle : augIdeal * N ≤ Ideal.comap F (low (k + 1)) := Ideal.mul_le.mpr fun r hr n hn => by
      rw [Ideal.mem_comap, map_mul]
      refine mul_mem_low_succ ?_ (hall n hn)
      rw [← ε_eq]; exact RingHom.mem_ker.mp hr
    exact hn₀ (hle (h.symm ▸ hn₀N))

end R_169

/-- **`RING_000169` is (left) semi-Noetherian** (`PROP_000176`): every nonzero ideal `N` satisfies
`𝔪 N ≠ N` for the augmentation ideal `𝔪 = ker ε` (`R_169.augIdeal_mul_ne`). -/
@[dart_ring_property]
theorem P_176_left_R_169 : P_176.left R_169 :=
  P_176_of_forall_exists_maximal_mul_ne fun _ hN =>
    ⟨R_169.augIdeal, R_169.augIdeal_isMaximal, R_169.augIdeal_mul_ne hN⟩

end DartLean
