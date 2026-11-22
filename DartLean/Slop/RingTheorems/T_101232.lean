module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingTheorems.T_147
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.Annihilators.PIRNilDomain
public import DartLean.Slop.RingProperties.P_36.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101232` — principal ideal ring (left) ∧ reversible ⟹ symmetric

**Proof.**  Elementary; no literature source found (DaRT's publications were searched).
1. *Decomposition.*  Reversible ⟹ NI (`T_179`, `T_195`, `T_147`), so
   `R ≃+* ∏ R ⧸ I i` with each factor a reversible left principal ideal ring carrying a nilpotent
   completely prime ideal `Q` (`PIRNIDecomposition.exists_decomposition`).  Symmetric passes to
   finite products (`MP_5_P_36`).
2. *Local case* (`PIRNilDomain.P_36_of_reversible`), `Qᵐ⁺¹ = 0 ≠ Qᵐ`.  Every nonzero element
   has a level `ℓ(x)` (largest `k` with `x ∈ Qᵏ`), and in the reversible case levels add under
   products up to the top level (`PIRNilDomain.mul_notMem`).  Hence for nonzero `x, y, z`,
   `x y z = 0 ↔ ℓ(x) + ℓ(y) + ℓ(z) > m`, a condition independent of the order of the factors.

The mirror (right PIR ∧ reversible ⟹ symmetric) follows since reversible and symmetric are
self-dual.  Semicommutative, NI, 2-primal or Abelian in place of reversible clash with DaRT's
ring table.
-/

namespace PIRNilDomain

variable {T : Type u} [Ring T] [IsPrincipalIdealRing T] (N : Ideal T) [N.IsTwoSided]

/-- Nonzero triple products: with levels `i, j, k`, `x y z = 0` iff `i + j + k > m`. -/
theorem mul_mul_eq_zero_iff (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) {i j k : ℕ} {x y z : T} (hx : x ∈ N ^ i) (hx' : x ∉ N ^ (i + 1))
    (hy : y ∈ N ^ j) (hy' : y ∉ N ^ (j + 1)) (hz : z ∈ N ^ k) (hz' : z ∉ N ^ (k + 1)) :
    x * y * z = 0 ↔ m + 1 ≤ i + j + k := by
  constructor
  · intro h
    by_contra hlt
    have hxy := mul_notMem N hdom hrev htop hne (by omega) hx hx' hy hy'
    have := mul_notMem N hdom hrev htop hne (by omega) (mul_mem_pow N hx hy) hxy hz hz'
    rw [h] at this
    exact this (Submodule.zero_mem _)
  · intro hle
    have := mul_mem_pow N (mul_mem_pow N hx hy) hz
    rwa [eq_bot_of_le N htop hle, Submodule.mem_bot] at this

/-- **T_101232, local case.**  A reversible left principal ideal ring with a nilpotent completely
prime ideal is symmetric. -/
theorem P_36_of_reversible (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) : P_36 T := by
  intro a b c h
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨i, hi, hi'⟩ := exists_level N htop ha
  obtain ⟨j, hj, hj'⟩ := exists_level N htop hb
  obtain ⟨k, hk, hk'⟩ := exists_level N htop hc
  have := (mul_mul_eq_zero_iff N hdom hrev htop hne hi hi' hj hj' hk hk').mp h
  exact (mul_mul_eq_zero_iff N hdom hrev htop hne hi hi' hk hk' hj hj').mpr (by omega)

end PIRNilDomain

/-- **T_101232**: a reversible left principal ideal ring is symmetric. -/
@[dart_ring_theorem]
theorem T_101232 {R : Type u} [Ring R] :
    P_66.left R ∧ P_35 R → P_36 R :=
  fun ⟨h66, h35⟩ => by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro a b c _
    exact Subsingleton.elim _ _
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ :=
    PIRNIDecomposition.exists_decomposition (T_147 (T_195 (T_179 h35)))
  have hrevP : P_35 (∀ i, R ⧸ I i) := P_35.well_defined E h35
  refine PIRNIDecomposition.left_of_ringEquiv_pi (P := P_36.toRingProperty) MP_5_P_36 _ E
    fun i => ?_
  obtain ⟨hnt, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
  have : IsPrincipalIdealRing (R ⧸ I i) := IsPrincipalIdealRing.of_surjective _
    Ideal.Quotient.mk_surjective
  obtain ⟨m, htop, hne⟩ := PIRNIDecomposition.exists_top_pow ht
  exact PIRNilDomain.P_36_of_reversible Q hdom (PIRNIDecomposition.reversible_factor hrevP i)
    htop hne

end DartLean
