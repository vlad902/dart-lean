module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.CommutativeAlgebra.ContinuousMapPrimeChain

@[expose] public section

universe u

namespace DartLean

/-! # `T_100722` — Jacobson ∧ exchange ⟹ strongly π-regular

`T_100722/LOG.yaml`: "ring is Jacobson AND ring is exchange ===> ring is strongly $\pi$-regular".

**Proof.**  This project's own argument (the three
steps are standard facts).

1. *A commutative exchange ring is a pm ring* (`JacobsonExchange.eq_of_isMaximal_of_le`): if a
   prime `P` lies in two maximal ideals `m₁ ≠ m₂`, write `1 = a + b` with `a ∈ m₁`, `b ∈ m₂`; the
   exchange property gives idempotents `e = a r`, `f = b s` with `e + f = 1`.  Since
   `e f = e (1 - e) = 0 ∈ P`, either `e ∈ P ⊆ m₂` (then `1 = e + f ∈ m₂`) or `f ∈ P ⊆ m₁`
   (then `1 ∈ m₁`).
2. *Jacobson + pm ⟹ every prime is maximal*: a prime `P` is the intersection of the maximal
   ideals over it, and there is only one.
3. *A commutative ring of Krull dimension `0` is strongly π-regular*: `R ⧸ nil(R)` is reduced
   with every prime minimal, hence von Neumann regular
   (`CXPrime.exists_eq_mul_sq_of_forall_mem_minimalPrimes`), so `x - x²y` is nilpotent; from
   `xᵏ(1 - xy)ᵏ = 0` and `(1 - xy)ᵏ = 1 - xyq` we get `xᵏ = xᵏ⁺¹(yq)`.

`P_125` is commutative-only, so `R` is commutative (`T_101289_5`).  The converse also holds for commutative rings (strongly π-regular ⟹ Krull
dimension `0` ⟹ Jacobson, and strongly π-regular ⟹ exchange) and is not stated here. -/

namespace JacobsonExchange

variable {A : Type u} [CommRing A]

/-- **A commutative exchange ring is a pm ring**: a prime ideal lies in at most one maximal
ideal. -/
theorem eq_of_isMaximal_of_le (hex : P_47 A) {P m₁ m₂ : Ideal A} [P.IsPrime]
    (h₁ : m₁.IsMaximal) (h₂ : m₂.IsMaximal) (hP₁ : P ≤ m₁) (hP₂ : P ≤ m₂) : m₁ = m₂ := by
  by_contra hne
  have hsup : m₁ ⊔ m₂ = ⊤ := h₁.coprime_of_ne h₂ hne
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := (1 : A)))
  obtain ⟨r, s, he, hf, hef⟩ := hex a b hab
  have hprod : (a * r) * (b * s) = 0 := by
    have : b * s = 1 - a * r := eq_sub_of_add_eq' hef
    rw [this, mul_sub, mul_one, he.eq, sub_self]
  have hmem : (a * r) * (b * s) ∈ P := hprod ▸ P.zero_mem
  rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
  · exact h₂.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hef ▸ add_mem (hP₂ h) (Ideal.mul_mem_right _ _ hb)))
  · exact h₁.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hef ▸ add_mem (Ideal.mul_mem_right _ _ ha) (hP₁ h)))

/-- **Jacobson + exchange ⟹ Krull dimension `0`** (commutative). -/
theorem krullDimLE_zero [IsJacobsonRing A] (hex : P_47 A) : Ring.KrullDimLE 0 A := by
  refine Ring.krullDimLE_zero_iff.mpr fun P hP ↦ ?_
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
  have hjac : P.jacobson = P := IsJacobsonRing.out' P hP.isRadical
  have : P.jacobson = m := by
    refine le_antisymm (sInf_le ⟨hPm, hm⟩) (le_sInf ?_)
    rintro m' ⟨hPm', hm'⟩
    exact (eq_of_isMaximal_of_le hex hm hm' hPm hPm').le
  rw [← hjac, this]
  exact hm

/-- **A commutative ring of Krull dimension `0` is strongly π-regular.** -/
theorem P_45_of_krullDimLE_zero [Ring.KrullDimLE 0 A] : P_45 A := by
  intro x
  set N := nilradical A
  -- `A ⧸ nil(A)` is reduced with every prime minimal, hence von Neumann regular.
  have : IsReduced (A ⧸ N) :=
    (Ideal.isRadical_iff_quotient_reduced N).mp (Ideal.radical_isRadical ⊥)
  have : Ring.KrullDimLE 0 (A ⧸ N) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr fun J hJ ↦ by
      have := hJ.isPrime
      infer_instance
  have hmin : ∀ p : Ideal (A ⧸ N), p.IsPrime → p ∈ minimalPrimes (A ⧸ N) := by
    intro p hp
    refine ⟨⟨hp, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    have hqm : q.IsMaximal := inferInstance
    exact (hqm.eq_of_le hp.ne_top hqp).symm.le
  obtain ⟨r, hr⟩ := CXPrime.exists_eq_mul_sq_of_forall_mem_minimalPrimes hmin
    (Ideal.Quotient.mk N x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hnil : IsNilpotent (x - y * x ^ 2) := by
    have : x - y * x ^ 2 ∈ N := by
      rw [← Ideal.Quotient.eq]
      simpa using hr
    exact this
  obtain ⟨k, hk⟩ := hnil
  obtain ⟨q, hq⟩ : (x * y) ∣ 1 - (1 - x * y) ^ (k + 1) := by
    simpa using sub_dvd_pow_sub_pow (1 : A) (1 - x * y) (k + 1)
  refine ⟨k + 1, y * q, k.succ_pos, ?_⟩
  have h0 : x ^ (k + 1) * (1 - x * y) ^ (k + 1) = 0 := by
    rw [← mul_pow, show x * (1 - x * y) = x - y * x ^ 2 by ring, pow_succ, hk, zero_mul]
  have : (1 - x * y) ^ (k + 1) = 1 - x * y * q := by rw [← hq]; ring
  rw [this, mul_sub, mul_one, sub_eq_zero] at h0
  rw [h0]
  ring

end JacobsonExchange

variable {R : Type u} [Ring R]

/-- **T_100722** (matching `T_100722/LOG.yaml`, side codes `0:125 ∧ 0:47 ⟹ 0:45`):
*Jacobson ∧ exchange ⟹ strongly π-regular.* -/
@[dart_ring_theorem]
theorem T_100722 : P_125 R ∧ P_47 R → P_45 R := by
  rintro ⟨⟨hc, hjac⟩, hex⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Ring.KrullDimLE 0 R := JacobsonExchange.krullDimLE_zero (A := R) hex
  exact JacobsonExchange.P_45_of_krullDimLE_zero

end DartLean
