module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Annihilators.PIRNilDomain
public import DartLean.Slop.RingProperties.P_157.Meta
public import DartLean.Slop.RingProperties.P_162.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101230` — principal ideal ring (left) ∧ NI ⟹ UGP (right)

**Proof.**  Elementary; no literature source for the statement was found (DaRT's publications
were searched).  The classical route goes through A. V. Jategaonkar, *Left Principal Ideal Rings*,
Lecture Notes in Math. 123, Springer 1970, II.5.1–5.2; here the decomposition of
`PIRNIDecomposition` replaces it.
1. *Decomposition.*  `R ≃+* ∏ R ⧸ I i` (finitely many factors), each factor a left principal
   ideal ring carrying a nilpotent completely prime two-sided ideal `Q`
   (`PIRNIDecomposition.exists_decomposition`).  Right UGP passes to products componentwise
   (`MP_5_P_157` applied to the opposite rings).
2. *Local case* (`PIRNilDomain.P_157_right`), `Qᵐ⁺¹ = 0`.  An element `c ∉ Q` is right regular
   in the sense `x c = 0 ⟹ x = 0` (`PIRNilDomain.eq_zero_of_mul_eq_zero`).  If `aT = bT` write
   `a = b v`, `b = a w`; then `a (1 - w v) = 0`, so `a = 0` (and then `b = 0`) or `1 - w v ∈ Q`.
   In the latter case `v ∉ Q` and `(v w - 1) v = v (w v - 1) ∈ Q`, so `v w - 1 ∈ Q` too; since
   `Q` is nil, `v w` and `w v` are units, hence `v` is a unit and `a = b v`.

The left twin (left PIR ∧ NI ⟹ left UGP) is false.  NI may be replaced by 2-primal or Abelian
(equivalent modulo the base rules for left PIRs).
-/

namespace PIRNilDomain

variable {T : Type u} [Ring T] [IsPrincipalIdealRing T] (N : Ideal T) [N.IsTwoSided]

/-- **T_101230, local case.**  A left principal ideal ring with a nilpotent completely prime ideal
is right UGP. -/
theorem P_157_right [Nontrivial T] (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ}
    (htop : N ^ (m + 1) = ⊥) : P_157.right T := by
  intro a b hab
  obtain ⟨v, hv⟩ : a ∈ {x : Tᵐᵒᵖ | ∃ r, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  obtain ⟨w, hw⟩ : b ∈ {x : Tᵐᵒᵖ | ∃ r, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  have hv' : a.unop = b.unop * v.unop := by rw [hv]; rfl
  have hw' : b.unop = a.unop * w.unop := by rw [hw]; rfl
  rcases eq_or_ne a.unop 0 with ha | ha
  · refine ⟨1, isUnit_one, ?_⟩
    apply MulOpposite.unop_injective
    rw [one_mul, ha, hw', ha, zero_mul]
  have hnil : ∀ q ∈ N, IsNilpotent q := fun q hq => ⟨m + 1, by
    have := Ideal.pow_mem_pow hq (m + 1)
    rwa [htop, Submodule.mem_bot] at this⟩
  have h1 : 1 - w.unop * v.unop ∈ N := by
    by_contra hn
    refine ha (eq_zero_of_mul_eq_zero N hdom htop hn ?_)
    rw [mul_sub, mul_one, ← mul_assoc, ← hw', ← hv', sub_self]
  have hNtop : (1 : T) ∉ N := by
    intro h1N
    have h : N = ⊤ := (Ideal.eq_top_iff_one N).mpr h1N
    rw [h, Ideal.top_pow] at htop
    exact top_ne_bot htop
  have hvN : v.unop ∉ N := by
    intro hvN
    apply hNtop
    have := add_mem h1 (N.mul_mem_left w.unop hvN)
    rwa [sub_add_cancel] at this
  have h2 : 1 - v.unop * w.unop ∈ N := by
    have : (1 - v.unop * w.unop) * v.unop ∈ N := by
      have e : (1 - v.unop * w.unop) * v.unop = v.unop * (1 - w.unop * v.unop) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
      rw [e]
      exact N.mul_mem_left _ h1
    exact (hdom _ _ this).resolve_right hvN
  obtain ⟨U, hU⟩ : IsUnit (v.unop * w.unop) := by
    simpa using (hnil _ h2).isUnit_one_sub
  obtain ⟨V, hV⟩ : IsUnit (w.unop * v.unop) := by
    simpa using (hnil _ h1).isUnit_one_sub
  have hr : v.unop * (w.unop * ↑U⁻¹) = 1 := by
    rw [← mul_assoc, ← hU, Units.mul_inv]
  have hl : (↑V⁻¹ * w.unop) * v.unop = 1 := by
    rw [mul_assoc, ← hV, Units.inv_mul]
  have hlr : ↑V⁻¹ * w.unop = w.unop * ↑U⁻¹ := by
    calc ↑V⁻¹ * w.unop = (↑V⁻¹ * w.unop) * (v.unop * (w.unop * ↑U⁻¹)) := by rw [hr, mul_one]
      _ = ((↑V⁻¹ * w.unop) * v.unop) * (w.unop * ↑U⁻¹) := by simp only [mul_assoc]
      _ = w.unop * ↑U⁻¹ := by rw [hl, one_mul]
  have hvu : IsUnit v.unop := isUnit_iff_exists.mpr ⟨w.unop * ↑U⁻¹, hr, hlr ▸ hl⟩
  exact ⟨v, hvu.op, hv⟩

end PIRNilDomain

/-- **Right UGP passes from the factors of a finite product decomposition to the ring.** -/
theorem P_157_right_of_ringEquiv_pi {R : Type u} [Ring R] {k : ℕ} [Nonempty (Fin k)]
    (B : Fin k → Type u) [∀ i, Ring (B i)] (E : R ≃+* ∀ i, B i)
    (h : ∀ i, P_157.right (B i)) : P_157.right R :=
  PIRNIDecomposition.left_of_ringEquiv_pi (R := Rᵐᵒᵖ) MP_5_P_157 (fun i => (B i)ᵐᵒᵖ)
    ((RingEquiv.op E).trans (piMulOppositeRingEquiv B)) h

/-- **T_101230**: a left principal ideal ring that is NI is right UGP. -/
@[dart_ring_theorem]
theorem T_101230 {R : Type u} [Ring R] :
    P_66.left R ∧ P_33 R → P_157.right R :=
  fun ⟨h66, h33⟩ => by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro a b _
    exact ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ := PIRNIDecomposition.exists_decomposition h33
  refine P_157_right_of_ringEquiv_pi _ E fun i => ?_
  obtain ⟨hnt, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
  have : IsPrincipalIdealRing (R ⧸ I i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (I i)) Ideal.Quotient.mk_surjective
  obtain ⟨m, htop, -⟩ := PIRNIDecomposition.exists_top_pow ht
  exact PIRNilDomain.P_157_right Q hdom htop

end DartLean
