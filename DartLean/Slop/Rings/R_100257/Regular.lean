module

public import DartLean.Slop.BiToeplitz.Decomp
public import DartLean.Slop.Regular.RegularIdeal

@[expose] public section

/-! # The bi-Toeplitz ring `Q` is von Neumann regular

The ring `Q = 𝒜 + ⊕_k End_K (V_k)` of `DartLean/Slop/BiToeplitz/Rings.lean` is von Neumann regular
(`ChiData.isVonNeumannRegular_Q`), for every field `K` and every `C : ChiData K`.  This is the
regularity input of the counterexample to `MP_5 P_46` (a finite product of π-regular rings need
not be π-regular), answering P. V. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese
J. Math. **19**(6) (2015) 1577–1592, Example 3.3(2).

## Proof

1. *Modulo small families* (`RegQ.IsSmall`, `DartLean/Slop/BiToeplitz/Small.lean`) every `q ∈ Q`
   is congruent to some `m_h D_g` (`g ≠ 0`), because `1 - m_g D_g`, `1 - D_g m_g` and
   `[D_c, m_h]` are small; so `q x q ≡ q` with `x = m_g D_h` (or `x = 0` if `h = 0`): the quotient
   by the small families is a homomorphic image of the field `K(t)`.
2. *Small elements are regular* modulo `⊕ End(V_k)` with inner inverses in `Q`
   (`RegQ.exists_inner_of_small`, `DartLean/Slop/BiToeplitz/Decomp.lean`): they are eventually
   finite-rank bottom-plus-top operators for two dual systems with nondegenerate pairings.
3. Goodearl's correction (K. R. Goodearl, *Von Neumann Regular Rings*, Lemma 1.3) combines 1 and
   2: `q c q - q ∈ ⊕ End(V_k)` for `c = x + (1 - x q) y (1 - q x)`; and once more
   (`isVonNeumannRegular_of_quotient`) with the regular ideal `⊕ End(V_k)` of `Q`.
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

namespace RegQ

variable {K : Type*} [Field K]

theorem goodearl_aux {R : Type*} [Ring R] (q x y : R) :
    q * (x + (1 - x * q) * y * (1 - q * x)) * q - q =
      (q - q * x * q) * y * (q - q * x * q) - (q - q * x * q) := by
  noncomm_ring

/-- Every `q ∈ Q` is regular modulo `⊕_k End(V_k)`, with an inner inverse in `Q`. -/
theorem exists_inner_mod_finSupp (C : ChiData K) {q : B K} (hq : q ∈ C.Q) :
    ∃ c ∈ C.Q, q * c * q - q ∈ finSupp K := by
  obtain ⟨x, hx, hsmall⟩ := exists_small_sub_mul_mul C hq
  have hb : q - q * x * q ∈ C.Q := sub_mem hq (mul_mem (mul_mem hq hx) hq)
  obtain ⟨y, hy, hby⟩ := exists_inner_of_small C hb hsmall
  refine ⟨x + (1 - x * q) * y * (1 - q * x), add_mem hx (mul_mem (mul_mem
    (sub_mem (one_mem _) (mul_mem hx hq)) hy) (sub_mem (one_mem _) (mul_mem hq hx))), ?_⟩
  rw [goodearl_aux]; exact hby

end RegQ

namespace ChiData

variable {K : Type*} [Field K]

/-- **The bi-Toeplitz ring `Q` is von Neumann regular.** -/
theorem isVonNeumannRegular_Q (C : ChiData K) : IsVonNeumannRegular C.Q := by
  refine isVonNeumannRegular_of_quotient (B := C.finSuppQ) ?_ ?_
  · -- `⊕_k End(V_k)` is a regular ideal: blockwise inner inverses
    intro y hy
    have hy' : (y : B K) ∈ finSupp K := hy
    choose z hz using fun k => EndVNR.isVonNeumannRegular_moduleEnd (K := K) (V := V K k)
      ((y : B K) k)
    have hzyz : z * (y : B K) * z ∈ finSupp K :=
      (mem_finSupp.1 hy').mono fun k hk => by simp [Pi.mul_apply, hk]
    refine ⟨⟨z * (y : B K) * z, C.finSupp_subset_Q hzyz⟩, Subtype.ext ?_⟩
    funext k
    simp only [Subring.coe_mul, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← hz k, ← hz k]
  · intro a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, hc, hqc⟩ := RegQ.exists_inner_mod_finSupp C q.property
    refine ⟨Ideal.Quotient.mk _ ⟨c, hc⟩, ?_⟩
    have h : Ideal.Quotient.mk C.finSuppQ (q * ⟨c, hc⟩ * q) = Ideal.Quotient.mk C.finSuppQ q :=
      Ideal.Quotient.eq.2 hqc
    rw [RingHom.map_mul, RingHom.map_mul] at h
    exact h.symm

end ChiData

end BiToeplitz

end DartLean
