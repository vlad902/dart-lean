module

public import DartLean.Slop.FPF.FPFPiRegularCorner
public import DartLean.Slop.FPF.FPFPiRegularCountable
public import DartLean.Slop.RingTheorems.T_618

@[expose] public section

universe u

namespace DartLean

/-! # `T_101335` — π-regular ∧ right FPF ∧ countable ⟹ quasi-Frobenius

**Statement.** A countable π-regular right FPF ring is quasi-Frobenius (side codes
`0:46 ∧ 3:79 ∧ 0:149 ⟹ 0:19`, `symmetric: false`, so the engine also applies the left mirror
`T_101335_left`).

**Source.** The last step is Lawrence's theorem (`T_618`: a countable one-sided self-injective
ring is quasi-Frobenius).  No published source is known for the rest.

**Proof** (left-handed; `J = J(R)` is nil, `S = R ⧸ J` is countable, semiprimitive, π-regular).

1. *Bounded index of `S`* (`FPFCountable.exists_pow_eq_zero_quotient`), by an elementary
   countable argument:
   * FPF chain lemma (`FPFChain.exists_sum_eq_one`) and detection (`FPFCountable.detect`):
     enumerating `S` and adding idempotents of `(1-p)K(1-p)` that detect the enumerated elements,
     the run (`FPFCountable.run`) for `K = π((L))` reaches a stuck `p`, `(1-p)K(1-p) = 0`, which is
     central; if `π L` is not stuck, `K` contains a minimal idempotent.
   * F1 (`FPFCountable.no_strict_anti`): no strictly decreasing sequence of central idempotents in
     `S`, since the FPF denominator identity would inject `Set ℕ` into `S`.
   * G (`FPFCountable.exists_good`): every nonzero central idempotent dominates a nonzero central
     idempotent in the socle (run twice from a non-central idempotent below it, or descend through
     central ones using F1); descending again, `1 ∈ soc S` (`FPFCountable.one_mem_soc`), and a
     finite sum of simple left ideals bounds the index of nilpotence.
2. *Self-injectivity* (`FPFPiRegularCorner.injective_of_fpf_of_bdd`, the `T_101334` pipeline,
   which needs only π-regularity, left FPF and bounded index of `S`).
3. *Quasi-Frobenius*: Lawrence (`T_618_left`).
-/

variable {R : Type u} [Ring R]

/-- **T_101335, left mirror**: π-regular ∧ left FPF ∧ countable ⟹ quasi-Frobenius. -/
theorem T_101335_left : P_46 R ∧ P_79.{u}.left R ∧ P_149 R → P_19 R := by
  rintro ⟨h46, h79, h149⟩
  have : Countable R := h149
  obtain ⟨n, hn⟩ := FPFCountable.exists_pow_eq_zero_quotient h79 h46
  exact T_618_left ⟨h149, FPFPiRegularCorner.injective_of_fpf_of_bdd h79 h46 hn⟩

/-- **T_101335** (side codes `0:46 ∧ 3:79 ∧ 0:149 ⟹ 0:19`): π-regular ∧ right FPF ∧ countable ⟹
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101335 : P_46 R ∧ P_79.{u}.right R ∧ P_149 R → P_19 R := by
  rintro ⟨h46, h79, h149⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_101335_left (R := Rᵐᵒᵖ) ⟨P_46.symmetric h46, h79, P_149.symmetric h149⟩)

end DartLean
