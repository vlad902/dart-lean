module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

namespace DartLean

/-! # An infinite orthogonal idempotent family forces non-Noetherianity

Standard elementary fact (Lam, *Lectures on Modules and Rings*, §6C): a ring carrying an
infinite family of pairwise-orthogonal **nonzero** idempotents `e : ℕ → R` cannot be (left)
Noetherian.

`s n := {x : R | ∀ i, n < i → x * e i = 0}` is a strictly increasing chain of left ideals: it is
a left ideal because the defining condition is preserved by left multiplication
(`(c * x) * e i = c * (x * e i)`), it is monotone in `n` (fewer constraints as `n` grows), and
`e (n + 1) ∈ s (n + 1) \ s n` at every step — `e (n+1) * e i = 0` for `i > n + 1` by
orthogonality, while `e (n+1) * e (n+1) = e (n+1) ≠ 0` witnesses `n + 1 ∈ {i | n < i}` failing
membership in `s n`. -/

theorem not_isNoetherianRing_of_orthogonalIdempotents {R : Type*} [Ring R] {e : ℕ → R}
    (he : OrthogonalIdempotents e) (hne : ∀ n, e n ≠ 0) : ¬ IsNoetherianRing R := by
  intro hN
  let s : ℕ →o Submodule R R :=
    ⟨fun n => { carrier := {x : R | ∀ i, n < i → x * e i = 0}
                add_mem' := fun {a b} ha hb i hi => by rw [add_mul, ha i hi, hb i hi, add_zero]
                zero_mem' := fun i _ => zero_mul _
                smul_mem' := fun c x hx i hi => by
                  rw [smul_eq_mul, mul_assoc, hx i hi, mul_zero] },
     fun m n hmn x hx i hi => hx i (lt_of_le_of_lt hmn hi)⟩
  obtain ⟨N, hN'⟩ := monotone_stabilizes_iff_noetherian.mpr hN s
  have h1 : e (N + 1) ∈ s (N + 1) := fun i hi => he.ortho (Nat.ne_of_lt hi)
  have h2 : e (N + 1) ∈ s N := (hN' (N + 1) (Nat.le_succ N)) ▸ h1
  have h3 := h2 (N + 1) (Nat.lt_succ_self N)
  rw [he.idem (N + 1)] at h3
  exact hne (N + 1) h3

/-- The `Rᵐᵒᵖ` form, phrased directly on `R`: an infinite orthogonal idempotent family in `R`
also witnesses non-Noetherianity of `Rᵐᵒᵖ` (orthogonality is already two-sided,
`e i * e j = e j * e i = 0`, so the opposite family `MulOpposite.op ∘ e` is orthogonal in
`Rᵐᵒᵖ` too). -/
theorem not_isNoetherianRing_op_of_orthogonalIdempotents {R : Type*} [Ring R] {e : ℕ → R}
    (he : OrthogonalIdempotents e) (hne : ∀ n, e n ≠ 0) : ¬ IsNoetherianRing Rᵐᵒᵖ :=
  not_isNoetherianRing_of_orthogonalIdempotents
    (R := Rᵐᵒᵖ) (e := fun n => MulOpposite.op (e n))
    ⟨fun n => MulOpposite.unop_injective (by
        simpa [MulOpposite.unop_mul, IsIdempotentElem] using he.idem n),
     fun i j hij => MulOpposite.unop_injective (by
        simpa [MulOpposite.unop_mul] using he.ortho hij.symm)⟩
    (fun n h => hne n (by simpa using congrArg MulOpposite.unop h))

end DartLean
