module

public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.RingProperties.P_12.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000400`: "ring is periodic ===> ring is strongly regular".

`P_151` (periodic) is `∀ x, ∃ n, 1 < n ∧ x ^ n = x`; `P_12` (strongly regular) is the conjunction
of von Neumann regularity (`∀ a, ∃ x, a = a * x * a`) and `IsReduced R`.

Both halves fall out of the periodicity equation directly:

* **Regularity.** From `a ^ n = a` with `n ≥ 2`, take `x := a ^ (n - 2)`; then
  `a * a ^ (n - 2) * a = a ^ (n - 2 + 2) = a ^ n = a`. The degenerate case `n = 2` is fine:
  `a ^ 0 = 1` and `a * 1 * a = a ^ 2 = a`.
* **Reducedness.** Iterating `a ^ n = a` gives `a ^ (n ^ m) = a` for every `m`
  (`a ^ (n ^ (m+1)) = (a ^ (n ^ m)) ^ n = a ^ n = a`). If `a ^ k = 0`, pick `m := k`; since
  `n ≥ 2` we have `k < n ^ k`, so `a = a ^ (n ^ k) = a ^ (n ^ k - k) * a ^ k = 0`.

Handedness: both properties are `SymmetricRingProperty`, so there is nothing one-sided to choose;
the argument is elementwise and never uses commutativity. (Note that periodic rings *are*
commutative by Jacobson's theorem — DART's `LOG_000401` — but that deep fact is not needed here.)

The statement holds in the zero ring as well (where everything is trivially true). -/
@[dart_ring_theorem]
theorem T_400 : P_151 R → P_12 R := by
  dsimp [P_151, P_12]
  intro h
  refine ⟨fun a ↦ ?_, ?_⟩
  · obtain ⟨n, hn, hna⟩ := h a
    refine ⟨a ^ (n - 2), ?_⟩
    have hk : n - 2 + 2 = n := by omega
    calc a = a ^ n := hna.symm
      _ = a ^ (n - 2 + 2) := by rw [hk]
      _ = a ^ (n - 2 + 1) * a := by rw [← pow_succ]
      _ = a * a ^ (n - 2) * a := by rw [pow_succ']
  · constructor
    rintro a ⟨k, hk⟩
    obtain ⟨n, hn, hna⟩ := h a
    have key : ∀ m : ℕ, a ^ (n ^ m) = a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.pow_succ, pow_mul, ih, hna]
    have hkk : k ≤ n ^ k := le_of_lt (Nat.lt_pow_self hn)
    calc a = a ^ (n ^ k) := (key k).symm
      _ = a ^ (n ^ k - k + k) := by rw [Nat.sub_add_cancel hkk]
      _ = a ^ (n ^ k - k) * a ^ k := by rw [pow_add]
      _ = 0 := by rw [hk, mul_zero]

end DartLean
