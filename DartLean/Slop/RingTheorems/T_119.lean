module

public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Core half of DART `LOG_000119`: DCC on left annihilators forces orthogonal finiteness.

`P_90.left R` says every descending `ℕ`-chain of left annihilators `{a | ∀ x ∈ X, a * x = 0}`
has an index `n` with `f n ⊆ f (n + 1)`.

Suppose `e : ℕ → R` are pairwise-orthogonal nonzero idempotents. Put
`f n := l.ann (e '' {k | k < n})`, the left annihilator of the *initial segment*
`{e₀, …, eₙ₋₁}`. Those segments grow, so `f` descends, and every `f n` is a left annihilator by
construction. DCC yields `n` with `f n ⊆ f (n + 1)`. But `eₙ ∈ f n`, because `eₙ * eₖ = 0` for
every `k < n` (orthogonality, `n ≠ k`); so `eₙ ∈ f (n + 1)`, and taking `x := eₙ` there (note
`n < n + 1`) gives `eₙ * eₙ = 0`, i.e. `eₙ = 0` by idempotence — contradicting `eₙ ≠ 0`. -/
private theorem T_119_core (h : P_90.left R) : P_39 R := by
  rintro ⟨e, he, hne⟩
  set f : ℕ → Set R := fun n => {a : R | ∀ x ∈ e '' {k | k < n}, a * x = 0} with hfdef
  have hann : ∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0} := fun n =>
    ⟨e '' {k | k < n}, rfl⟩
  have hmono : ∀ n, f (n + 1) ⊆ f n := by
    intro n a ha x hx
    exact ha x (Set.image_mono (by intro k (hk : k < n); exact Nat.lt_succ_of_lt hk) hx)
  obtain ⟨n, hn⟩ := h f hann hmono
  -- `eₙ` left-annihilates the initial segment `{e₀, …, eₙ₋₁}`.
  have hmem : e n ∈ f n := by
    rintro x ⟨k, hk, rfl⟩
    exact he.ortho (Nat.ne_of_gt hk)
  -- ... hence also `{e₀, …, eₙ}`, which contains `eₙ` itself.
  have := hn hmem (e n) ⟨n, Nat.lt_succ_self n, rfl⟩
  exact hne n (by rw [← he.idem n]; exact this)

/-- DART `LOG_000119`: *"ring is DCC annihilator on the left **or** right `===>` ring is
orthogonally finite."*

DART gives the hypothesis `PROP_000090` side code `4`, i.e. the *disjunction* of the two one-sided
readings, and the conclusion `PROP_000039` side code `0` (recorded `symmetric: true`). Since `P_90`
is a plain `RingProperty`, the disjunction is spelled `P_90.left R ∨ P_90.right R`.

The right case reduces to the left one: `P_90.right R` is by definition `P_90.left Rᵐᵒᵖ`, so
`T_119_core` at `Rᵐᵒᵖ` gives `P_39 Rᵐᵒᵖ`, which transports back along
`SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T_119 : (P_90.left R ∨ P_90.right R) → P_39 R := by
  rintro (h | h)
  · exact T_119_core h
  · exact (P_39.symmetric_iff R).mpr (T_119_core (R := Rᵐᵒᵖ) h)

end DartLean
