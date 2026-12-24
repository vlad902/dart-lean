module

public import DartLean.Slop.Socle.SemiprimeMaxNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_102691` — countable ∧ semiprime ∧ left max ⟹ left nonsingular

**Statement.** *"ring is countable AND ring is semiprime AND ring is max ring on the left ===>
ring is nonsingular on the left"* (`T_102691/LOG.yaml`).  The `LOG.yaml` orientation is side
`2` (left) for the max-ring hypothesis and the nonsingular conclusion; `P_11` (semiprime) and
`P_149` (countable) are symmetric.

**Proof** (see `DartLean/Slop/Socle/SemiprimeMaxNonsingular.lean`).  Suppose
`x ≠ 0` lies in the left singular ideal `Z_l(R)`.  Starting from `p 0 = x`, a recursive step
using semiprimeness and essentiality of `l(p n)` produces `p (n+1) = p n * b n`, `h n` with
`h n * p n ≠ 0`, `h n * p (n+1) = 0`, and a descending sequence of two-sided ideals
`J (n+1) = span {h n * p n} ⊆ J n` with `b n ∈ J (n+1)`.  The direct limit
`K = lim→ (R --·b n--> R)` is nonzero (`p 0` survives) and satisfies `J m • K = K` for every
`m`.  Embed `K` into an injective module `E`, take the largest submodule `X ≤ E` divisible by
every `J m`, and let `X ↠ T` be a simple quotient (left max).  For each `n`, `h n * p n` acts
nontrivially on `T`, so choose `v n ∈ X` with `(h n * p n) • π (v n) ≠ 0`.  Extending the
independent family `e_i - b_i e_{i+1}` in the free module `ℕ →₀ R` along arbitrary subsets
`ε ⊆ ℕ` gives solutions `x_i^ε ∈ E` of `x_i^ε = ε_i v_i + b_i • x_{i+1}^ε`, which descend into
`X` by maximality.  Telescoping `p 0 • x_0^ε` and killing the remainder with `h n` at the first
index `n` where `ε, ε'` differ shows `ε ↦ π (x_0^ε)` is injective from `Set ℕ` into the simple
module `T`; since `T` is cyclic it embeds in the countable ring `R`, contradicting Cantor.

No published source is known; the proof is this project's own.
-/

/-- **T_102691** (side codes `0:11 ∧ 2:148 ∧ 0:149 ⟹ 2:73`): *semiprime ∧ left max ∧
countable ⟹ left nonsingular*. -/
@[dart_ring_theorem]
theorem T_102691 {R : Type u} [Ring R] : P_11 R ∧ P_148.left R ∧ P_149 R → P_73.left R := by
  rintro ⟨h11, hmax, hc⟩
  exact SemiprimeMaxNonsingular.P_73_left_of_P_11_of_P_148_left_of_P_149 h11 hmax hc

end DartLean
