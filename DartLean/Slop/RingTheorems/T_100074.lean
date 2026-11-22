module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100074` — a semiprime ring with one-sided T-nilpotent radical is semiprimitive

**Citation** (`T_100074/CITE.yaml`): T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131, Springer (2001), Proposition (23.15), p. 341: a (left or right) T-nilpotent one-sided
ideal lies in the lower nilradical `Nil_*(R)`, which is `0` for a semiprime ring.

The statement is exactly the entry (side `3`, `T_100074`) with its mirror `T_100074_left`; no
generalization.  The proof is the direct one: if `0 ≠ x ∈ J`, semiprimeness gives `s₀` with
`z₁ = x s₀ x ≠ 0`, and iterating `z ↦ z s z` gives nonzero elements `zₙ = x a₁ ⋯ aₙ` with every
`aₖ = sₖ₋₁ zₖ₋₁ ∈ J`, contradicting T-nilpotence. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100074` (left-handed form): *semiprime ∧ left T-nilpotent radical ⟹
semiprimitive*. -/
theorem T_100074_left : P_11 R ∧ P_97.left R → P_6 R := by
  rintro ⟨hs, hT⟩
  change Ring.jacobson R = ⊥
  set J := Ring.jacobson R
  by_contra hne
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hstep : ∀ z : {z : R // z ≠ 0 ∧ z ∈ J}, ∃ r : R, (z : R) * r * z ≠ 0 := fun z => by
    by_contra h
    push Not at h
    exact z.property.1 (hs _ h)
  choose s hsz using hstep
  let next : {z : R // z ≠ 0 ∧ z ∈ J} → {z : R // z ≠ 0 ∧ z ∈ J} := fun z =>
    ⟨(z : R) * s z * z, hsz z, J.mul_mem_left _ z.property.2⟩
  let seq : ℕ → {z : R // z ≠ 0 ∧ z ∈ J} := fun n => next^[n] ⟨x, hx0, hxJ⟩
  have hseq : ∀ n, (seq (n + 1) : R) = (seq n : R) * (s (seq n) * seq n) := fun n => by
    simp only [seq, Function.iterate_succ_apply', next, mul_assoc]
  obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → R, f 0 = x ∧ ∀ k, f (k + 1) = s (seq k) * seq k :=
    ⟨fun k => Nat.casesOn k x fun k => s (seq k) * seq k, rfl, fun _ => rfl⟩
  have hfJ : ∀ i, f i ∈ J := by
    rintro (_ | k)
    · rw [hf0]; exact hxJ
    · rw [hfs]; exact J.mul_mem_left _ (seq k).property.2
  have hprod : ∀ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = seq n := by
    intro n
    induction n with
    | zero => simp [hf0, seq]
    | succ n ih =>
      rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      rw [ih, hfs, hseq]
  obtain ⟨n, hn⟩ := hT f hfJ
  exact (seq n).property.1 (by rw [← hprod n, hn])

/-- **T_100074** (DaRT side codes `0, 3 ⟹ 0`): *semiprime ∧ right T-nilpotent radical ⟹
semiprimitive*. -/
@[dart_ring_theorem]
theorem T_100074 : P_11 R ∧ P_97.right R → P_6 R := by
  rintro ⟨hs, hT⟩
  exact (P_6.symmetric_iff R).mpr (T_100074_left ⟨(P_11.symmetric_iff R).mp hs, hT⟩)

end DartLean
