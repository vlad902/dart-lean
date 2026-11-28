module

public import DartLean.Slop.RingProperties.P_97.Def
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Finite radical alphabets under T-nilpotence -/

@[expose] public section

namespace DartLean.FPFRadicalOre

/-- A fixed finite alphabet in an index-order T-nilpotent radical has a bound
on the length of its nonzero words. -/
theorem exists_word_bound {R : Type*} [Ring R] (hT : P_97.left R)
    (S : Finset R) (hS : ∀ s ∈ S, s ∈ Ring.jacobson R) :
    ∃ n : ℕ, ∀ xs : List R, xs.length = n → (∀ x ∈ xs, x ∈ S) → xs.prod = 0 := by
  classical
  let Productive (p : R) := ∀ n : ℕ, ∃ xs : List R, xs.length = n ∧
    (∀ x ∈ xs, x ∈ S) ∧ p * xs.prod ≠ 0
  by_contra hc
  push Not at hc
  have hp₀ : Productive 1 := by
    intro n
    obtain ⟨xs, hn, hm, hne⟩ := hc n
    exact ⟨xs, hn, hm, by simpa using hne⟩
  have extend (p : R) (hp : Productive p) :
      ∃ s ∈ S, Productive (p * s) := by
    by_contra hf
    push Not at hf
    have bound (s : S) : ∃ n : ℕ, ∀ xs : List R, xs.length = n →
        (∀ x ∈ xs, x ∈ S) → (p * s.val) * xs.prod = 0 := by
      have hb := hf s.val s.property
      dsimp [Productive] at hb
      push Not at hb
      exact hb
    choose len hlen using bound
    let N := ∑ s : S, len s
    obtain ⟨xs, hn, hmem, hne⟩ := hp (N + 1)
    cases xs with
    | nil => simp at hn
    | cons s xs =>
      let a : S := ⟨s, hmem s List.mem_cons_self⟩
      have hle : len a ≤ xs.length := by
        have hN : len a ≤ N := Finset.single_le_sum (fun i _ => Nat.zero_le (len i))
          (Finset.mem_univ a)
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        exact hn ▸ hN
      have ht := hlen a (xs.take (len a))
        (by simp [List.length_take, Nat.min_eq_left hle])
        (fun x hx => hmem x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
      apply hne
      rw [List.prod_cons, ← mul_assoc, ← List.prod_take_mul_prod_drop xs (len a), ← mul_assoc]
      change ((p * a.val) * (List.take (len a) xs).prod) * (List.drop (len a) xs).prod = 0
      rw [ht, zero_mul]
  let State := {p : R // Productive p}
  choose letter hletter hprod using fun q : State => extend q.val q.property
  let step (q : State) : State := ⟨q.val * letter q, hprod q⟩
  let seq (n : ℕ) := step^[n] ⟨1, hp₀⟩
  let coeff (n : ℕ) := letter (seq n)
  have hstep (n : ℕ) : (seq (n + 1)).val = (seq n).val * coeff n := by
    simp only [seq, Function.iterate_succ_apply', step, coeff]
  have heq (n : ℕ) : (seq n).val = (List.ofFn (fun i : Fin n => coeff i)).prod := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [hstep, ih, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      rfl
  obtain ⟨n, hn⟩ := hT coeff (fun i => hS _ (hletter (seq i)))
  obtain ⟨_, hm, _, hne⟩ := (seq (n + 1)).property 0
  have hz : (seq (n + 1)).val = 0 := (heq _).trans hn
  exact hne (by rw [hz, zero_mul])

end DartLean.FPFRadicalOre
