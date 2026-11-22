module

public import DartLean.Slop.FreeAlgebra.WeakAlgorithm
public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir

@[expose] public section

/-!
# The weak algorithm from right transductions

This is the abstract form of P. M. Cohn's proof that a ring with a monomial right `K`-basis
satisfies the weak algorithm (*Free Ideal Rings and Localization in General Rings*, CUP 2006,
Cohn 2006, Theorem 2.5.1 (c) ⇒ (a), Corollary 2.5.2, Theorem 2.5.4).

Cohn's argument uses only the following data, for each nonzero `x` of degree `r`: an additive
map `τ` (the *right transduction* at a word of length `r` that occurs in `x` with nonzero
coefficient) such that

* `v (τ z) + r ≤ v z` for all `z`;
* `v (τ (z y) - τ z · y) < v y` for `y ≠ 0` (Cohn's congruence (2));
* `τ x` is a unit whose inverse has degree `≤ 0` (the leading coefficient).

`Filtration.hasWeakAlgorithm_of_transductions` states that these conditions give the weak
algorithm, in the repository's left-handed convention (`DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean`).
This is the same side on which `FA.hasWeakAlgorithm_filtration`
(`DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean`) proves it: Cohn gets the *left* weak algorithm from
*right* transductions. That file's proof is the special case of the free algebra. The general form
is used for tensor rings over skew fields (`DartLean/Slop/FreeAlgebra/TensorRing.lean`).
-/

namespace DartLean

universe u

namespace Filtration

variable {R : Type u} [Ring R] (v : Filtration R)

theorem deg_mul_le_of_deg_le_zero {β : R} (hβ : v.deg β ≤ 0) (z : R) :
    v.deg (β * z) ≤ v.deg z := by
  refine le_trans (v.deg_mul_le β z) ?_
  calc v.deg β + v.deg z ≤ 0 + v.deg z := add_le_add hβ le_rfl
    _ = v.deg z := zero_add _

/-- **The weak algorithm from right transductions** (Cohn 2006 Theorem 2.5.1
(c) ⇒ (a), abstracted). -/
theorem hasWeakAlgorithm_of_transductions
    (h : ∀ x : R, x ≠ 0 → ∃ (τ : R →+ R) (r : ℕ) (α β : R),
      v.deg x = r ∧ τ x = α ∧ β * α = 1 ∧ v.deg β ≤ 0 ∧
      (∀ z, v.deg (τ z) + r ≤ v.deg z) ∧
      (∀ z y, y ≠ 0 → v.deg (τ (z * y) - τ z * y) < v.deg y)) :
    v.HasWeakAlgorithm := by
  classical
  intro ι _ u hdep w hwinj hwref
  rcases hdep with ⟨i0, hi0⟩ | ⟨c, hlt⟩
  · exact ⟨i0, Or.inl hi0⟩
  set d : WithBot ℕ := Finset.univ.sup fun i => v.deg (c i) + v.deg (u i) with hd
  have hdbot : (⊥ : WithBot ℕ) < d := lt_of_le_of_lt bot_le hlt
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset ι) with he | h
    · rw [hd, he, Finset.sup_empty] at hdbot
      exact absurd hdbot (lt_irrefl _)
    · exact h
  set S : Finset ι := {i ∈ Finset.univ | v.deg (c i) + v.deg (u i) = d} with hSdef
  have hSmem : ∀ i ∈ S, v.deg (c i) + v.deg (u i) = d := by
    intro i hi
    simpa [hSdef] using hi
  have hSle : ∀ i, v.deg (c i) + v.deg (u i) ≤ d := fun i =>
    Finset.le_sup (f := fun i => v.deg (c i) + v.deg (u i)) (Finset.mem_univ i)
  have hSne : S.Nonempty := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne fun i => v.deg (c i) + v.deg (u i)
    exact ⟨i, by simp [hSdef, hd, ← hi]⟩
  have hltS : v.deg (∑ i ∈ S, c i * u i) < d := by
    have hsplit : ∑ i ∈ S, c i * u i
        = (∑ i, c i * u i) - ∑ i ∈ Finset.univ \ S, c i * u i := by
      rw [eq_sub_iff_add_eq, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have hout : v.deg (∑ i ∈ Finset.univ \ S, c i * u i) < d := by
      refine lt_of_le_of_lt (v.deg_sum_le (Finset.univ \ S) _) ?_
      rw [Finset.sup_lt_iff hdbot]
      intro i hi
      refine lt_of_le_of_lt (v.deg_mul_le (c i) (u i)) ?_
      refine lt_of_le_of_ne (hSle i) fun heq => ?_
      exact absurd (by simp [hSdef, heq]) (Finset.mem_sdiff.1 hi).2
    rw [hsplit]
    exact lt_of_le_of_lt (v.deg_sub_le _ _) (max_lt hlt hout)
  set M : WithBot ℕ := S.sup fun i => v.deg (u i) with hM
  set S' : Finset ι := {i ∈ S | v.deg (u i) = M} with hS'def
  have hS'ne : S'.Nonempty := by
    obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup S hSne fun i => v.deg (u i)
    exact ⟨i, by simp [hS'def, hi, hM, ← hiM]⟩
  obtain ⟨i₀, hi₀S', hi₀max⟩ := Finset.exists_max_image S' w hS'ne
  have hi₀mem : i₀ ∈ S ∧ v.deg (u i₀) = M := by
    have hmem := hi₀S'
    rw [hS'def, Finset.mem_filter] at hmem
    exact hmem
  have hi₀S : i₀ ∈ S := hi₀mem.1
  have hi₀M : v.deg (u i₀) = M := hi₀mem.2
  have hwlt : ∀ i ∈ S, i ≠ i₀ → w i < w i₀ := by
    intro i hi hne'
    rcases lt_or_eq_of_le (Finset.le_sup (f := fun i => v.deg (u i)) hi : v.deg (u i) ≤ M)
      with h | h
    · exact hwref i i₀ (hi₀M ▸ h)
    · have hiS' : i ∈ S' := by
        rw [hS'def, Finset.mem_filter]
        exact ⟨hi, h.trans hM.symm⟩
      exact lt_of_le_of_ne (hi₀max i hiS') fun he => hne' (hwinj he)
  have hd₀ : v.deg (c i₀) + v.deg (u i₀) = d := hSmem i₀ hi₀S
  have hci₀ : c i₀ ≠ 0 := by
    intro h0
    rw [h0, v.deg_zero] at hd₀
    simp only [WithBot.bot_add] at hd₀
    exact absurd hd₀ hdbot.ne
  have hui₀ : u i₀ ≠ 0 := by
    intro h0
    rw [h0, v.deg_zero] at hd₀
    simp only [WithBot.add_bot] at hd₀
    exact absurd hd₀ hdbot.ne
  have hSu : ∀ i ∈ S, u i ≠ 0 := by
    intro i hi h0
    have := hSmem i hi
    rw [h0, v.deg_zero] at this
    simp only [WithBot.add_bot] at this
    exact absurd this hdbot.ne
  obtain ⟨τ, r, α, β, hWdeg, hτα, hβα, hβdeg, hτdeg, hτmul⟩ := h (c i₀) hci₀
  have hEi : ∀ i ∈ S, v.deg (τ (c i * u i) - τ (c i) * u i) < v.deg (u i₀) := by
    intro i hi
    refine lt_of_lt_of_le (hτmul (c i) (u i) (hSu i hi)) ?_
    rw [hi₀M]
    exact Finset.le_sup (f := fun i => v.deg (u i)) hi
  have hsum1 : τ (∑ i ∈ S, c i * u i)
      = (∑ i ∈ S, τ (c i) * u i) + ∑ i ∈ S, (τ (c i * u i) - τ (c i) * u i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by abel
  have hdr : d = v.deg (u i₀) + (r : WithBot ℕ) := by
    rw [← hd₀, hWdeg, add_comm]
  have hA : v.deg (τ (∑ i ∈ S, c i * u i)) < v.deg (u i₀) := by
    have h1 := hτdeg (∑ i ∈ S, c i * u i)
    have h2 : v.deg (∑ i ∈ S, c i * u i) < v.deg (u i₀) + (r : WithBot ℕ) := hdr ▸ hltS
    exact lt_of_add_lt_add_right (lt_of_le_of_lt h1 h2)
  have hbotu : (⊥ : WithBot ℕ) < v.deg (u i₀) := v.bot_lt_deg hui₀
  have hB : v.deg (∑ i ∈ S, (τ (c i * u i) - τ (c i) * u i)) < v.deg (u i₀) := by
    refine lt_of_le_of_lt (v.deg_sum_le S _) ?_
    rw [Finset.sup_lt_iff hbotu]
    exact hEi
  have hC : v.deg (∑ i ∈ S, τ (c i) * u i) < v.deg (u i₀) := by
    have heq : (∑ i ∈ S, τ (c i) * u i)
        = τ (∑ i ∈ S, c i * u i) - ∑ i ∈ S, (τ (c i * u i) - τ (c i) * u i) := by
      rw [hsum1]; abel
    rw [heq]
    exact lt_of_le_of_lt (v.deg_sub_le _ _) (max_lt hA hB)
  set T : R := ∑ i ∈ S.erase i₀, τ (c i) * u i with hTdef
  have hsplit0 : (∑ i ∈ S, τ (c i) * u i) = α * u i₀ + T := by
    rw [hTdef, ← Finset.add_sum_erase S _ hi₀S, hτα]
  refine ⟨i₀, Or.inr ⟨fun i => if i ∈ S.erase i₀ then -(β * τ (c i)) else 0, ?_, ?_⟩⟩
  · have hγ : (∑ i, (if i ∈ S.erase i₀ then -(β * τ (c i)) else 0)
        * (if w i < w i₀ then u i else 0)) = -(β * T) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S.erase i₀))
        (fun i _ hi => by rw [ite_eq_right hi, zero_mul])]
      rw [hTdef, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hwi : w i < w i₀ := hwlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [ite_eq_left hi, ite_eq_left hwi, neg_mul, mul_assoc]
    change v.deg (u i₀ - _) < v.deg (u i₀)
    rw [hγ, sub_neg_eq_add]
    have heq : u i₀ + β * T = β * (α * u i₀ + T) := by
      rw [mul_add, ← mul_assoc, hβα, one_mul]
    rw [heq, ← hsplit0]
    exact lt_of_le_of_lt (v.deg_mul_le_of_deg_le_zero hβdeg _) hC
  · intro i
    change v.deg (if i ∈ S.erase i₀ then -(β * τ (c i)) else 0)
      + v.deg (if w i < w i₀ then u i else 0) ≤ v.deg (u i₀)
    by_cases hi : i ∈ S.erase i₀
    · have hwi : w i < w i₀ := hwlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [ite_eq_left hi, ite_eq_left hwi, v.deg_neg]
      have h1 : v.deg (β * τ (c i)) ≤ v.deg (τ (c i)) := v.deg_mul_le_of_deg_le_zero hβdeg _
      refine le_trans (add_le_add h1 le_rfl) ?_
      refine DartLean.FA.le_of_add_le_add_right' (k := r) ?_
      calc v.deg (τ (c i)) + v.deg (u i) + (r : WithBot ℕ)
          = v.deg (τ (c i)) + (r : WithBot ℕ) + v.deg (u i) := by
            rw [add_right_comm]
        _ ≤ v.deg (c i) + v.deg (u i) := add_le_add (hτdeg (c i)) le_rfl
        _ = d := hSmem i (Finset.mem_of_mem_erase hi)
        _ = v.deg (u i₀) + (r : WithBot ℕ) := hdr
    · rw [ite_eq_right hi, v.deg_zero]
      simp

end Filtration

end DartLean
