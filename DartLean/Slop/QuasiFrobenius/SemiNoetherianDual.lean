module

public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Semi-Noetherian and semi-Artinian conditions under annihilator duality -/

section Lattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- An inclusion-reversing involution between two complete lattices exchanges the
"semi-Noetherian" condition (every nonzero element has a lower cover) with the "semi-Artinian"
condition (every non-top element has an upper cover). -/
theorem semiNoetherian_iff_semiArtinian_of_antitone (φ : α → β) (ψ : β → α)
    (hφ : Antitone φ) (hψ : Antitone ψ) (h1 : ∀ a, ψ (φ a) = a) (h2 : ∀ b, φ (ψ b) = b) :
    (∀ N : α, N ≠ ⊥ → ∃ M, M ≤ N ∧ M ≠ N ∧ ∀ M', M ≤ M' → M' ≤ N → M' = M ∨ M' = N) ↔
      (∀ N : β, N ≠ ⊤ → ∃ M, N ≤ M ∧ M ≠ N ∧ ∀ M', N ≤ M' → M' ≤ M → M' = N ∨ M' = M) := by
  have hφbot : φ ⊥ = ⊤ := top_le_iff.mp (h2 ⊤ ▸ hφ bot_le)
  have hψtop : ψ ⊤ = ⊥ := le_bot_iff.mp (h1 ⊥ ▸ hψ le_top)
  constructor
  · intro hSN C hC
    have hB : ψ C ≠ ⊥ := fun h => hC (by rw [← h2 C, h, hφbot])
    obtain ⟨K, hKB, hKne, hmax⟩ := hSN (ψ C) hB
    refine ⟨φ K, ?_, ?_, ?_⟩
    · rw [← h2 C]; exact hφ hKB
    · intro h; apply hKne; rw [← h1 K, h]
    · intro M' h1' h2'
      have ha : K ≤ ψ M' := by rw [← h1 K]; exact hψ h2'
      have hb : ψ M' ≤ ψ C := hψ h1'
      rcases hmax _ ha hb with h | h
      · right; rw [← h2 M', h]
      · left; rw [← h2 M', h, h2]
  · intro hSA B hB
    have hC : φ B ≠ ⊤ := fun h => hB (by rw [← h1 B, h, hψtop])
    obtain ⟨M, hCM, hMne, hmin⟩ := hSA (φ B) hC
    refine ⟨ψ M, ?_, ?_, ?_⟩
    · rw [← h1 B]; exact hψ hCM
    · intro h; apply hMne; rw [← h2 M, h]
    · intro K' h1' h2'
      have ha : φ B ≤ φ K' := hφ h2'
      have hb : φ K' ≤ M := by rw [← h2 M]; exact hφ h1'
      rcases hmin _ ha hb with h | h
      · right; rw [← h1 K', h, h1]
      · left; rw [← h1 K', h]

end Lattice

section Annihilators

variable {R : Type u} [Ring R]

/-- The right annihilator of a left ideal, as a left ideal of `Rᵐᵒᵖ` (= a right ideal of `R`). -/
def rAnnOp (B : Ideal R) : Ideal Rᵐᵒᵖ where
  carrier := {y | ∀ b ∈ B, b * unop y = 0}
  zero_mem' b _ := by simp
  add_mem' {x y} hx hy b hb := by simp [mul_add, hx b hb, hy b hb]
  smul_mem' c y hy b hb := by
    change b * (unop y * unop c) = 0
    rw [← mul_assoc, hy b hb, zero_mul]

/-- The left annihilator of a right ideal (given as a left ideal of `Rᵐᵒᵖ`), as a left ideal. -/
def lAnnOp (C : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {x | ∀ c ∈ C, x * unop c = 0}
  zero_mem' c _ := by simp
  add_mem' {x y} hx hy c hc := by simp [add_mul, hx c hc, hy c hc]
  smul_mem' r x hx c hc := by
    change r * x * unop c = 0
    rw [mul_assoc, hx c hc, mul_zero]

theorem rAnnOp_antitone : Antitone (rAnnOp (R := R)) :=
  fun _ _ h _ hy b hb => hy b (h hb)

theorem lAnnOp_antitone : Antitone (lAnnOp (R := R)) :=
  fun _ _ h _ hx c hc => hx c (h hc)

/-- Left duality is `l(r(B)) = B`. -/
theorem lAnnOp_rAnnOp (h : P_91.left R) (B : Ideal R) : lAnnOp (rAnnOp B) = B := by
  ext x
  have hB := Set.ext_iff.mp (h B) x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at hB
  rw [← hB]
  exact ⟨fun hx y hy => hx (op y) hy, fun hx c hc => hx (unop c) hc⟩

/-- Right duality is `r(l(C)) = C`. -/
theorem rAnnOp_lAnnOp (h : P_91.right R) (C : Ideal Rᵐᵒᵖ) : rAnnOp (lAnnOp C) = C := by
  ext x
  have hC := Set.ext_iff.mp (h C) x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at hC
  rw [← hC]
  constructor
  · intro hx y hy
    apply unop_injective
    exact hx (unop y) fun c hc => congrArg unop (hy c hc)
  · intro hx b hb
    exact congrArg unop (hx (op b) fun c hc => unop_injective (hb c hc))

end Annihilators

variable {R : Type u} [Ring R]

/-- **In a ring dual on both sides, left semi-Noetherian ⟺ right semi-Artinian.** -/
theorem P_176_left_iff_P_177_right (h91l : P_91.left R) (h91r : P_91.right R) :
    P_176.left R ↔ P_177.right R :=
  semiNoetherian_iff_semiArtinian_of_antitone rAnnOp lAnnOp rAnnOp_antitone lAnnOp_antitone
    (lAnnOp_rAnnOp h91l) (rAnnOp_lAnnOp h91r)

end DartLean
