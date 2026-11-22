module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100846` — two-sided dual ∧ left semi-Noetherian ⟹ right semi-Artinian

This **strengthens** the rule as proposed, *commutative ∧ dual ∧ semi-Noetherian ⟹ semi-Artinian*
(`0:1 ∧ 2:91 ∧ 2:176 ⟹ 2:177`, recovered as `T_100846_comm`): commutativity is only used to make
the ring dual on both sides.

**Proof.**  For a left ideal `B` put `r(B) = {y | B y = 0}` (a right ideal, i.e. a left ideal of
`Rᵐᵒᵖ`), and for a right ideal `C` put `l(C) = {x | x C = 0}` (a left ideal).  Both maps reverse
inclusion.  Left dual says `l(r(B)) = B` for every left ideal `B`; right dual says `r(l(C)) = C`
for every right ideal `C`.  So `r` is an inclusion-reversing bijection from the lattice of left
ideals onto the lattice of right ideals, with inverse `l`.  It exchanges `0` and `R`, and turns a
maximal submodule `K ⊊ B` of a left ideal into a right ideal `r(B) ⊊ r(K)` with `r(K)/r(B)`
simple.  Hence "every nonzero left ideal has a maximal submodule" (left semi-Noetherian) is
equivalent to "every proper right ideal `C` has an over-ideal `C' ⊋ C` with `C'/C` simple", i.e.
every nonzero cyclic quotient of `R_R` has a minimal submodule (right semi-Artinian).  Both
directions hold (`P_176_left_iff_P_177_right`); the converse direction is already derivable
from DaRT's rules.

No literature source is known; the proof is this project's own.
-/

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

/-- **T_100846** (matching `T_100846/LOG.yaml`, side codes `2:91 ∧ 3:91 ∧ 2:176 ⟹ 3:177`):
*dual on both sides ∧ left semi-Noetherian ⟹ right semi-Artinian.* -/
@[dart_ring_theorem]
theorem T_100846 : P_91.left R ∧ P_91.right R ∧ P_176.left R → P_177.right R :=
  fun ⟨h91l, h91r, h176⟩ => (P_176_left_iff_P_177_right h91l h91r).mp h176

/-- **T_100846, mirror** (side codes `2:91 ∧ 3:91 ∧ 3:176 ⟹ 2:177`). -/
theorem T_100846_mirror : P_91.left R ∧ P_91.right R ∧ P_176.right R → P_177.left R := by
  rintro ⟨h91l, h91r, h176⟩
  have h := T_100846 (R := Rᵐᵒᵖ)
    ⟨h91r, P_91.well_defined (RingEquiv.opOp R) h91l, h176⟩
  exact P_177.well_defined (RingEquiv.opOp R).symm h

/-- **T_100846, commutative form** (the rule as first proposed, `0:1 ∧ 2:91 ∧ 2:176 ⟹ 2:177`):
*commutative ∧ dual ∧ semi-Noetherian ⟹ semi-Artinian.* -/
theorem T_100846_comm : P_1 R ∧ P_91.left R ∧ P_176.left R → P_177.left R := by
  rintro ⟨h1, h91, h176⟩
  have hc : IsMulCommutative R := h1
  exact (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
    (T_100846 ⟨h91, RingProperty.right_of_isMulCommutative hc h91, h176⟩)

end DartLean
