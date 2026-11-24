module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

/-! # Ore equations for the triangular-ring witness

The scalar refutation and the matrix denominator calculation use the same
triangular multiplication. The hypotheses below express the needed diagonal
denominator choices and the solvability of the off-diagonal equation.
-/

namespace DartLean.Triangular

open MulOpposite

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

private theorem mk_eq_zero_iff {a : A} {b : B} {m : M} :
    mk a b m = 0 ↔ a = 0 ∧ b = 0 ∧ m = 0 := by
  rw [← mk_zero_zero_zero (A := A) (B := B) (N := M), mk_eq_mk_iff]

/-- Purely off-diagonal test elements detect left injectivity of the upper entry. -/
theorem upper_injective_of_regular {a : A} {b : B} {m : M}
    (h : mk a b m ∈ nonZeroDivisors _) :
    Function.Injective (fun x : M ↦ a • x) := by
  have hker : ∀ x : M, a • x = 0 → x = 0 := by
    intro x hx
    apply off_eq_zero_iff (A := A) (B := B) |>.mp
    apply (mem_nonZeroDivisors_iff.mp h).1
    simp [off, mk_mul_mk, hx]
  intro x y hxy
  apply sub_eq_zero.mp
  exact hker _ (by simpa only [smul_sub, sub_eq_zero] using hxy)

/-- Purely off-diagonal test elements detect right injectivity of the lower entry. -/
theorem lower_injective_of_regular {a : A} {b : B} {m : M}
    (h : mk a b m ∈ nonZeroDivisors _) :
    Function.Injective (fun x : M ↦ op b • x) := by
  have hker : ∀ x : M, op b • x = 0 → x = 0 := by
    intro x hx
    apply off_eq_zero_iff (A := A) (B := B) |>.mp
    apply (mem_nonZeroDivisors_iff.mp h).2
    simp [off, mk_mul_mk, hx]
  intro x y hxy
  apply sub_eq_zero.mp
  exact hker _ (by simpa only [smul_sub, sub_eq_zero] using hxy)

/-- Regular diagonal entries and injective actions on the bimodule give a regular
triangular element with any off-diagonal entry. -/
theorem regular_mk {a : A} {b : B} (m : M)
    (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors B)
    (hleft : Function.Injective (fun x : M ↦ a • x))
    (hright : Function.Injective (fun x : M ↦ op b • x)) :
    mk a b m ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff] at ha hb ⊢
  constructor
  · intro z hz
    rw [← mk_fst_snd z, mk_mul_mk, mk_eq_zero_iff] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hz
    have hz₁ := ha.1 _ h₁
    have hz₂ := hb.1 _ h₂
    have hz₃ : z.snd.val = 0 := hleft (by simpa [hz₂] using h₃)
    rw [← mk_fst_snd z, mk_eq_zero_iff]
    exact ⟨hz₁, hz₂, hz₃⟩
  · intro z hz
    rw [← mk_fst_snd z, mk_mul_mk, mk_eq_zero_iff] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hz
    have hz₁ := ha.2 _ h₁
    have hz₂ := hb.2 _ h₂
    have hz₃ : z.snd.val = 0 := hright (by simpa [hz₁] using h₃)
    rw [← mk_fst_snd z, mk_eq_zero_iff]
    exact ⟨hz₁, hz₂, hz₃⟩

/-- An off-diagonal element outside the image of right multiplication by a regular
lower entry obstructs left Ore when the upper entry of every denominator is a unit. -/
theorem not_ore_of_off_diagonal {t : B} {x : M}
    (ht : mk (1 : A) t (0 : M) ∈ nonZeroDivisors _)
    (hunit : ∀ s : nonZeroDivisors (Triangular A B M), IsUnit s.val.fst.1)
    (hx : ∀ y : M, op t • y ≠ x) :
    ¬ P_94.left (Triangular A B M) := by
  rintro ⟨hOre⟩
  let _ := hOre
  let s : nonZeroDivisors (Triangular A B M) := ⟨_, ht⟩
  obtain ⟨r', s', h⟩ := OreLocalization.oreCondition (off x : Triangular A B M) s
  have heq : s'.val.fst.1 • x = op t • r'.snd.val := by
    change s'.val * off x = r' * mk 1 t 0 at h
    rw [← mk_fst_snd s'.val, ← mk_fst_snd r', off, mk_mul_mk, mk_mul_mk,
      mk_eq_mk_iff] at h
    simpa using h.2.2
  obtain ⟨u, hu⟩ := hunit s'
  apply hx ((↑u⁻¹ : A) • r'.snd.val)
  rw [← smul_comm, ← heq, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- Solve the two diagonal Ore equations first and then clear the off-diagonal
difference by a second upper denominator. -/
theorem ore_of_diagonal_clearing
    (D : Submonoid A)
    (upper : ∀ a : A, a ∈ D → a ∈ nonZeroDivisors A ∧
      Function.Injective (fun x : M ↦ a • x))
    (denominators : ∀ (a : A) (b : B) (m : M), mk a b m ∈ nonZeroDivisors _ → a ∈ D)
    (clearUpper : ∀ a g : A, g ∈ D → ∃ d ∈ D, ∃ a', d * a = a' * g)
    (clearLower : ∀ (g : A) (t : B) (u : M), mk g t u ∈ nonZeroDivisors _ →
      ∃ v : B, v ∈ nonZeroDivisors B ∧ Function.Injective (fun x : M ↦ op v • x) ∧
        ∀ b : B, ∃ b', v * b = b' * t)
    (clearOff : ∀ (g : A) (t : B) (u : M), mk g t u ∈ nonZeroDivisors _ →
      ∀ w : M, ∃ d ∈ D, ∃ w', d • w = op t • w') :
    P_94.left (Triangular A B M) := by
  refine ⟨T_254Aux.oreSetOfExists fun r s ↦ ?_⟩
  let g := s.val.fst.1
  let t := s.val.fst.2
  let u := s.val.snd.val
  have hs : mk g t u ∈ nonZeroDivisors _ := by
    simpa only [g, t, u, mk_fst_snd] using s.property
  obtain ⟨d, hd, a', ha'⟩ := clearUpper r.fst.1 g (denominators g t u hs)
  obtain ⟨v, hv, hvinj, hb⟩ := clearLower g t u hs
  obtain ⟨b', hb'⟩ := hb r.fst.2
  obtain ⟨c, hc, w', hw⟩ := clearOff g t u hs (d • r.snd.val - a' • u)
  obtain ⟨hcd, hcdinj⟩ := upper _ (D.mul_mem hc hd)
  refine ⟨⟨mk (c * d) v 0, regular_mk 0 hcd hv hcdinj hvinj⟩, mk (c * a') b' w', ?_⟩
  change mk (c * d) v 0 * r = mk (c * a') b' w' * s.val
  rw [← mk_fst_snd r, ← mk_fst_snd s.val, mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
  refine ⟨?_, hb', ?_⟩
  · rw [mul_assoc, ha', ← mul_assoc]
  · rw [smul_sub, sub_eq_iff_eq_add] at hw
    simpa only [mul_smul, smul_zero, add_zero, zero_add, g, t, u, add_comm] using hw

end DartLean.Triangular
