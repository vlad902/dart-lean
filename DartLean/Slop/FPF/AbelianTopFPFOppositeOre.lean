module

public import DartLean.Slop.FPF.AbelianTopFPFOre
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Opposite-handed Ore condition for FPF rings with abelian exchange top -/

namespace DartLean.AbelianTopFPF

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The graph relation `a*x = s*y` has a left unimodular solution when `s` has zero
left annihilator. The graph quotient is faithful because the first coordinate embeds. -/
private theorem exists_graph_pair
    (hex : IsExchange (R ⧸ Ring.jacobson R)) (hab : IsAbelianRing (R ⧸ Ring.jacobson R))
    (h79 : P_79.{u}.left R) (a s : R) (hs : ∀ z, z * s = 0 → z = 0) :
    ∃ x y b c : R, a * x = s * y ∧ b * x + c * y = 1 := by
  set K : Submodule R (R × R) := R ∙ ((a, -s) : R × R)
  set mk : R × R →ₗ[R] (R × R) ⧸ K := K.mkQ
  have hinj : ∀ r : R, mk (r, 0) = 0 → r = 0 := by
    intro r hr
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hr
    obtain ⟨z, hz⟩ := hr
    have hzs : z * s = 0 := by simpa using congrArg Prod.snd hz
    simpa [hs z hzs] using (congrArg Prod.fst hz).symm
  have : FaithfulSMul R ((R × R) ⧸ K) := ⟨fun {r₁ r₂} h => by
    have h' := h (mk (1, 0))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at h'
    exact sub_eq_zero.mp (hinj _ (by simpa using h'))⟩
  obtain ⟨F, w, hw⟩ := exists_eq_one hex hab h79 ((R × R) ⧸ K)
  obtain ⟨⟨b, c⟩, hbc⟩ := Submodule.mkQ_surjective K w
  let x := F (mk (1, 0))
  let y := F (mk (0, 1))
  have hF (b c : R) : F (mk (b, c)) = b * x + c * y := by
    change (F ∘ₗ mk) (b, c) = b • x + c • y
    rw [show (b, c) = b • ((1, 0) : R × R) + c • ((0, 1) : R × R) by simp,
      map_add, map_smul, map_smul]
    rfl
  have hz : mk (a, -s) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
    (Submodule.mem_span_singleton_self _)
  have ha := hF a (-s)
  rw [hz, map_zero, neg_mul, ← sub_eq_add_neg] at ha
  exact ⟨x, y, b, c, sub_eq_zero.mp ha.symm, (hF b c).symm.trans (by rw [hbc, hw])⟩

private theorem exists_right_ore
    (hex : IsExchange (R ⧸ Ring.jacobson R)) (hab : IsAbelianRing (R ⧸ Ring.jacobson R))
    (h79 : P_79.{u}.left R) (a s : R) (hs : s ∈ nonZeroDivisors R) :
    ∃ x ∈ nonZeroDivisors R, ∃ y, a * x = s * y := by
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp hs
  obtain ⟨x, y, b, c, hxy, hbc⟩ := exists_graph_pair hex hab h79 a s hsL
  have hsr : IsStableRange1 R :=
    isStableRange1_of_quotient_jacobson (AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing hex hab)
  obtain ⟨t₀, ht₀⟩ := hsr x (c * y) b hbc
  let t := t₀ * c
  obtain ⟨w, hw⟩ : IsUnit (x + t * y) := by simpa [t, mul_assoc] using ht₀
  let d := s + a * t
  let u := y * (↑w⁻¹ : R)
  let v := 1 - u * t
  have ha : a = d * u := by
    have h : a * (w : R) = d * y := by rw [hw, mul_add, hxy]; simp [d, add_mul, mul_assoc]
    calc
      a = (a * (w : R)) * (↑w⁻¹ : R) := by simp [mul_assoc]
      _ = d * u := by rw [h, mul_assoc]
  have hs' : s = d * v := by
    dsimp [v]
    rw [mul_sub, mul_one, ← mul_assoc, ← ha]
    simp [d]
  have hv : ∀ z : R, z * v = 0 → z = 0 := by
    intro z hz
    let N : Submodule R R := R ∙ z
    have hd : ∀ r : R, r * d = 0 → r = 0 := by
      intro r hr
      exact hsL r (by rw [hs', ← mul_assoc, hr, zero_mul])
    refine eq_zero_of_inf hex hab h79 N hd (fun r hr => ?_) z
      (Submodule.mem_span_singleton_self z)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
    have hrs : r * s = 0 := by
      rw [hs', ← mul_assoc, ← hk, smul_eq_mul, mul_assoc, hz, mul_zero]
    rw [hsL r hrs, zero_mul]
  have hx : x = (1 - t * u) * (w : R) := by
    rw [sub_mul, one_mul, mul_assoc t, show u * (w : R) = y by simp [u, mul_assoc], hw]
    simp
  refine ⟨x, mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩, y, hxy⟩
  · intro z hz
    have hyz : y * z = 0 := hsR _ (by rw [← mul_assoc, ← hxy, mul_assoc, hz, mul_zero])
    exact w.isUnit.mul_right_eq_zero.mp (by rw [hw, add_mul, mul_assoc, hz, hyz, mul_zero, add_zero])
  · intro z hz
    have hz' : z * (1 - t * u) = 0 := w.isUnit.mul_left_eq_zero.mp
      (by rwa [mul_assoc, ← hx])
    have hzt : z * t = 0 := hv _ (by
      rw [show (z * t) * v = (z * (1 - t * u)) * t by dsimp [v]; noncomm_ring, hz', zero_mul])
    rwa [mul_sub, mul_one, ← mul_assoc, hzt, zero_mul, sub_zero] at hz'

/-- Left FPF with abelian exchange top implies right Ore. -/
theorem P_94_right_of_left_FPF
    (hex : IsExchange (R ⧸ Ring.jacobson R)) (hab : IsAbelianRing (R ⧸ Ring.jacobson R))
    (h79 : P_79.{u}.left R) : P_94.right R := by
  have hop (x : Rᵐᵒᵖ) : x ∈ nonZeroDivisors Rᵐᵒᵖ ↔ x.unop ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff, mem_nonZeroDivisors_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun y hy => op_injective (h₂ (op y) (unop_injective hy)),
        fun y hy => op_injective (h₁ (op y) (unop_injective hy))⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun y hy => unop_injective (h₂ y.unop (by simpa using congrArg unop hy)),
        fun y hy => unop_injective (h₁ y.unop (by simpa using congrArg unop hy))⟩
  choose x hx y hy using exists_right_ore hex hab h79
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : Rᵐᵒᵖ) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ op (y r.unop s.val.unop ((hop s).mp s.property))
    oreDenom := fun r s ↦ ⟨op (x r.unop s.val.unop ((hop s).mp s.property)),
      (hop _).mpr (hx r.unop s.val.unop ((hop s).mp s.property))⟩
    ore_eq := fun r s ↦ unop_injective (hy r.unop s.val.unop ((hop s).mp s.property)) }⟩

/-- With abelian exchange top, left FPF implies the Ore condition on both sides. -/
theorem P_94_both_of_left_FPF
    (hex : IsExchange (R ⧸ Ring.jacobson R)) (hab : IsAbelianRing (R ⧸ Ring.jacobson R))
    (h79 : P_79.{u}.left R) : P_94.left R ∧ P_94.right R :=
  ⟨P_94_left hex hab h79, P_94_right_of_left_FPF hex hab h79⟩

end DartLean.AbelianTopFPF
