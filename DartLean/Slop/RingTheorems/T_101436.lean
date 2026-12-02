module

public import DartLean.Slop.FPF.FPFExchangeBezoutHelpers
public import DartLean.Slop.RingTheorems.T_240
public import DartLean.Slop.RingTheorems.T_99

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime exchange FPF rings have stable range one

The Pierce stalks of a semiprime left FPF ring have finite uniform dimension
by Burgess's structure theorem, as formalized in `FPFExchBez.stalk_ok`
in the exchange case. Each exchange stalk is therefore semiperfect.
Central idempotents patch the stalkwise stable range witnesses.
The final implication uses the patching argument below.
-/

open FPFExchBez FPFSemiprimeOre MaxLeftQuotientRing

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101436 : P_11 R ∧ P_47 R ∧ P_79.{u}.left R → P_27 R := by
  rintro ⟨hsp, hex, hfpf⟩ a b x hx
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  let E : Set (Subring.center R) :=
    {z | z * z = z ∧ ∃ y v : R, v * (a + y * b) * z = ↑z ∧ (a + y * b) * v * z = ↑z}
  have hE : (1 : Subring.center R) ∈ E := by
    refine one_mem_of_local E (fun _ hz => hz.1) ⟨by simp, 0, 0, by simp, by simp⟩ ?_ ?_
    · rintro z₁ ⟨h₁, y₁, v₁, e₁, e₁'⟩ z₂ ⟨h₂, y₂, v₂, e₂, e₂'⟩
      obtain ⟨hW, hZW, hJ⟩ := join_pieces h₁ h₂
      let w := z₂ * (1 - z₁)
      have hz2w : (z₂ : R) * (w : R) = ↑w := by
        change (z₂ : R) * ↑(z₂ * (1 - z₁)) = _
        rw [← Subring.coe_mul, ← mul_assoc, h₂]
      have hleft : v₂ * (a + y₂ * b) * (w : R) = ↑w := by
        calc
          _ = v₂ * (a + y₂ * b) * z₂ * w := by rw [mul_assoc _ (z₂ : R) (w : R), hz2w]
          _ = _ := by rw [e₂, hz2w]
      have hright : (a + y₂ * b) * v₂ * (w : R) = ↑w := by
        calc
          _ = (a + y₂ * b) * v₂ * z₂ * w := by rw [mul_assoc _ (z₂ : R) (w : R), hz2w]
          _ = _ := by rw [e₂', hz2w]
      refine ⟨join_idem h₁ h₂, y₁ * z₁ + y₂ * w, v₁ * z₁ + v₂ * w, ?_⟩
      have ha : (a + (y₁ * z₁ + y₂ * w) * b) * ((z₁ : R) + w) =
          (a + y₁ * b) * z₁ + (a + y₂ * b) * w := by
        have h1' : (z₁ : R) * z₁ = z₁ := congrArg Subtype.val h₁
        have hw' : (w : R) * w = w := congrArg Subtype.val hW
        have hzw' : (z₁ : R) * w = 0 := congrArg Subtype.val hZW
        have hwz' : (w : R) * z₁ = 0 := by rw [center_comm z₁, hzw']
        rw [show (y₁ * z₁ + y₂ * w) * b = (y₁ * b) * z₁ + (y₂ * b) * w by
          rw [add_mul, mul_assoc, ← center_comm z₁ b, ← mul_assoc, mul_assoc y₂,
            ← center_comm w b, ← mul_assoc]]
        simp only [add_mul, mul_add, mul_assoc, h1', hw', hzw', hwz', mul_zero, add_zero, zero_add]
      rw [hJ, Subring.coe_add]
      change _ * _ * ((z₁ : R) + w) = _ ∧ _ * _ * ((z₁ : R) + w) = _
      let Z : R := z₁
      let W : R := w
      let V := v₁ * Z + v₂ * W
      let U := a + (y₁ * Z + y₂ * W) * b
      have hZ : Z * Z = Z := congrArg Subtype.val h₁
      have hW' : W * W = W := congrArg Subtype.val hW
      have hZW' : Z * W = 0 := congrArg Subtype.val hZW
      have hVc : V * (Z + W) = (Z + W) * V := by
        dsimp only [Z, W]
        rw [mul_add, center_comm z₁ V, center_comm w V, add_mul]
      have hpatch {d₁ d₂ t₁ t₂ : R}
          (e : d₁ * t₁ * Z = Z) (e' : d₂ * t₂ * W = W) :
          (d₁ * Z + d₂ * W) * (t₁ * Z + t₂ * W) = Z + W :=
        (by simpa only [one_mul, mul_assoc, hZ] using
          (glue_eq (a := 1) (t₁ := t₁ * Z) hZ hW' hZW' (center_comm z₁) (center_comm w)
            (by simpa only [one_mul, mul_assoc] using e.symm)
            (by simpa only [one_mul] using e'.symm)).symm)
      change V * U * (Z + W) = Z + W ∧ U * V * (Z + W) = Z + W
      constructor
      · rw [mul_assoc, show U * (Z + W) = _ from ha]
        exact hpatch e₁ hleft
      · rw [mul_assoc, hVc, ← mul_assoc, show U * (Z + W) = _ from ha]
        exact hpatch e₁' hright
    · intro 𝔪 h𝔪
      have := h𝔪.isPrime
      obtain ⟨-, -, h85⟩ := stalk_ok 𝔪 hsp hex hfpf
      let φ := (stalkπ 𝔪).comp (ofRing : R →+* MaxLeftQuotientRing R)
      let f : R →+* stalkA 𝔪 := φ.rangeRestrict
      have hexA : P_47 (stalkA 𝔪) := P_47_of_surjective f φ.rangeRestrict_surjective hex
      have h25 := T_240 ⟨(T_377.mp (T_378 hexA)).1, Or.inl h85⟩
      have hs := T_99 h25.1
      have hfx : f x * f a + f b = 1 := by rw [← map_mul, ← map_add, hx, map_one]
      obtain ⟨y, U, hU⟩ := hs (f a) (f b) (f x) hfx
      obtain ⟨y', rfl⟩ : ∃ t, f t = y := φ.rangeRestrict_surjective y
      obtain ⟨v, hv⟩ : ∃ t, f t = (↑U⁻¹ : stalkA 𝔪) := φ.rangeRestrict_surjective _
      have hleft : f (v * (a + y' * b) - 1) = 0 := by simp [hv, ← hU]
      have hright : f ((a + y' * b) * v - 1) = 0 := by simp [hv, ← hU]
      obtain ⟨z, hz, hzm, hzL, hzR⟩ := kill₂ h𝔪 (congrArg Subtype.val hleft)
        (congrArg Subtype.val hright)
      have hkill (t : R) (ht : ofRing t * ofCenter z = 0) : t * (z : R) = 0 :=
        ofRing_injective (by rw [map_mul, ← ofCenter_apply, ht, map_zero])
      have hL := hkill _ hzL
      have hR := hkill _ hzR
      rw [sub_mul, one_mul, sub_eq_zero] at hL hR
      exact ⟨z, ⟨hz, y', v, hL, hR⟩, hzm⟩
  obtain ⟨-, y, v, hL, hR⟩ := hE
  simp only [Subring.coe_one, mul_one] at hL hR
  exact ⟨y, ⟨⟨a + y * b, v, hR, hL⟩, rfl⟩⟩

theorem T_101436_right : P_11 R ∧ P_47 R ∧ P_79.{u}.right R → P_27 R :=
  fun ⟨h11, h47, h79⟩ => (P_27.symmetric_iff R).mpr
    (T_101436 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, P_47.symmetric h47, h79⟩)

end DartLean
