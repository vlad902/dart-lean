module

public import DartLean.Slop.Divisibility.CompactChainOreBasic

@[expose] public section

/-! # The obstruction layer with zero radical action

Any nonzero element generates the layer as a left ideal. Thus a right
multiplier acting nontrivially on the layer is injective on the ambient
quotient and surjective on the layer. Left comparability then gives
surjectivity on the image of the contracted denominator ideal.
-/

namespace DartLean.CompactChainOre

open OreLocalization MulOpposite

universe u

variable {L F : Type u} [Ring L] [Ring F] [OreSet (nonZeroDivisors L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- A right multiplier acting nontrivially on the denominator image of a
layer annihilated by the radical acts bijectively there. -/
theorem bijective_smul_of_radical_annihilates [IsLocalRing Q] (hL : P_76.left L)
    (φ : Q →+* F) (hφ : Function.Surjective φ) (hF : P_76.left F)
    (U : TwoSidedIdeal F) (W : Ideal Fᵐᵒᵖ)
    (hW : ∀ x : F, op x ∈ W ↔ ∃ p ∈ denominatorIdeal, φ (ι p) = x ∧ x ∈ U)
    (hU : ∀ a : Q, φ a ∈ U → a ∈ Ring.jacobson Q)
    (hJ : ∀ j ∈ Ring.jacobson Q, ∀ u ∈ U, φ j * u = 0) :
    ∀ r : Fᵐᵒᵖ, (∃ x : W, r • x ≠ 0) → Function.Bijective (fun x : W => r • x) := by
  have generates {x : F} (hx : x ∈ U) (hx0 : x ≠ 0) (y : F) (hy : y ∈ U) :
      ∃ c : F, y = c * x := by
    rcases UniserialNoeth.lc_of_P76 hF y x with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := hφ c
    rcases IsLocalRing.isUnit_or_mem_jacobson d with ⟨d, rfl⟩ | hd
    · refine ⟨φ (↑d⁻¹ : Q), ?_⟩
      rw [hc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    · exact (hx0 (hc.trans (hJ _ hd y hy))).elim
  have ambient_injective {a x : F} (hx : x ∈ U) (hxa : x * a ≠ 0) :
      Function.Injective (fun y : F => y * a) := by
    have kernel_zero (z : F) (hz : z * a = 0) : z = 0 := by
      by_contra hz0
      have hzU : z ∈ U := by
        rcases UniserialNoeth.lc_of_P76 hF z x with ⟨c, rfl⟩ | ⟨c, hc⟩
        · exact U.mul_mem_left _ _ hx
        · exact (hxa (by rw [hc, mul_assoc, hz, mul_zero])).elim
      obtain ⟨c, hc⟩ := generates hzU hz0 x hx
      exact hxa (by rw [hc, mul_assoc, hz, mul_zero])
    intro y z h
    exact sub_eq_zero.mp (kernel_zero (y - z) (by rwa [sub_mul, sub_eq_zero]))
  have preimage_layer {a x y : F} (hx : x ∈ U) (hxa : x * a ≠ 0) (hy : y * a ∈ U) :
      y ∈ U := by
    obtain ⟨c, hc⟩ := generates (U.mul_mem_right _ _ hx) hxa (y * a) hy
    have he : y = c * x := ambient_injective hx hxa (by simpa only [mul_assoc] using hc)
    exact he ▸ U.mul_mem_left _ _ hx
  have surjective_numerator (l : L) {x : F} (hx : x ∈ U) (hxl : x * φ (ι l) ≠ 0) :
      Function.Surjective (fun y : W => op (φ (ι l)) • y) := by
    intro w
    have hw : op w.val.unop ∈ W := w.property
    obtain ⟨p, hp, hpw, hwU⟩ := (hW _).mp hw
    rcases UniserialNoeth.lc_of_P76 hL p l with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hprod : φ (ι c) * φ (ι l) = w.val.unop := by
        rw [← map_mul, ← map_mul, ← hc, hpw]
      have hcU : φ (ι c) ∈ U := preimage_layer hx hxl (hprod ▸ hwU)
      have hcP : c ∈ denominatorIdeal := hU _ hcU
      refine ⟨⟨op (φ (ι c)), (hW _).mpr ⟨c, hcP, rfl, hcU⟩⟩, ?_⟩
      exact Subtype.ext (congrArg op hprod)
    · have hlU : φ (ι l) ∈ U := by
        rw [hc, map_mul, map_mul, hpw]
        exact U.mul_mem_left _ _ hwU
      obtain ⟨q, rfl⟩ := hφ x
      exact (hxl (hJ q (hU q hx) _ hlU)).elim
  intro r hr
  obtain ⟨w, hw⟩ := hr
  let x : F := w.val.unop
  obtain ⟨_, _, _, hx⟩ := (hW x).mp (show op x ∈ W from w.property)
  have hxr : x * r.unop ≠ 0 := fun h =>
    hw (Subtype.ext (unop_injective h))
  refine ⟨fun y z he => ?_, ?_⟩
  · have hh : y.val.unop * r.unop = z.val.unop * r.unop :=
      congrArg (fun p : W => p.val.unop) he
    exact Subtype.ext (unop_injective (ambient_injective hx hxr hh))
  · intro y
    obtain ⟨q, hq⟩ := hφ r.unop
    obtain ⟨l, s, hsq⟩ := GoldieQuotient.exists_mul_eq q
    have hs : IsUnit (φ (ι (s : L))) := (GoldieQuotient.isUnit_ι s).map φ
    obtain ⟨v, hv⟩ := hs
    have hl : φ (ι (s : L)) * r.unop = φ (ι l) := by rw [← hq, ← map_mul, hsq]
    have hxv : x * (↑v⁻¹ : F) ∈ U := U.mul_mem_right _ _ hx
    have hxvl : (x * (↑v⁻¹ : F)) * φ (ι l) ≠ 0 := by
      rw [← hl, ← hv, ← mul_assoc, mul_assoc x, Units.inv_mul, mul_one]
      exact hxr
    obtain ⟨z, hz⟩ := surjective_numerator l hxv hxvl y
    refine ⟨op (φ (ι (s : L))) • z, ?_⟩
    change r • (op (φ (ι (s : L))) • z) = y
    rw [smul_smul]
    have he : r * op (φ (ι (s : L))) = op (φ (ι l)) := unop_injective hl
    rwa [he]

end DartLean.CompactChainOre
