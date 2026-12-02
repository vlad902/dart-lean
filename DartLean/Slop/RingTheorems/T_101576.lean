module

public import DartLean.Slop.RingTheorems.T_101575
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

/-! # Essential socles of directly irreducible hereditary FI-injective rings

In a regular ring with off-diagonal corners in the socle, every idempotent in a
left ideal disjoint from the socle is central. Indeed, the corner ending in the
idempotent lies in the ideal, and its vanishing forces the other corner to
vanish by regularity. Direct irreducibility then makes every nonzero left ideal
disjoint from the socle equal to the whole ring. In that case the socle would
be zero, whereas the same argument shows the regular module is simple.

This argument weakens primality to direct irreducibility. No published source for the
strengthened statement is known.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem essentialSocle (hreg : IsVonNeumannRegular R) (hirr : P_38 R)
    (hoff : ∀ e : R, IsIdempotentElem e → ∀ r : R, e * r * (1 - e) ∈ Ring.socle R) :
    P_101.left R := by
  have eq_top_of_disjoint (K : Ideal R) (hK : K ≠ ⊥) (hd : Ring.socle R ⊓ K = ⊥) :
      K = ⊤ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨y, hy⟩ := hreg x
    let e := y * x
    have hex : x * e = x := by rw [show e = y * x from rfl, ← mul_assoc, ← hy]
    have he : IsIdempotentElem e := by
      change e * e = e
      rw [show e * e = y * (x * e) by rw [show e = y * x from rfl, mul_assoc], hex]
    have heK : e ∈ K := K.mul_mem_left y hx
    have hcross (r : R) : (1 - e) * r * e = 0 := by
      have hs := hoff (1 - e) he.one_sub r
      rw [sub_sub_cancel] at hs
      have hm : (1 - e) * r * e ∈ Ring.socle R ⊓ K :=
        ⟨hs, K.mul_mem_left _ heK⟩
      rwa [hd, Ideal.mem_bot] at hm
    have hcentral (r : R) : e * r = r * e := by
      have hforward : e * r * (1 - e) = 0 := by
        obtain ⟨s, hs⟩ := hreg (e * r * (1 - e))
        calc
          _ = (e * r * (1 - e)) * s * (e * r * (1 - e)) := hs
          _ = e * r * ((1 - e) * s * e) * r * (1 - e) := by noncomm_ring
          _ = 0 := by rw [hcross, mul_zero, zero_mul, zero_mul]
      have h₁ : e * r = (e * r) * e := by
        rwa [mul_sub, mul_one, sub_eq_zero] at hforward
      have h₂ : r * e = (e * r) * e := by
        have h := hcross r
        rwa [sub_mul, one_mul, sub_mul, sub_eq_zero] at h
      exact h₁.trans h₂.symm
    rcases hirr e he hcentral with h0 | h1
    · exact (hx0 (by simpa [h0] using hex.symm)).elim
    · exact K.eq_top_iff_one.mpr (h1 ▸ heK)
  intro K hK hd
  have htop := eq_top_of_disjoint K hK hd
  have h0 : Ring.socle R = ⊥ := by simpa [htop] using hd
  have hatom : IsAtom (⊤ : Ideal R) := isAtom_iff_le_of_ge.mpr
    ⟨fun h => hK (htop.trans h), fun L hL _ =>
      (eq_top_of_disjoint L hL (by simp [h0])).ge⟩
  have hle : (⊤ : Ideal R) ≤ Ring.socle R :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
  exact hK (htop.trans (le_bot_iff.mp (h0 ▸ hle)))

/-- A directly irreducible left hereditary left FI-injective ring has essential socle on
both sides. -/
theorem T_101576_left :
    P_70.left R ∧ P_108.left R ∧ P_38 R → P_101.left R ∧ P_101.right R := by
  rintro ⟨hher, hfi, hirr⟩
  have hreg : IsVonNeumannRegular R := T_100104_left.mp ⟨T_160 hfi, T_59 (T_58 hher)⟩
  have hregop : IsVonNeumannRegular Rᵐᵒᵖ := by
    intro x
    obtain ⟨y, hy⟩ := hreg x.unop
    exact ⟨op y, unop_injective (by simpa only [unop_mul, unop_op, mul_assoc] using hy)⟩
  have hoff (e : R) (he : IsIdempotentElem e) (r : R) :=
    HereditaryFI.offDiagonal_mem_socle hher hfi hreg he r
  refine ⟨essentialSocle hreg hirr hoff, essentialSocle hregop (P_38.symmetric hirr) ?_⟩
  intro e he r
  have heu : IsIdempotentElem e.unop := congrArg unop he.eq
  have h := hoff (1 - e.unop) heu.one_sub r.unop
  rw [sub_sub_cancel] at h
  simpa only [op_mul, op_sub, op_one, op_unop, mul_assoc] using
    SimpleInjectiveRules.op_mem_socle_op (isSemiprime_of_isVonNeumannRegular hreg) h

/-- A directly irreducible right hereditary right FI-injective ring has essential socle on
both sides. -/
@[dart_ring_theorem]
theorem T_101576 :
    P_70.right R ∧ P_108.right R ∧ P_38 R → P_101.left R ∧ P_101.right R := by
  rintro ⟨hher, hfi, hirr⟩
  obtain ⟨hr, hl⟩ := T_101576_left (R := Rᵐᵒᵖ) ⟨hher, hfi, P_38.symmetric hirr⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr hl, hr⟩

end DartLean
