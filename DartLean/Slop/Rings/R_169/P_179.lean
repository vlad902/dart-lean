module

public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Rings.R_169.P_98

@[expose] public section

open MvPolynomial

namespace DartLean

open R_169

/-- **`RING_000169` is left mininjective** (`PROP_000179`).  The only minimal ideal is `ℚγ`
(`R_169.eq_span_γ_of_isAtom`).  For `f : ℚγ → R` put `w = f γ`; since `ker ε` kills `γ`, it kills
`w`, so `r w = ε(r) w`.  If `w ≠ 0` then `Rw = ℚw` is minimal, hence equals `ℚγ`, so `w = sγ`
and `f (tγ) = t w = (tγ) s`; if `w = 0` then `f = 0`. -/
@[dart_ring_property]
theorem P_179_left_R_169 : P_179.left R_169 := by
  rw [MinInjKasch.P_179_left_iff_exists_mul]
  intro K hK f
  have hKa : IsAtom K := isSimpleModule_iff_isAtom.1 hK
  have hKγ := R_169.eq_span_γ_of_isAtom hKa
  have hγK : γ_R169 ∈ K := hKγ ▸ Ideal.mem_span_singleton_self _
  set w : R_169 := (f ⟨γ_R169, hγK⟩ : R_169) with hw
  -- every `r` acts on `w` through `ε`
  have hrw : ∀ r : R_169, r * w = κ (ε r) * w := by
    intro r
    have h0 : (r - κ (ε r)) * γ_R169 = 0 := by rw [sub_mul, R_169.mul_γ, sub_self]
    have : (r - κ (ε r)) * w = 0 := by
      have h1 : (r - κ (ε r)) • (⟨γ_R169, hγK⟩ : K) = 0 :=
        Subtype.ext (by simpa using h0)
      have := congrArg f h1
      rwa [map_smul, map_zero] at this
    rw [sub_mul] at this
    exact sub_eq_zero.1 this
  have hwmem : w ∈ Ideal.span ({γ_R169} : Set R_169) := by
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    · have hat : IsAtom (Ideal.span ({w} : Set R_169)) := by
        refine MinInjKasch.isAtom_span_of_forall hw0 fun y hy => ?_
        rw [hrw y] at hy ⊢
        have hε : ε y ≠ 0 := fun h => hy (by simp [h])
        refine ⟨κ (ε y)⁻¹, ?_⟩
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hε, map_one, one_mul]
      rw [← R_169.eq_span_γ_of_isAtom hat]
      exact Ideal.mem_span_singleton_self _
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hwmem
  refine ⟨s, fun x hx => ?_⟩
  have hx' : x ∈ Ideal.span ({γ_R169} : Set R_169) := hKγ ▸ hx
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
  have : (⟨t * γ_R169, hx⟩ : K) = t • ⟨γ_R169, hγK⟩ := Subtype.ext rfl
  rw [this, map_smul, smul_eq_mul, ← hw, ← hs]
  ring

/-- **`RING_000169` is right mininjective** (`PROP_000179`): the ring is commutative, so this is
`P_179_left_R_169` transported along `R ≃+* Rᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_179_right_R_169 : P_179.right R_169 :=
  P_179_transfer (RingEquiv.toOpposite R_169) P_179_left_R_169

end DartLean
