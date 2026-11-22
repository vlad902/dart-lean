module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-- The rank attached to a principal ideal `R a`: `F a ∈ D`, refined by whether the ideal is `⊥`. -/
noncomputable def accpKey (I : {I : Ideal R_169 // I.IsPrincipal}) : D_169 × ℕ :=
  haveI := I.property
  (F (Submodule.IsPrincipal.generator I.val), if I.val = ⊥ then 1 else 0)

/-- A strict inclusion of principal ideals strictly lowers the key: `D` is a UFD, so `DvdNotUnit`
is well founded, and a strict step `R a ⊊ R b` either strictly divides `F a` by `F b`, or happens
inside `ℚγ = ker F`, where the only step is `⊥ ⊊ ℚγ`. -/
theorem accpKey_lt {I J : {I : Ideal R_169 // I.IsPrincipal}} (hIJ : I < J) :
    Prod.Lex DvdNotUnit (· < ·) (accpKey J) (accpKey I) := by
  have := I.property
  have := J.property
  set a := Submodule.IsPrincipal.generator I.val
  set b := Submodule.IsPrincipal.generator J.val
  have hIa : Ideal.span {a} = I.val := Submodule.IsPrincipal.span_singleton_generator I.val
  have hJb : Ideal.span {b} = J.val := Submodule.IsPrincipal.span_singleton_generator J.val
  have hlt : I.val < J.val := hIJ
  have haJ : a ∈ J.val := hlt.le (hIa ▸ Ideal.subset_span rfl)
  rw [← hJb] at haJ
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp haJ
  have hbI : b ∉ I.val := fun h => hlt.not_ge (by rw [← hJb, Ideal.span_singleton_le_iff_mem]; exact h)
  rw [Prod.lex_def]
  change DvdNotUnit (F b) (F a) ∨ F b = F a ∧ _
  by_cases hFa : F a = 0
  · by_cases hFb : F b = 0
    · right
      refine ⟨hFb.trans hFa.symm, ?_⟩
      have hJγ : J.val ≤ Ideal.span ({γ_R169} : Set R_169) := by
        rw [← hJb, Ideal.span_singleton_le_iff_mem, ← F_eq_zero_iff]; exact hFb
      have hJ : J.val = Ideal.span ({γ_R169} : Set R_169) :=
        (isAtom_span_γ.le_iff.mp hJγ).resolve_left (ne_bot_of_gt hlt)
      have hI : I.val = ⊥ := isAtom_span_γ.lt_iff.mp (hJ ▸ hlt)
      change (if J.val = ⊥ then 1 else 0) < (if I.val = ⊥ then 1 else 0)
      rw [ite_eq_left_iff.mpr (fun h => absurd hI h), ite_eq_right_iff.mpr (fun h => absurd h (ne_bot_of_gt hlt))]
      exact Nat.zero_lt_one
    · left
      rw [hFa]
      exact ⟨hFb, 0, not_isUnit_zero, (mul_zero _).symm⟩
  · left
    refine ⟨fun h => hFa (by rw [← hs, map_mul, h, mul_zero]), F s, fun hu => ?_, ?_⟩
    · obtain ⟨u, hu'⟩ := (isUnit_of_isUnit_F hu)
      apply hbI
      rw [← hIa, Ideal.mem_span_singleton']
      exact ⟨↑u⁻¹, by rw [← hs, ← hu', ← mul_assoc, Units.inv_mul, one_mul]⟩
    · rw [← hs, map_mul, mul_comm]

end R_169

/-- **`RING_000169` has ACC on principal ideals** (`PROP_000088`), left side.  Map a principal
ideal `R a` to `F a` in the UFD `D`: a strict step `R a ⊊ R b` makes `F b` a strict divisor of
`F a` (a unit `F s` would make `s` a unit of `R_169`), except inside `ℚγ = ker F`, which is a
minimal ideal. -/
@[dart_ring_property]
theorem P_88_left_R_169 : P_88.left R_169 := by
  change WellFoundedGT {I : Ideal R_169 // I.IsPrincipal}
  exact Subrelation.wf (fun {J I} (h : J > I) => R_169.accpKey_lt h)
    (InvImage.wf R_169.accpKey (WellFounded.prod_lex wellFounded_dvdNotUnit wellFounded_lt))

end DartLean
