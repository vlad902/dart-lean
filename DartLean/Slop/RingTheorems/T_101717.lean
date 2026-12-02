module

public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Socle.RightAction

@[expose] public section

/-! # Left Rickart and left co-Hopfian rings with simple right socle

The kernel of the action on the right socle is the left annihilator of any nonzero socle
element. The Rickart hypothesis splits this ideal. In the complementary corner, co-Hopfianity
gives left inverses for elements with nonzero socle action. Hence every nonzero left multiple
of a nonzero socle element generates the same principal left ideal.
No published source for this rule was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101717 : P_72.left R ∧ P_83.left R ∧ P_98.right R → P_100.left R := by
  rintro ⟨hr, hco, hs⟩
  let S := Ring.socle Rᵐᵒᵖ
  let : IsSimpleModule Rᵐᵒᵖ S := hs
  have : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  let w := unop s.val
  have hw0 : w ≠ 0 := fun h => hs0 (Subtype.ext (unop_injective h))
  have haction (a : R) : a * w = 0 ↔ rightSocleAction a = 0 := by
    constructor
    · intro ha
      by_contra hn
      have hinj := LinearMap.injective_of_ne_zero hn
      apply hs0 (hinj ?_)
      rw [map_zero]
      exact Subtype.ext (unop_injective ha)
    · intro ha
      exact congrArg (fun F : Module.End Rᵐᵒᵖ S => unop (F s).val) ha
  obtain ⟨J, hJ⟩ := hr w
  obtain ⟨e, he, hefix⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hJ
  have hker (a : R) : rightSocleAction a = 0 ↔ a * e = a :=
    (haction a).symm.trans (hefix a)
  have he0 : rightSocleAction e = 0 := (hker e).mpr he.eq
  let f := 1 - e
  have hf : IsIdempotentElem f := he.one_sub
  have hf1 : rightSocleAction f = 1 := by rw [show f = 1 - e from rfl, map_sub, map_one, he0, sub_zero]
  have hleftInv (b : R) (hb : rightSocleAction b ≠ 0) : ∃ c : R, rightSocleAction (c * b) = 1 := by
    let d := f * b * f
    have hd : rightSocleAction d = rightSocleAction b := by simp [d, hf1]
    have hfd : f * d = d := by
      change f * (f * b * f) = f * b * f
      rw [← mul_assoc, ← mul_assoc, hf.eq]
    have hdf : d * f = d := by
      change (f * b * f) * f = f * b * f
      rw [mul_assoc (f * b), hf.eq]
    have hzero : (Ideal.span {f} : Ideal R) ⊓ leftAnnihilator {d} = ⊥ := by
      refine eq_bot_iff.mpr fun z hz => ?_
      have hzf : z * f = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp hz.1
      have hzd : z * d = 0 := mem_leftAnnihilator_singleton.mp hz.2
      have hzd' : rightSocleAction z * rightSocleAction b = 0 := by
        rw [← hd, ← map_mul, hzd, map_zero]
      have hsurj := LinearMap.surjective_of_ne_zero hb
      have hz0 : rightSocleAction z = 0 := by
        apply LinearMap.ext
        intro u
        obtain ⟨t, rfl⟩ := hsurj u
        exact DFunLike.congr_fun hzd' t
      have hze := (hker z).mp hz0
      rw [show f = 1 - e from rfl, mul_sub, mul_one, hze, sub_self] at hzf
      exact (Submodule.mem_bot R).mpr hzf.symm
    obtain ⟨c, -, -, hc⟩ :=
      QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83 hco hf hfd hdf hzero
    refine ⟨c, ?_⟩
    rw [map_mul, ← hd, ← map_mul, hc, hf1]
  have hAtom : IsAtom (Ideal.span {w} : Ideal R) := by
    refine isAtom_span_singleton_of_regenerates hw0 fun v hv hv0 => ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hv
    have hbn : rightSocleAction b ≠ 0 := fun h => hv0 (hb.symm.trans ((haction b).mpr h))
    obtain ⟨c, hc⟩ := hleftInv b hbn
    have heq : (c * b) * w = w :=
      congrArg (fun F : Module.End Rᵐᵒᵖ S => unop (F s).val) hc
    exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← hb, ← mul_assoc, heq]⟩
  have hle : (Ideal.span {w} : Ideal R) ≤ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hAtom
  exact fun h => hAtom.1 (le_bot_iff.mp (h ▸ hle))

/-- The opposite-ring form of `T_101717`. -/
theorem T_101717_right : P_72.right R ∧ P_83.right R ∧ P_98.left R → P_100.right R :=
  fun ⟨hr, hco, hs⟩ => T_101717 (R := Rᵐᵒᵖ) ⟨hr, hco, (RingProperty.left_iff_right_op R).mp hs⟩

end DartLean
