module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.ChainConditions.GoldieAnnihilatorTransfer

/-!
# Right uniform rings with a minimal left ideal

In a right uniform ring every nonzero right ideal is essential, so an element `x` with
`x * y = 0` for some `y ≠ 0` lies in the right singular ideal `Z = Z(R_R)` (its right annihilator
is a nonzero, hence essential, right ideal). If `Ry` is a minimal left ideal, the left annihilator
of `y` is a maximal left ideal contained in `Z`; so as soon as every element of `Z` is nilpotent,
`Z` is the unique maximal left ideal, `R` is local and `J(R) = Z`.

This is the "SOC-DIV" step together with Lam, *Lectures on Modules and Rings*, (7.2)–(7.4)
(the singular ideal is a two-sided ideal); see also Chatters–Hajarnavis, *Rings with Chain
Conditions*, Theorem 1.6 (Mewborn–Winton) for the nilpotency of `Z(R_R)` under ACC on right
annihilators, which is `GoldieAnnihilatorTransfer.rightSingularIdeal_nilpotent`.
-/

@[expose] public section

namespace DartLean

namespace UniformAnnihilator

open MulOpposite GoldieAnnihilatorTransfer

variable {R : Type*} [Ring R]

/-- In a right uniform ring, an element with a nonzero right annihilator is right singular. -/
theorem mem_rightSingularIdeal_of_mul_eq_zero (hu : P_105.right R) {x y : R}
    (hxy : x * y = 0) (hy : y ≠ 0) : x ∈ rightSingularIdeal R := by
  apply TwoSidedIdeal.mem_unop_iff.mpr
  rw [mem_singularIdeal]
  have hne : leftAnnihilator ({op x} : Set Rᵐᵒᵖ) ≠ ⊥ := by
    intro hbot
    have hmem : op y ∈ leftAnnihilator ({op x} : Set Rᵐᵒᵖ) := by
      rw [mem_leftAnnihilator_singleton]
      exact congrArg op hxy
    rw [hbot, Submodule.mem_bot] at hmem
    exact hy (op_injective (by simpa using hmem))
  intro K hK
  exact hu.2 _ K hne hK

theorem isNilpotent_of_mem {I : Ideal R} (hI : IsNilpotent I) {x : R} (hx : x ∈ I) :
    IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  have hmem := Ideal.pow_mem_pow hx n
  simpa [hn] using hmem

/-- A right uniform ring with a minimal left ideal, whose right singular ideal is nil, is local and
its Jacobson radical lies in the right singular ideal. -/
theorem isLocalRing_and_jacobson_le (hu : P_105.right R)
    (hnil : ∀ z ∈ rightSingularIdeal R, IsNilpotent z) {T : Ideal R} (hT : IsAtom T) :
    IsLocalRing R ∧ Ring.jacobson R ≤ rightSingularIdeal R := by
  set Z := rightSingularIdeal R with hZ
  obtain ⟨y, hyT, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
  have hnt : Nontrivial R := ⟨⟨y, 0, hy0⟩⟩
  -- every element outside `Z` has a left inverse
  have hleft : ∀ a, a ∉ Z → ∃ c, c * a = 1 := by
    intro a ha
    have hay : a * y ≠ 0 := fun h => ha (mem_rightSingularIdeal_of_mul_eq_zero hu h hy0)
    have hle : Ideal.span {a * y} ≤ T :=
      (Ideal.span_singleton_le_iff_mem T).mpr (T.smul_mem a hyT)
    have hspan : Ideal.span {a * y} = T :=
      (hT.le_iff.mp hle).resolve_left (by simpa using hay)
    have hyspan : y ∈ Ideal.span {a * y} := hspan ▸ hyT
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hyspan
    have hz : (1 - b * a) * y = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hb, sub_self]
    have hzZ := mem_rightSingularIdeal_of_mul_eq_zero hu hz hy0
    have hunit : IsUnit (b * a) := by
      simpa only [sub_sub_cancel] using (hnil _ hzZ).isUnit_one_sub
    obtain ⟨u, hu'⟩ := hunit
    refine ⟨↑u⁻¹ * b, ?_⟩
    rw [mul_assoc, ← hu', Units.inv_mul]
  have h1Z : (1 : R) ∉ Z := fun h => not_isNilpotent_one (hnil 1 h)
  have hunit : ∀ a, a ∉ Z → IsUnit a := by
    intro a ha
    obtain ⟨c, hc⟩ := hleft a ha
    have hcZ : c ∉ Z := fun h => h1Z (hc ▸ Z.mul_mem_right a h)
    obtain ⟨d, hd⟩ := hleft c hcZ
    have hda : d = a := by
      calc d = d * (c * a) := by rw [hc, mul_one]
        _ = a := by rw [← mul_assoc, hd, one_mul]
    subst hda
    exact ⟨⟨d, c, hd, hc⟩, rfl⟩
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_, ?_⟩
  · by_cases ha : a ∈ Z
    · exact Or.inr (hnil a ha).isUnit_one_sub
    · exact Or.inl (hunit a ha)
  · intro x hxJ
    by_contra hxZ
    obtain ⟨u, rfl⟩ := hunit x hxZ
    apply (Ring.jacobson_lt_top R).ne
    rw [Ideal.eq_top_iff_one]
    have := (Ring.jacobson R).smul_mem (↑u⁻¹ : R) hxJ
    rwa [smul_eq_mul, Units.inv_mul] at this

end UniformAnnihilator

end DartLean
