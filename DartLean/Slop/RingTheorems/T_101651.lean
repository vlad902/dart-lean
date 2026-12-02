module

public import DartLean.Slop.ChainConditions.GoldiePIRStructure
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_101608

@[expose] public section

/-! # Left principal ideal rings with right ACCP have ACC on right annihilators

A finite irreducible decomposition of zero embeds the ring into a product of prime
and semiprimary quotients. The prime quotients are left Noetherian and embed in
their simple Artinian left quotient rings. The semiprimary quotients are again
left principal ideal rings, now with regular top. Both kinds of factors have ACC
on right annihilators, which passes through the product and embedding.

Goldie, *Non-commutative principal ideal rings* (1962), §3, was checked for the
implication. Its structure theorem uses the stronger opposite-side Noetherian
condition. The proof here uses the prime-or-semiprimary quotient dichotomy under
opposite-side ACCP.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A left principal ideal ring with ACC on principal right ideals has ACC on right annihilators. -/
@[dart_ring_theorem]
theorem T_101651 : P_66.left R ∧ P_88.right R → P_89.right R := by
  rintro ⟨h66, h88⟩
  let : IsPrincipalIdealRing R := h66
  let := GoldiePIR.wellFoundedGT_twoSidedIdeal (R := R)
  classical
  obtain ⟨s, hs, hirr⟩ := exists_infIrred_decomposition (⊥ : TwoSidedIdeal R)
  let S (Q : s) := (R ⧸ (Q : TwoSidedIdeal R).asIdeal)ᵐᵒᵖ
  by_cases hn : s.Nonempty
  · have : Nonempty s := hn.to_subtype
    let π (Q : s) : Rᵐᵒᵖ →+* S Q := RingHom.op (Ideal.Quotient.mk _)
    let φ : Rᵐᵒᵖ →+* ∀ Q : s, S Q :=
      { toFun := fun a Q => π Q a
        map_one' := funext fun Q => map_one (π Q)
        map_mul' := fun a b => funext fun Q => map_mul (π Q) a b
        map_zero' := funext fun Q => map_zero (π Q)
        map_add' := fun a b => funext fun Q => map_add (π Q) a b }
    have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha => by
      have hle : TwoSidedIdeal.span {a.unop} ≤ s.inf id := Finset.le_inf fun Q hQ =>
        TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 (by
          have h : MulOpposite.op ((Ideal.Quotient.mk Q.asIdeal) a.unop) = 0 :=
            congrFun ha ⟨Q, hQ⟩
          exact (TwoSidedIdeal.mem_asIdeal).1
            (Ideal.Quotient.eq_zero_iff_mem.mp (MulOpposite.op_injective h))))
      rw [hs] at hle
      exact MulOpposite.unop_injective ((TwoSidedIdeal.mem_bot R).1
        (hle (TwoSidedIdeal.subset_span rfl)))
    refine LeftPIRCoherent.P_89_left_of_injective φ hφ (MP_5_P_89 S fun Q => ?_)
    let : IsPrincipalIdealRing (R ⧸ (Q : TwoSidedIdeal R).asIdeal) :=
      IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
    rcases GoldiePIR.prime_or_isSemiprimaryRing h88 (hirr Q.property) with hp | hsp
    · exact LeftPIRCoherent.P_89_right_of_prime hp
    · exact T_101608 ⟨(inferInstance : IsPrincipalIdealRing (R ⧸ (Q : TwoSidedIdeal R).asIdeal)), T_100 (T_93.mp hsp).2⟩
  · have he : (⊤ : TwoSidedIdeal R) = ⊥ := by simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using hs
    have hz (x : Rᵐᵒᵖ) : x = 0 := MulOpposite.unop_injective
      ((TwoSidedIdeal.mem_bot R).1 (he ▸ (TwoSidedIdeal.mem_top R : x.unop ∈ (⊤ : TwoSidedIdeal R))))
    intro f hf _
    obtain ⟨X, hX⟩ := hf 0
    exact ⟨0, fun x _ => by rw [hX]; intro y _; rw [hz x, zero_mul]⟩

/-- A right principal ideal ring with ACC on principal left ideals has ACC on left annihilators. -/
theorem T_101651_mirror : P_66.right R ∧ P_88.left R → P_89.left R := fun ⟨h66, h88⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101651 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h88⟩)

end DartLean
