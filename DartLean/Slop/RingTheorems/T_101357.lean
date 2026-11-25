module

public import DartLean.Slop.ChainConditions.GoldiePIRStructure
public import DartLean.Slop.RingTheorems.T_100359
public import DartLean.Slop.RingTheorems.T_100874
public import DartLean.Slop.RingTheorems.T_101363
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101357` — principal ideal ring (L) ∧ ACC principal (R) ⟹ semi-Noetherian (R)

DaRT sides: `P_66` (principal ideal ring) is on the **left**; `P_88` (ACC on principal ideals) and
the conclusion `P_176` (semi-Noetherian: every nonzero right ideal has a maximal submodule) are on
the **right**.

**Proof.**  No published source for the statement itself is known; the argument follows the
mirror of Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962), §3 (Lemmas
3.1–3.4, Theorem C), with "ACC on principal right ideals" in place of "right Noetherian".

1. Two-sided ideals satisfy ACC, so `0 = Q₁ ∩ ⋯ ∩ Qₘ` with every `Qᵢ` meet-irreducible; take such a
   decomposition of minimal length, so `Qᵢ' := ⋂_{j ≠ i} Qⱼ ⊄ Qᵢ` and `Qᵢ' Qᵢ = 0`.
2. (`GoldiePIR.prime_or_isSemiprimaryRing`) Each `R ⧸ Qᵢ` is prime or semiprimary: a maximal
   ideal `P ⊇ Qᵢ` nilpotent modulo `Qᵢ` is prime (Goldie 3.4); if `P ≠ Qᵢ` the Krull intersection
   lemma (`PIRKrull.exists_mul_one_sub_eq_zero`, Goldie 3.1) makes every regular element of `R ⧸ P`
   a unit, so `R ⧸ P` is semisimple and `R ⧸ Qᵢ` semiprimary.
3. A semiprimary ring is right semi-Noetherian.  A prime factor `R ⧸ Qᵢ` is a left principal ideal
   ring with ACC on principal right ideals (`GoldiePIR.P_88_right_quotient`, using `Qᵢ'`), so it is
   right semi-Noetherian: by `T_100359` if it is semiprimitive, and otherwise it is semilocal by
   `T_101363` and right semi-Noetherian by `T_100874`.
4. `R` is a subdirect product of the `R ⧸ Qᵢ`, and a subdirect product of right semi-Noetherian
   rings is right semi-Noetherian (`P_176_of_surjective_family`).

Unlike Goldie's Theorem C we never show that the `Qᵢ` are comaximal (no product decomposition is
needed); the only place a factor needs right ACCP is step 3, where it is inherited through `Qᵢ'`.
-/

variable {R : Type u} [Ring R]

namespace PIRSemiNoetherian

/-- A prime left principal ideal ring with ACC on principal right ideals is right
semi-Noetherian. -/
theorem P_176_right_of_prime {S : Type u} [Ring S] [IsPrincipalIdealRing S] (h88 : P_88.right S)
    (h9 : P_9 S) : P_176.right S := by
  by_cases h6 : P_6 S
  · exact (T_100359 h6).2
  · have h86 : P_86.left S := T_10 (inferInstance : IsNoetherianRing S)
    have h67 : P_67.left S := (inferInstance : IsBezout S)
    exact T_100874 ⟨h67, h88, T_101363 ⟨h9, Or.inl h86, h67, h88, h6⟩⟩

end PIRSemiNoetherian

open PIRSemiNoetherian in
/-- **T_101357** (DaRT sides): left principal ideal ring ∧ ACC on principal right ideals ⟹ right
semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101357 : P_66.left R ∧ P_88.right R → P_176.right R := by
  rintro ⟨h66, h88⟩
  have : IsPrincipalIdealRing R := h66
  have := GoldiePIR.wellFoundedGT_twoSidedIdeal (R := R)
  classical
  /- Step 1: a minimal irreducible decomposition `0 = ⋂ s`. -/
  have hex : ∃ n, ∃ s : Finset (TwoSidedIdeal R),
      s.card = n ∧ s.inf id = ⊥ ∧ ∀ b ∈ s, InfIrred b := by
    obtain ⟨s, hs, hirr⟩ := exists_infIrred_decomposition (⊥ : TwoSidedIdeal R)
    exact ⟨_, s, rfl, hs, hirr⟩
  obtain ⟨s, hcard, hs, hirr⟩ := Nat.find_spec hex
  have hQ' : ∀ Q ∈ s, ¬ (s.erase Q).inf id ≤ Q := by
    intro Q hQ hle
    refine Nat.find_min hex (hcard ▸ Finset.card_erase_lt_of_mem hQ)
      ⟨s.erase Q, rfl, ?_, fun b hb => hirr b (Finset.mem_of_mem_erase hb)⟩
    rw [← hs]
    conv_rhs => rw [← Finset.insert_erase hQ]
    rw [Finset.inf_insert, id, inf_eq_right.2 hle]
  have hann : ∀ Q ∈ s, ∀ q ∈ (s.erase Q).inf id, ∀ p ∈ Q, q * p = 0 := by
    intro Q hQ q hq p hp
    have : q * p ∈ s.inf id := by
      rw [← Finset.insert_erase hQ, Finset.inf_insert, id]
      exact (TwoSidedIdeal.mem_inf R).2
        ⟨Q.mul_mem_left _ _ hp, ((s.erase Q).inf id).mul_mem_right _ _ hq⟩
    rw [hs] at this
    exact (TwoSidedIdeal.mem_bot R).1 this
  /- Steps 2–3: every factor is right semi-Noetherian. -/
  have hS : ∀ Q : s, P_176.left ((R ⧸ (Q : TwoSidedIdeal R).asIdeal)ᵐᵒᵖ) := by
    rintro ⟨Q, hQ⟩
    have : IsPrincipalIdealRing (R ⧸ Q.asIdeal) :=
      IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
    rcases GoldiePIR.prime_or_isSemiprimaryRing h88 (hirr Q hQ) with h9 | hsp
    · exact P_176_right_of_prime (GoldiePIR.P_88_right_quotient h88 h9 (hQ' Q hQ) (hann Q hQ)) h9
    · exact GoldiePIR.P_176_right_of_isSemiprimaryRing hsp
  /- Step 4: the subdirect product. -/
  refine P_176_of_surjective_family (R := Rᵐᵒᵖ)
    (S := fun Q : s => (R ⧸ (Q : TwoSidedIdeal R).asIdeal)ᵐᵒᵖ)
    (fun Q => RingHom.op (Ideal.Quotient.mk _)) (fun Q y => ?_) (fun x hx => ?_) hS
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨MulOpposite.op z, by simp [hz]⟩
  · by_contra hcon
    push Not at hcon
    apply hx
    have hle : TwoSidedIdeal.span {x.unop} ≤ s.inf id := Finset.le_inf fun Q hQ =>
      TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 (by
        have := hcon ⟨Q, hQ⟩
        simp only [RingHom.op_apply_apply, MulOpposite.op_eq_zero_iff,
          Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this
        exact this))
    rw [hs] at hle
    exact MulOpposite.unop_injective ((TwoSidedIdeal.mem_bot R).1
      (hle (TwoSidedIdeal.subset_span rfl)))

/-- The mirror of `T_101357`: right principal ideal ring ∧ ACC on principal left ideals ⟹ left
semi-Noetherian. -/
theorem T_101357_mirror : P_66.right R ∧ P_88.left R → P_176.left R :=
  fun ⟨h66, h88⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101357 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h88⟩)

end DartLean
