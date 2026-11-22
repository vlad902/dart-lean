module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

/-! # `T_100787` — reduced ⟺ reversible ∧ left nonsingular

The original row was the implication `reversible ∧ nonsingular (L) ⟹ reduced`; it is formalized as an
**iff**, the converse being `T_43`'s reduced ⟹ left nonsingular plus reduced ⟹ reversible.

**Proof of ⟹.**  Let `a² = 0`; we show `l(a)` is an essential left ideal, so `a = 0` by left
nonsingularity.  Let `K` be a nonzero left ideal and `0 ≠ x ∈ K`.  If `x a = 0` then `x ∈ K ∩ l(a)`.
Otherwise `a x ∈ K`, and `a (a x) = 0` gives `(a x) a = 0` by reversibility, so `a x ∈ K ∩ l(a)`;
and `a x ≠ 0`, since `a x = 0` would give `x a = 0` by reversibility.

Reversibility cannot be weakened to semicommutativity (DaRT's ring table refutes
`semicommutative ∧ nonsingular (L) ⟹ reduced`).  No statement of this rule is known, so it is uncited.
-/

universe u

namespace DartLean

namespace ReversibleNonsingular

variable {R : Type u} [Ring R]

/-- **Reversible + left nonsingular ⟹ reduced.** -/
theorem isReduced_of_reversible (h35 : ∀ a b : R, a * b = 0 → b * a = 0)
    (h73 : IsLeftNonsingular R) : IsReduced R := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => h73 a fun K hK => ?_
  rw [pow_two] at ha
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  rw [Submodule.ne_bot_iff]
  by_cases hxa : x * a = 0
  · exact ⟨x, Submodule.mem_inf.2 ⟨mem_leftAnnihilator_singleton.2 hxa, hxK⟩, hx0⟩
  · refine ⟨a * x, Submodule.mem_inf.2 ⟨mem_leftAnnihilator_singleton.2 ?_, ?_⟩,
      fun hax => hxa (h35 _ _ hax)⟩
    · exact h35 _ _ (by rw [← mul_assoc, ha, zero_mul])
    · exact K.smul_mem a hxK

end ReversibleNonsingular

variable {R : Type u} [Ring R]

/-- **T_100787** (matching `T_100787/LOG.yaml`, side codes `0:35 ∧ 2:73 ⟺ 0:10`):
*a ring is reduced iff it is reversible and left nonsingular.* -/
@[dart_ring_theorem]
theorem T_100787 : P_35 R ∧ P_73.left R ↔ P_10 R :=
  ⟨fun ⟨h35, h73⟩ => ReversibleNonsingular.isReduced_of_reversible h35 h73,
    fun hred => ⟨fun _ _ h => IsReduced.mul_eq_zero_comm hred h,
      isLeftNonsingular_of_isReduced hred⟩⟩

/-- **T_100787, mirror** (`0:35 ∧ 3:73 ⟺ 0:10`): *reduced ⟺ reversible ∧ right nonsingular.* -/
theorem T_100787_right : P_35 R ∧ P_73.right R ↔ P_10 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_35, SymmetricRingProperty.symmetric_iff' R P_10]
  exact T_100787

end DartLean
