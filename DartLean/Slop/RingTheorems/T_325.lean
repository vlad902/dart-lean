module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_128.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000325`: "ring is 2-primal AND ring is Jacobson ===> ring is rad-nil".

`P_125` (Jacobson) and `P_128` (rad-nil) are both `commutative_only`
(`SymmetricRingProperty.ofCommRingProperty`), so the whole rule lives in the commutative world,
where it is just: for a commutative Jacobson ring, `J(R) = Nil(R)`. Indeed
`Nil(R) = radical ⊥` is a radical ideal, so `IsJacobsonRing` gives
`(Nil R).jacobson = Nil R`, whence `J(R) = (⊥).jacobson ≤ (Nil R).jacobson = Nil R`; the reverse
inclusion `radical I ≤ jacobson I` is `Ideal.radical_le_jacobson`.

**Finding for the DART cross-check: the `P_34` (2-primal) hypothesis is not needed.** It is
discarded (`rintro ⟨-, ...⟩`) — commutative Jacobson alone suffices. This is not a defect in DART
so much as redundancy: every commutative ring is 2-primal (all its prime ideals are completely
prime), and both other properties already force commutativity, so the hypothesis is vacuous as
stated. The genuinely noncommutative statement "2-primal + Jacobson ⟹ `Nil(R) = J(R)`" cannot be
tested here because `P_125`/`P_128` are commutative-only in DART itself. -/
@[dart_ring_theorem]
theorem T_325 : P_34 R ∧ P_125 R → P_128 R := by
  dsimp [P_34, P_125, P_128]
  rintro ⟨-, hcomm, hjac⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hrad : (nilradical R).IsRadical := Ideal.radical_isRadical ⊥
  have h1 : (nilradical R).jacobson = nilradical R := hjac.out hrad
  have hle : (⊥ : Ideal R).jacobson ≤ nilradical R := by
    rw [← h1]
    exact Ideal.jacobson_mono bot_le
  have hge : nilradical R ≤ (⊥ : Ideal R).jacobson := Ideal.radical_le_jacobson
  have : Ring.jacobson R = nilradical R := by
    rw [← Ideal.jacobson_bot]
    exact le_antisymm hle hge
  rw [this]
  ext x
  simp [mem_nilradical]

end DartLean
