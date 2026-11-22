module

public import DartLean.Slop.FPF.FPFMaxQuotientFPF
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.RingProperties.P_73.Meta
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100536` — a right nonsingular right FPF ring is stably finite

**Citation** (`T_100536/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, CUP (1984), Theorem 3.5 (Page 1982: the
maximal quotient ring of a nonsingular FPF ring is FPF) and Proposition 3.11B (Page 1978: a
regular self-injective FPF ring is Dedekind finite).

**Proof** (left-handed core `isStablyFiniteRing_of_P_73_left_of_P_79_left`).  Left nonsingular and
left FPF pass to `Mₙ(R)` (`MP_2_P_73`, `MP_2_P_79`).  For `B = Mₙ(R)`, `Q = Qˡ_max(B)` is
regular and left self-injective (Johnson–Utumi) and left FPF (Faith–Page 3.5), hence Dedekind
finite (Faith–Page 3.11B), and `B ⊆ Q` is then Dedekind finite.
-/

variable {R : Type u} [Ring R]

/-- A left nonsingular left FPF ring is Dedekind finite (`B ↪ Qˡ_max(B)`, Faith–Page 3.5 +
3.11B). -/
theorem isDedekindFiniteMonoid_of_P_73_left_of_P_79_left (h73 : P_73.left R)
    (h79 : P_79.{u}.left R) : IsDedekindFiniteMonoid R := by
  have hns : IsLeftNonsingular R := h73
  have := FPFRegular.isDedekindFiniteMonoid (FPFQuot.P_79_left_maxLeftQuotientRing hns h79)
    (MaxLeftQuotientRing.isVonNeumannRegular hns) (MaxLeftQuotientRing.injective hns)
  exact IsDedekindFiniteMonoid.of_injective
    (MaxLeftQuotientRing.ofRing : R →+* MaxLeftQuotientRing R).toMonoidHom
    MaxLeftQuotientRing.ofRing_injective

/-- **Left-handed core of T_100536**: a left nonsingular left FPF ring is stably finite. -/
theorem isStablyFiniteRing_of_P_73_left_of_P_79_left (h73 : P_73.left R)
    (h79 : P_79.{u}.left R) : IsStablyFiniteRing R := by
  refine ⟨fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun {_ _} _ => Subsingleton.elim _ _⟩
  · exact isDedekindFiniteMonoid_of_P_73_left_of_P_79_left (MP_2_P_73 n hn h73)
      (MP_2_P_79 n hn h79)

/-- **T_100536, mirror** (side codes `2 ∧ 2 ⟹ 0`): *left nonsingular ∧ left FPF ⟹ stably
finite*. -/
theorem T_100536_left : P_73.left R ∧ P_79.{u}.left R → P_42 R := fun ⟨h73, h79⟩ =>
  isStablyFiniteRing_of_P_73_left_of_P_79_left h73 h79

/-- **T_100536** (side codes `3 ∧ 3 ⟹ 0`): *right nonsingular ∧ right FPF ⟹ stably finite*. -/
@[dart_ring_theorem]
theorem T_100536 : P_73.right R ∧ P_79.{u}.right R → P_42 R := fun ⟨h73, h79⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (isStablyFiniteRing_of_P_73_left_of_P_79_left (R := Rᵐᵒᵖ) h73 h79)

end DartLean
