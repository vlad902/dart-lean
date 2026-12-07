module

public import DartLean.Slop.ChainConditions.BjorkFGChain
public import DartLean.Slop.Injectivity.FaithMixed
public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingTheorems.T_94

@[expose] public section

universe u

namespace DartLean

/-! # `T_100407` — right coherent, left perfect, left self-injective ⟺ quasi-Frobenius

## Proof (`⟹`), much shorter than the entry's Chase–Bass–Azumaya–Faith–Walker route

1. Left perfect ⟹ DCC on principal right ideals (Bass's Theorem P,
   `IsLeftPerfectRing.isDCCPrincipalRight`) ⟹ DCC on **finitely generated** right ideals
   (**Björk's theorem**: C. Faith, *Algebra II: Ring Theory*, Springer 1976, Theorem 22.30 and
   18.27.5; J.-E. Björk, *Rings satisfying a minimum condition on principal ideals*, J. Reine
   Angew. Math. 236 (1969) 112–119), formalized in `DartLean/Slop/ChainConditions/BjorkFGChain.lean`.
2. Right coherent ⟹ right annihilators `r(F)` of finite sets are f.g. right ideals; with (1), a
   minimal `r(F)`, `F ⊆ X` finite, equals `r(X)`, so all right annihilators are f.g. and satisfy
   DCC, i.e. **ACC on left annihilators** (`Bjork.P_89_left_of_coherent_op_of_isDCCPrincipalRight`).
3. ACC on left annihilators + left self-injective ⟹ QF, exactly as in `T_618`: Rutter (left
   P-injective + ACC on left annihilators ⟹ right Artinian, N&Y Prop. 5.15) and Faith's mixed
   theorem (right Noetherian + left self-injective ⟹ left Noetherian, Lam *Lectures* (15.1)).

Self-injectivity is used only in step 3; steps 1–2 show more generally that a right coherent left
perfect ring has ACC on left annihilators.  (`⟸`: QF rings are Artinian, hence semiprimary and
perfect, Noetherian hence coherent, and self-injective.)  No extra hypothesis (not even
`Nontrivial`) is needed.  No published source for the combined statement was located; the
citation (`T_100407/CITE.yaml`) points at Björk's theorem, the one ingredient not already in DaRT's
rule base.  This settles Faith's conjecture for right coherent rings in the left perfect, left
self-injective case.
-/

variable {R : Type u} [Ring R]

/-- **Generalization found while formalizing T_100407** (`T_100407/LOG.yaml`, `87:3 ∧ 82:2 ⟹ 89:2`):
a right coherent, left perfect ring has ACC on left annihilators.  No self-injectivity needed;
Björk's theorem + right coherence (steps 1–2 of the module docstring).  Together with the
existing "ACC on left annihilators + left self-injective ⟹ QF" this makes the `⟹` of T_100407
derivable. -/
@[dart_ring_theorem]
theorem T_100407 : P_87.right R ∧ P_82.left R → P_89.left R := fun ⟨hcoh, hperf⟩ =>
  Bjork.P_89_left_of_coherent_op_of_isDCCPrincipalRight hcoh
    (isLeftPerfectRing_iff_isArtinianRing.mpr ⟨hperf.1, isLeftTNilpotent_iff_old.mpr hperf.2⟩).isDCCPrincipalRight

/-- Left-handed core: right coherent ∧ left perfect ∧ left self-injective ⟹ QF. -/
theorem P_19_of_coherent_right_of_perfect_left_of_injective (hcoh : P_87.right R)
    (hperf : P_82.left R) (hinj : P_80.left R) : P_19 R := by
  have hacc : P_89.left R := T_100407 ⟨hcoh, hperf⟩
  have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_pInjective hacc (pInjective_of_injective hinj)
  exact ⟨isNoetherianRing_of_isNoetherianRing_op_of_injective inferInstance hinj, hinj⟩

/-- QF ⟹ right coherent (QF rings are right Noetherian). -/
theorem P_87_right_of_P_19 (h : P_19 R) : P_87.right R := by
  have h' : P_19 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_19).mp h
  have : IsNoetherianRing Rᵐᵒᵖ := h'.1
  intro I hI
  have : Module.Finite Rᵐᵒᵖ I := Module.Finite.iff_fg.2 hI
  exact Module.finitePresentation_of_finite _ _

/-- **T_100407**: *coherent (right) ∧ perfect (left) ∧ self-injective (left) ⟺ quasi-Frobenius*. -/
theorem T_100407_iff : P_87.right R ∧ P_82.left R ∧ P_80.left R ↔ P_19 R := by
  refine ⟨fun ⟨h1, h2, h3⟩ => P_19_of_coherent_right_of_perfect_left_of_injective h1 h2 h3,
    fun h => ⟨P_87_right_of_P_19 h, ?_, h.2⟩⟩
  have : IsArtinianRing R := isArtinianRing_of_P_19 h
  exact (T_94 (R := R) (inferInstance : IsSemiprimaryRing R)).1

/-- The DaRT mirror of **T_100407** (`symmetric: false`): *coherent (left) ∧ perfect (right) ∧
self-injective (right) ⟺ quasi-Frobenius*. -/
theorem T_100407_mirror : P_87.left R ∧ P_82.right R ∧ P_80.right R ↔ P_19 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_19, ← T_100407_iff (R := Rᵐᵒᵖ)]
  exact and_congr (RingProperty.left_iff_right_op R)
    (and_congr Iff.rfl (RingProperty.right_iff_left_op R))

end DartLean
