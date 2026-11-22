module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100413` — global dimension `2` with a finiteness condition ⟹ coherent

**Citation** (`T_100413/CITE.yaml`): S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer
(1989), Thm 6.3.5 (global dimension `2` and `Max(R)` Noetherian ⟹ coherent), which gives the
semilocal row.  The ACC-annihilator row uses T. Y. Lam, *Lectures on Modules and Rings*, GTM 189,
Thm (11.46) (finitely many minimal primes) in its place; it has no single published source.

**Proof** (`CoherentRules.coherent_of_globalDimension_le_two_of_finite_minimalPrimes`): every
`R_𝔪` is a domain (gl.dim `R_𝔪 ≤ 2`), so distinct minimal primes are comaximal and `R` is
reduced.  There are finitely many minimal primes: with semilocality each is `ker (R → R_𝔪)` for
one of the finitely many maximal `𝔪`; with ACC on annihilators each is an annihilator `ann(t)`
and an infinite family would give a strictly ascending chain of annihilators
(`finite_minimalPrimes_of_acc`).  So `R ≅ ∏ R/𝔭` (CRT).  Each factor `R/𝔭` is `R`-projective,
so `gl.dim R/𝔭 ≤ 2` (restriction of scalars reflects projective dimension), hence coherent
(T_100295); finite products of coherent rings are coherent.

**Statement vs entry:** generalized: global dimension `≤ 2` (`T_100413_le`, `T_100413_acc_le`),
only the **left** global dimension, and in the second row ACC on annihilators on either side
(mirrors: `T_100413_right`, `T_100413_2_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100413, semilocal row, uniform form**: commutative ∧ semilocal ∧ left global dimension
`≤ 2` ⟹ coherent (both sides). -/
theorem T_100413_le (hcomm : P_1 R) (hsl : P_24 R) (hgl : globalDimension.{u} R ≤ 2) :
    P_87.left R ∧ P_87.right R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hl : P_87.left R := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · intro I _
      have : Subsingleton I := inferInstance
      infer_instance
    · exact CoherentRules.coherent_of_globalDimension_le_two_of_finite_maximal hgl
        (CoherentRules.finite_maximal_of_isArtinianRing_quotient hsl)
  exact ⟨hl, P_87.well_defined (RingEquiv.toOpposite R) hl⟩

/-- **T_100413, ACC-annihilator row, uniform form**: commutative ∧ ACC on annihilators (left or
right) ∧ left global dimension `≤ 2` ⟹ coherent (both sides). -/
theorem T_100413_acc_le (hcomm : P_1 R) (hacc : P_89.left R ∨ P_89.right R)
    (hgl : globalDimension.{u} R ≤ 2) : P_87.left R ∧ P_87.right R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hacc' : P_89.left R :=
    hacc.elim id fun h ↦ P_89.well_defined (RingEquiv.toOpposite R).symm h
  have hl : P_87.left R := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · intro I _
      have : Subsingleton I := inferInstance
      infer_instance
    · exact CoherentRules.coherent_of_globalDimension_le_two_of_finite_minimalPrimes hgl
        (CoherentRules.finite_minimalPrimes_of_acc
          (fun m _ ↦ (CoherentRules.localization_of_globalDimension_le_two hgl m).1)
          (wellFoundedGT_leftAnnihilatorPoset (R := R) hacc'))
  exact ⟨hl, P_87.well_defined (RingEquiv.toOpposite R) hl⟩

/-- **T_100413** (`LOG.yaml`): commutative ∧ semilocal ∧ global dimension (left) `= 2` ⟹ coherent
(both sides). -/
@[dart_ring_theorem]
theorem T_100413 : P_1 R ∧ P_24 R ∧ globalDimension.{u} R = 2 → P_87.left R ∧ P_87.right R :=
  fun ⟨hcomm, hsl, hgl⟩ ↦ T_100413_le hcomm hsl hgl.le

/-- **T_100413** (`LOG_2.yaml`): commutative ∧ ACC annihilator (left) ∧ global dimension (left)
`= 2` ⟹ coherent (both sides). -/
@[dart_ring_theorem]
theorem T_100413_2 : P_1 R ∧ P_89.left R ∧ globalDimension.{u} R = 2 →
    P_87.left R ∧ P_87.right R :=
  fun ⟨hcomm, hacc, hgl⟩ ↦ T_100413_acc_le hcomm (Or.inl hacc) hgl.le

/-- The mirror of `T_100413`: **right** global dimension. -/
theorem T_100413_right : P_1 R ∧ P_24 R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 →
    P_87.left R ∧ P_87.right R := by
  rintro ⟨hcomm, hsl, hgl⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100413 ⟨hcomm, hsl, ?_⟩
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R), hgl]

/-- The mirror of `T_100413_2`: ACC annihilator (right) ∧ **right** global dimension. -/
theorem T_100413_2_right : P_1 R ∧ P_89.right R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 →
    P_87.left R ∧ P_87.right R := by
  rintro ⟨hcomm, hacc, hgl⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100413_acc_le hcomm (Or.inr hacc) ?_
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R), hgl]

end DartLean
