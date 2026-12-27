module

public import DartLean.Slop.Counterexamples.Baccella1980Lemma43
public import DartLean.Slop.Rings.R_101578.Properties
public import DartLean.Slop.Rings.R_101578.Subsets

@[expose] public section

/-! # Baccella 1980 Thm 4.5, Baccella 1984 Thm 2.5 and Tuganbaev 3.2(2): the right-hand versions
are false

1. G. Baccella, *On flat factor rings and fully right idempotent rings*, Ann. Univ. Ferrara Sez.
   VII (N.S.) **26** (1980) 125–141, **Theorem 4.5**: "For a ring R the following conditions are
   equivalent: (a) R is fully right idempotent and has finite right (resp. left) dimension.
   (b) R is a fully right idempotent right (resp. left) Goldie ring. (c) R is isomorphic to a
   direct product of finitely many simple right (resp. left) Goldie rings." Refuted (right
   version): (a) ⟹ (b) and (a) ⟹ (c).
2. G. Baccella, *Generalized V-rings and von Neumann regular rings*, Rend. Sem. Mat. Univ. Padova
   **72** (1984) 117–133, **Theorem 2.5**: "Given a ring R, the following conditions are
   equivalent: (1) R is a semiprime right GV-ring with finite right (resp. left) Goldie dimension.
   (2) R is a semiprime right GV-ring and R is a right (resp. left) Goldie ring. (3) R is
   isomorphic to a direct product of finitely many simple right V-rings which are right (resp.
   left) Goldie rings." Refuted (right version): (1) ⟹ (2), and also (1) ⟹ (3).
3. A. A. Tuganbaev, "Max rings and V-rings", in *Handbook of Algebra*, Vol. 3 (M. Hazewinkel, ed.),
   Elsevier, 2003, **3.2 (2)**: "If A is a semiprime right GV-ring, then A is right (resp. left)
   finite-dimensional ⟺ A is a right (resp. left) Goldie ring ⟺ A is a finite direct product of
   simple right V-rings which are right (resp. left) Goldie rings." Refuted (right half):
   right finite-dimensional ⟹ right Goldie, and ⟹ finite product of simple right V right Goldie
   rings.

Definitions as in the papers: a ring is a right GV-ring if all simple singular right modules are
injective (Baccella 1984, §1); fully right idempotent: `a² = a` for every right ideal `a`
(`FullyRightIdempotent`); "finite right (Goldie) dimension" / "right finite-dimensional": `R_R`
contains no infinite direct sum of nonzero submodules (`P_85.right`). Tuganbaev defines a right
Goldie ring as a right finite-dimensional ring with the maximum condition on right annihilators,
which is `P_86.right`. Baccella 1980 defines it as a right order in a semisimple ring, which by
Goldie's theorem is semiprime ∧ `P_86.right`; we use the weaker conclusion `P_86.right` throughout,
so the refutations below are at least as strong as the literal ones.

**Counterexample**: `R_101578ᵒᵖ` is prime (hence semiprime),
right V (hence fully right idempotent and right GV), right uniform (hence of finite right
dimension), and not right Goldie. It is not a finite product of simple rings at all: it is prime,
which forces at most one factor, and not simple (its ideal `Uᵒᵖ` is proper and nonzero).

The left-hand versions are true (`P_86_left_of_P_75_right_of_P_85_left`). Bergman's ring (Medina-Bárcenas–Özcan, Taiwanese
J. Math. 22 (2018), Remark 5.17) is not fully right idempotent and does not refute Thm 4.5. -/

universe u

namespace DartLean

open R_101578 MulOpposite

/-- **Right GV-ring** (Baccella 1984, §1; Hirano's generalized V-ring): every simple singular right
`R`-module is injective. Right `R`-modules are `Rᵐᵒᵖ`-modules, and `singularSubmodule Rᵐᵒᵖ M` is
the singular submodule of the right module `M`. -/
def RightGVRing (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
    singularSubmodule Rᵐᵒᵖ M = ⊤ → Module.Injective Rᵐᵒᵖ M

/-- A right V ring is a right GV-ring: every simple right module is injective (Villamayor). -/
theorem rightGVRing_of_P_75_right {R : Type u} [Ring R] (h : P_75.right R) : RightGVRing R :=
  fun _ _ _ _ _ => Module.Baer.injective (P75.baer_of_simple h)

/-- `R` is isomorphic to a direct product of finitely many simple rings satisfying `P`. -/
def IsFinProdSimple (R : Type) [Ring R] (P : (S : Type) → [Ring S] → Prop) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Type) (_ : ∀ i, Ring (S i)),
    (∀ i, IsSimpleRing (S i) ∧ P (S i)) ∧ Nonempty (R ≃+* ∀ i, S i)

/-- A nontrivial prime ring with a non-injective ring map to a nontrivial ring (i.e. a ring that is
not simple) is not a finite product of simple rings: primeness allows at most one factor, and then
`R` would be simple. -/
theorem not_isFinProdSimple_of_P_9 {R : Type} [Ring R] [Nontrivial R] (h9 : P_9 R)
    {A : Type} [Semiring A] [Nontrivial A] (f : R →+* A) (hf : ¬ Function.Injective f)
    (P : (S : Type) → [Ring S] → Prop) : ¬ IsFinProdSimple R P := by
  rintro ⟨n, S, _, hS, ⟨e⟩⟩
  have : ∀ i, IsSimpleRing (S i) := fun i => (hS i).1
  obtain ⟨i₀⟩ : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact not_subsingleton R e.injective.subsingleton
  have hsingle : ∀ i : Fin n, e.symm (Pi.single i 1) ≠ 0 := fun i h => by
    have h' : (Pi.single i 1 : ∀ j, S j) = 0 := by
      simpa using congrArg e h
    have h1 := congrFun h' i
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hj
    have key : ∀ r : R, e.symm (Pi.single i₀ 1) * r * e.symm (Pi.single j 1) = 0 := by
      intro r
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, map_zero]
      funext l
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases hl : l = i₀
      · subst hl
        rw [Pi.single_eq_of_ne (Ne.symm hj), mul_zero]
      · rw [Pi.single_eq_of_ne hl, zero_mul, zero_mul]
    rcases h9 _ _ key with h | h
    · exact hsingle i₀ h
    · exact hsingle j h
  let : Unique (Fin n) := ⟨⟨i₀⟩, hall⟩
  let g : S default →+* A := f.comp (e.symm.toRingHom.comp (RingEquiv.piUnique S).symm.toRingHom)
  have hg : Function.Injective g := g.injective
  have hx : ∀ z, g (RingEquiv.piUnique S (e z)) = f z := fun z => by
    simp only [g, RingHom.comp_apply]
    change f (e.symm ((RingEquiv.piUnique S).symm ((RingEquiv.piUnique S) (e z)))) = f z
    rw [(RingEquiv.piUnique S).symm_apply_apply, e.symm_apply_apply]
  refine hf fun x y hxy => e.injective ((RingEquiv.piUnique S).injective (hg ?_))
  rw [hx, hx, hxy]

/-- The augmentation `R_101578ᵒᵖ → F_∞` is not injective (its kernel is `Uᵒᵖ ≠ 0`). -/
theorem R_101578.augOp_not_injective (prm : R_101578.Param) :
    ¬ Function.Injective (R_101578.augOp prm) := by
  intro hinj
  apply R_101578_op_rightSingularIdeal_ne_bot prm
  ext z
  rw [TwoSidedIdeal.mem_bot]
  constructor
  · intro hz
    have hz' : z ∈ ((singularIdeal (R_101578 prm)ᵐᵒᵖᵐᵒᵖ).unop).asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr hz
    rw [R_101578.op_rightSingularIdeal_asIdeal_eq_ker, RingHom.mem_ker] at hz'
    exact hinj (by rw [hz', map_zero])
  · rintro rfl
    exact TwoSidedIdeal.zero_mem _

/-- `R_101578ᵒᵖ` is not a finite direct product of simple rings. -/
theorem R_101578_op_not_isFinProdSimple (prm : R_101578.Param) (P : (S : Type) → [Ring S] → Prop) :
    ¬ IsFinProdSimple (R_101578 prm)ᵐᵒᵖ P :=
  not_isFinProdSimple_of_P_9 (P_9_R_101578_op prm) (R_101578.augOp prm) (R_101578.augOp_not_injective prm) P

/-- `R_101578ᵒᵖ` is fully right idempotent. -/
theorem fullyRightIdempotent_R_101578_op (prm : R_101578.Param) :
    FullyRightIdempotent (R_101578 prm)ᵐᵒᵖ :=
  fullyRightIdempotent_of_P_75_right (P_75_right_R_101578_op prm)

/-- `R_101578ᵒᵖ` is a right GV-ring. -/
theorem rightGVRing_R_101578_op (prm : R_101578.Param) : RightGVRing (R_101578 prm)ᵐᵒᵖ :=
  rightGVRing_of_P_75_right (P_75_right_R_101578_op prm)

/-- **Baccella 1980, Thm 4.5 (a) ⟹ (b), right version, is false**: a fully right idempotent ring
of finite right dimension need not be (fully right idempotent and) right Goldie. Witness:
`R_101578ᵒᵖ`. -/
theorem not_baccella1980_thm45_a_imp_b :
    ¬ ∀ (R : Type) [Ring R], FullyRightIdempotent R → P_85.right R →
      FullyRightIdempotent R ∧ P_86.right R := fun h =>
  not_P_86_right_R_101578_op ⟨ℚ⟩
    (h _ (fullyRightIdempotent_R_101578_op ⟨ℚ⟩) (P_85_right_R_101578_op ⟨ℚ⟩)).2

/-- **Baccella 1980, Thm 4.5 (a) ⟹ (c), right version, is false**: a fully right idempotent ring
of finite right dimension need not be a finite direct product of simple right Goldie rings.
Witness: `R_101578ᵒᵖ`. -/
theorem not_baccella1980_thm45_a_imp_c :
    ¬ ∀ (R : Type) [Ring R], FullyRightIdempotent R → P_85.right R →
      IsFinProdSimple R (fun S _ => P_86.right S) := fun h =>
  R_101578_op_not_isFinProdSimple ⟨ℚ⟩ _
    (h _ (fullyRightIdempotent_R_101578_op ⟨ℚ⟩) (P_85_right_R_101578_op ⟨ℚ⟩))

/-- **Baccella 1984, Thm 2.5 (1) ⟹ (2), right version, is false**: a semiprime right GV-ring with
finite right Goldie dimension need not be right Goldie. Witness: `R_101578ᵒᵖ`. -/
theorem not_baccella1984_thm25_1_imp_2 :
    ¬ ∀ (R : Type) [Ring R], P_11 R → RightGVRing R → P_85.right R →
      P_11 R ∧ RightGVRing R ∧ P_86.right R := fun h =>
  not_P_86_right_R_101578_op ⟨ℚ⟩
    (h _ (P_11_R_101578_op ⟨ℚ⟩) (rightGVRing_R_101578_op ⟨ℚ⟩) (P_85_right_R_101578_op ⟨ℚ⟩)).2.2

/-- **Baccella 1984, Thm 2.5 (1) ⟹ (3), right version, is false**: such a ring need not be a
finite direct product of simple right V right Goldie rings. Witness: `R_101578ᵒᵖ`. -/
theorem not_baccella1984_thm25_1_imp_3 :
    ¬ ∀ (R : Type) [Ring R], P_11 R → RightGVRing R → P_85.right R →
      IsFinProdSimple R (fun S _ => P_75.right S ∧ P_86.right S) := fun h =>
  R_101578_op_not_isFinProdSimple ⟨ℚ⟩ _
    (h _ (P_11_R_101578_op ⟨ℚ⟩) (rightGVRing_R_101578_op ⟨ℚ⟩) (P_85_right_R_101578_op ⟨ℚ⟩))

/-- **Tuganbaev 2003, 3.2 (2), right half, is false**: a semiprime right GV-ring that is right
finite-dimensional need not be right Goldie. Witness: `R_101578ᵒᵖ`. -/
theorem not_tuganbaev2003_3_2_2 :
    ¬ ∀ (R : Type) [Ring R], P_11 R → RightGVRing R → P_85.right R → P_86.right R := fun h =>
  not_P_86_right_R_101578_op ⟨ℚ⟩
    (h _ (P_11_R_101578_op ⟨ℚ⟩) (rightGVRing_R_101578_op ⟨ℚ⟩) (P_85_right_R_101578_op ⟨ℚ⟩))

end DartLean
