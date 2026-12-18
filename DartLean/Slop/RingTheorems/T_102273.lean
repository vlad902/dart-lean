module

public import DartLean.Slop.RingTheorems.T_102273.Bezout
public import DartLean.Slop.RingTheorems.T_102273.Descent
public import DartLean.Slop.RingTheorems.T_102273.QCReduction
public import DartLean.Slop.RingTheorems.T_57
public import DartLean.Slop.RingTheorems.T_100785
public import DartLean.Slop.RingTheorems.T_101762

@[expose] public section

universe u

/-! # `T_102273` — left hereditary ∧ right quasi-continuous ⟹ right semi-Noetherian

**Statement.** *"ring is hereditary on the left AND ring is quasi-continuous on the right ===>
ring is semi-Noetherian on the right"* (`T_102273/LOG.yaml`; `symmetric: false`, so the mirror
`T_102273_mirror` is also stated). Semi-Noetherian means that every nonzero right ideal has a
maximal submodule.

**Proof.** No published source is known; the proof is this project's own. All steps are carried
out in `A := Rᵐᵒᵖ`, where right ideals of `R` are left ideals of `A`. The files under
`T_102273/` hold the steps.

1. *QC reduction* (`QCReduction.lean`). A right hereditary, left quasi-continuous ring is
   nonsingular CS with finite uniform dimension. It splits off a von Neumann regular corner
   (`J = 0`, hence semi-Noetherian) and finitely many corners `e A e` at minimal central
   idempotents, which are right hereditary left Ore domains. So it suffices to treat the domain
   case **R1**: a right hereditary left Ore domain `A` is left semi-Noetherian.
2. *Rank-one duals* (`Duals.lean`, `DCC.lean`). With `Q` the division ring of left fractions,
   functionals on a left ideal `P` are right multiplications by elements of
   `dual P = {q | P q ⊆ A}`. By Small's theorem (L. W. Small, *Semihereditary rings*, Bull. AMS 73
   (1967), 656–658) finitely generated left ideals are projective, so they have dual bases
   `∑ q_k p_k = 1` and are reflexive. Projectivity of the union of the right ideals `a · dual P_i`
   gives DCC on finitely generated left ideals containing a fixed `a ≠ 0`, hence DCC on principal
   left ideals of every `A ⧸ H`, `H ≠ 0` two-sided.
3. *Bass's Theorem P* (`ChainConditions/BassPrincipalLeft.lean`; H. Bass, *Finitistic
   dimension and a homological generalization of semi-primary rings*, Trans. AMS 95 (1960),
   466–488, Theorem P). If
   `J(A) = 0`, then `A` is semi-Noetherian directly. Otherwise `A ⧸ J(A)` has DCC on principal
   left ideals, so `A` is semilocal.
4. *Block descent* (`Corner.lean`, `Descent.lean`). If some nonzero finitely generated `P` is not
   a generator, its endomorphism ring `C = {q | P q ⊆ P}` is again a right hereditary left Ore
   domain (a corner of a matrix ring over `A`). Small's nilpotence theorem applied to `A ⧸ trace P`
   gives `J(A)^m ≤ trace P`. From this, a counterexample `A` yields a counterexample `C`, and `C`
   has strictly fewer maximal two-sided ideals. Strong induction on that number rules this out
   (below).
5. *Bézout step* (`Bezout.lean`). If every nonzero finitely generated left ideal is a generator,
   then comparing the lengths of the tops `P ⧸ M P` with those of `A ⧸ M`, over the finitely many
   maximal two-sided ideals `M`, gives `P ≅ A`. So `A` is left Bézout.
6. *Finish.* A left Bézout ring with finite left uniform dimension (`T_57`) and ACC on principal
   right ideals (`T_100785_right`) is left semi-Noetherian by `T_101762`.

**Sharpness.** Weakening "right quasi-continuous" to "right CS" (`P_110.right`) fails (e.g.
`R_100713`), and so does weakening "left hereditary" to "left semihereditary" (`P_71.left`). The
domain case R1 follows from `HeredOre.P_176_right_of_heredOre`, since a right Ore domain is
right quasi-continuous.
-/


/-! ## Hereditary Ore domains are semi-Noetherian (R1)

The domain case **R1**: a left
hereditary right Ore domain is right semi-Noetherian. As in `Duals.lean` everything is stated in
the opposite ring `A := Rᵐᵒᵖ`, where it reads: a right hereditary left Ore domain `A` is left
semi-Noetherian (`P_176_left_of_heredOre`).

**Proof** (strong induction on the number of maximal two-sided ideals of `A`). Suppose `A` is
not left semi-Noetherian.

1. `J(A) ≠ 0`, since a semiprimitive ring is semi-Noetherian (`P_176_of_jacobson_eq_bot`).
   So `A ⧸ J(A)` has DCC on principal left ideals (`wellFoundedLT_principal_quotient`, built on
   the dual-basis DCC of `DCC.lean`), and Bass's Theorem P makes `A` semilocal
   (`P_24_of_wf_quotient`).
2. Every nonzero finitely generated left ideal `P` is a generator (`trace P = ⊤`). Otherwise its
   endomorphism ring `C = endo P` is again a right hereditary left Ore domain
   (`endo_P_70_right`, `endo_P_69_left`), it is not left semi-Noetherian (`not_P_176_endo`), and
   it has fewer maximal two-sided ideals than `A` (`ncard_coatoms_endo_lt`). This contradicts the
   induction hypothesis.
3. So `A` is left Bézout (`isBezout_of_trace_eq_top`). It also has finite left uniform dimension
   (`T_57`) and ACC on principal right ideals (`T_100785_right`). Now `T_101762` makes `A` left
   semi-Noetherian, a contradiction.

The ingredients are Bass's Theorem P (H. Bass, *Finitistic dimension and a homological
generalization of semi-primary rings*, Trans. AMS 95 (1960), 466–488) and Small's theorem
(L. W. Small, *Semihereditary rings*, Bull. AMS 73 (1967), 656–658). The argument is this
project's own.
-/


namespace DartLean.HeredOre

open OreLocalization

/-- R1 with a fixed number `n` of maximal two-sided ideals, by strong induction on `n`. -/
private theorem P_176_left_of_ncard (n : ℕ) :
    ∀ (A : Type u) [Ring A], P_70.right A → P_69.left A →
      {M : TwoSidedIdeal A | IsCoatom M}.ncard = n → P_176.left A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ h70 h69 hn
  obtain ⟨hdom, ⟨hore⟩⟩ := h69
  by_contra hbad
  -- Step 1: `A` is semilocal
  have hJ : Ring.jacobson A ≠ ⊥ := fun h => hbad (P_176_of_jacobson_eq_bot h)
  have h24 : P_24 A :=
    P_24_of_wf_quotient (wellFoundedLT_principal_quotient h70 (Ring.jacobson A) hJ)
  -- Step 2: every nonzero finitely generated left ideal is a generator
  have hgen : ∀ P : Ideal A, P.FG → P ≠ ⊥ → trace P = ⊤ := by
    intro P hfg hP
    by_contra hT
    have hlt := (ncard_coatoms_endo_lt h70 h24 hfg hP hT).2
    rw [hn] at hlt
    exact not_P_176_endo h70 h24 hbad hfg hP
      (ih _ hlt (endo P) (endo_P_70_right h70 hfg hP) (endo_P_69_left hP) rfl)
  -- Step 3: `A` is left Bézout, hence semi-Noetherian by `T_101762`
  have h67 : P_67.left A := isBezout_of_trace_eq_top h70 h24 hgen
  have h69 : P_69.left A := ⟨hdom, ⟨hore⟩⟩
  have h85 : P_85.left A :=
    (RingProperty.left_iff_right_op A).mpr (T_273.mp (RingProperty.right_op_of_left A h69)).2
  exact hbad (T_101762 ⟨T_57 h69, h67, T_100785_right ⟨h70, h85⟩⟩).1

/-- A right hereditary left Ore domain is left semi-Noetherian. -/
theorem P_176_left_of_heredOre {A : Type u} [Ring A] (h70 : P_70.right A) (h69 : P_69.left A) :
    P_176.left A :=
  P_176_left_of_ncard _ A h70 h69 rfl

/-- A left hereditary right Ore domain is right semi-Noetherian. (It follows from `T_102273`,
since a right Ore domain is right quasi-continuous.) -/
theorem P_176_right_of_heredOre {R : Type u} [Ring R] :
    P_70.left R ∧ P_69.right R → P_176.right R := fun ⟨h70, h69⟩ =>
  P_176_left_of_heredOre (A := Rᵐᵒᵖ) ((RingProperty.left_iff_right_op R).mp h70) h69

end DartLean.HeredOre

namespace DartLean

/-- `2:70 ∧ 3:109 ⟹ 3:176`: *a left hereditary, right quasi-continuous ring is right
semi-Noetherian.* The mirror (`3:70 ∧ 2:109 ⟹ 2:176`) is `T_102273_mirror`. -/
@[dart_ring_theorem]
theorem T_102273 {R : Type u} [Ring R] : P_70.left R ∧ P_109.right R → P_176.right R :=
  HeredOre.T_102273_of_R1 fun _ _ h70 h69 => HeredOre.P_176_left_of_heredOre h70 h69

/-- Mirror (`3:70 ∧ 2:109 ⟹ 2:176`): a right hereditary, left quasi-continuous ring is left
semi-Noetherian. -/
theorem T_102273_mirror {R : Type u} [Ring R] : P_70.right R ∧ P_109.left R → P_176.left R :=
  HeredOre.T_102273_mirror_of_R1 fun _ _ h70 h69 => HeredOre.P_176_left_of_heredOre h70 h69

end DartLean
