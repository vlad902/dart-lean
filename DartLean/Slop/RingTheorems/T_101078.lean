module

public import DartLean.Slop.RingTheorems.T_100813
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101078` — left distributive ∧ right ACCP ∧ semiperfect ⟹ left principal ideal ring

**Proof.**
1. Idempotents of a left distributive ring are central (A. A. Tuganbaev, *Semidistributive
   Modules and Rings*, Kluwer 1998, 5.14(1); `isCentral_of_isIdempotentElem_of_distrib`).  A
   semiperfect ring has a complete set of orthogonal local idempotents `εᵢ`, so
   `R ≅ ∏ εᵢ R εᵢ` with every factor a local ring.
2. Each factor is left distributive (`MP_7_P_104`), so by Stephenson's criterion
   (`α a ∈ R b`, `(1 - α) b ∈ R a`, and `α` or `1 - α` is a unit) it is left uniserial
   (`DistributiveCrossNoeth.P_76_left_of_local`).
3. Each factor has ACC on principal right ideals (`MP_7_P_88` for `Rᵐᵒᵖ`).
4. `T_100813` (left uniserial ∧ right ACCP ⟹ left PIR) applies to every factor, and a
   finite product of left PIRs is a left PIR (`MP_5_P_66`).

Each step is standard, but no source states the combination, so the citation is empty.
-/

namespace T101078

open MulOpposite

variable {R : Type u} [Ring R]

/-- Right ACCP passes to every corner. -/
theorem P_88_right_corner {e : R} (he : IsIdempotentElem e) (h : P_88.right R) :
    P_88.right he.Corner :=
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  P_88.well_defined (opCornerEquiv' he he').symm (MP_7_P_88 he' h)

end T101078

open T101078

variable {R : Type u} [Ring R]

/-- **T_101078**: *left distributive ∧ right ACCP ∧ semiperfect ⟹ left principal ideal ring.* -/
@[dart_ring_theorem]
theorem T_101078 : P_104.left R ∧ P_88.right R ∧ P_25 R → P_66.left R := by
  rintro ⟨hd, h88, h25⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z =>
      (isCentral_of_isIdempotentElem_of_distrib hd (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_66 (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  exact T_100813
    ⟨@DistributiveCrossNoeth.P_76_left_of_local _ _ hlocal (MP_7_P_104 (hco.idem i) hd),
    P_88_right_corner (hco.idem i) h88⟩

/-- The mirror of `T_101078` (DaRT applies it, since the LOG row has `symmetric: false`):
*right distributive ∧ left ACCP ∧ semiperfect ⟹ right principal ideal ring.* -/
theorem T_101078_mirror : P_104.right R ∧ P_88.left R ∧ P_25 R → P_66.right R :=
  fun ⟨hd, h88, h25⟩ => T_101078 (R := Rᵐᵒᵖ) ⟨hd, RingProperty.right_op_of_left R h88,
    P_25.symmetric h25⟩

end DartLean
