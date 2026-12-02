module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-! # Annihilator ACC and principal injectivity imply semi-Noetherianity

Maximize the left annihilator of a multiplier whose image on the given ideal is nonzero.
Right principal injectivity then makes every nonzero cyclic submodule of that image simple.
The cyclic version of the argument appears in Nicholson–Yousif, *Quasi-Frobenius Rings*,
Lemma 8.6(2). The proof here chooses a single multiplier for the whole ideal.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101635 : P_89.left R ∧ P_95.right R → P_176.left R := by
  rintro ⟨hacc, hpi⟩
  apply BezoutACCP.P_176_left_of_forall_covBy
  intro I hI
  let ann (y : R) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator {y}, {y}, rfl⟩
  let S : Set (LeftAnnihilatorPoset R) :=
    {A | ∃ y : R, (∃ i : I, (i : R) * y ≠ 0) ∧ A = ann y}
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨ann 1, 1, ⟨⟨i, hi⟩, by simpa using hi0⟩, rfl⟩
  have hwf := wellFoundedGT_leftAnnihilatorPoset hacc
  obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ := hwf.has_min S hS
  let f : I →ₗ[R] R := (LinearMap.mulRight R y).comp I.subtype
  let J := LinearMap.range f
  have hf (i : I) : f i = (i : R) * y := rfl
  have hgen (i : I) (t : R) (ht : t * f i ≠ 0) : ∃ c : R, f i = c * (t * f i) := by
    have hcomp (v : R) (hv : (t * f i) * v = 0) : f i * v = 0 := by
      by_contra hv'
      apply hmax (ann (y * v))
      · exact ⟨y * v, ⟨i, by simpa only [hf, mul_assoc] using hv'⟩, rfl⟩
      · change leftAnnihilator {y} < leftAnnihilator {y * v}
        apply lt_of_le_not_ge (leftAnnihilator_singleton_le_mul_right y v)
        intro h
        have hmem : t * (i : R) ∈ leftAnnihilator {y * v} :=
          mem_leftAnnihilator_singleton.mpr (by simpa only [hf, mul_assoc] using hv)
        exact ht (by simpa only [hf, mul_assoc] using mem_leftAnnihilator_singleton.mp (h hmem))
    obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp hpi (op (t * f i)) (op (f i))
      fun v hv => op_injective.eq_iff.mpr (hcomp (unop v) (congrArg unop hv))
    exact ⟨unop c, congrArg unop hc⟩
  have hJ : IsSemisimpleModule R J := by
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    apply top_unique
    intro z _
    obtain ⟨i, hi⟩ := z.property
    by_cases hz : z = 0
    · simp [hz]
    apply (le_sSup (s := {K : Submodule R J | IsSimpleModule R K})
      (a := R ∙ z) ?_) (Submodule.mem_span_singleton_self z)
    apply isSimpleModule_iff_isAtom.mpr
    refine isAtom_iff_le_of_ge.mpr ⟨by simpa using hz, ?_⟩
    intro K hK hKle
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hKle hw)
    have ht : t * f i ≠ 0 := by
      intro he
      apply hw0
      apply Subtype.ext
      change t * (z : R) = 0
      rwa [← hi]
    obtain ⟨c, hc⟩ := hgen i t ht
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have heq : z = c • (t • z) := Subtype.ext (by
      change (z : R) = c * (t * (z : R))
      rwa [← hi])
    rw [heq]
    exact K.smul_mem c hw
  let : Nontrivial J := by
    obtain ⟨i, hi⟩ := hy
    exact nontrivial_of_ne (f.rangeRestrict i) 0 (fun h => hi (congrArg Subtype.val h))
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R J)).resolve_left bot_ne_top
  have hc := Submodule.comap_covBy_of_surjective f.surjective_rangeRestrict (covBy_top_iff.mpr hM)
  exact ⟨(M.comap f.rangeRestrict).map I.subtype, by
    simpa [Submodule.map_top] using Submodule.map_covBy_of_injective I.injective_subtype hc⟩

/-- The opposite-ring form, with right annihilator ACC and left principal injectivity. -/
theorem T_101635_mirror : P_89.right R ∧ P_95.left R → P_176.right R :=
  fun ⟨hacc, hpi⟩ => T_101635 (R := Rᵐᵒᵖ) ⟨hacc, RingProperty.right_op_of_left R hpi⟩

end DartLean
