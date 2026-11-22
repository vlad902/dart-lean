module

public import DartLean.Slop.Rings.R_52.Def
public import DartLean.Slop.Rings.R_52.Socle
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_52_nilpotents_eq : nilpotents R_52 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_52_jacobson_eq : Ring.jacobson R_52 = ⊥ :=
  jacobson_eq_bot_of_boolean R_52_mul_self

@[dart_ring_fact]
theorem R_52_singularIdeal_eq : singularIdeal R_52 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_52_isLeftNonsingular

@[dart_ring_fact]
theorem R_52_singularIdeal_op_eq : singularIdeal R_52ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (isLeftNonsingular_of_isReduced inferInstance)

/-- The ideal of finitely supported sequences (the direct sum `⊕ 𝔽₂`) in `R_52`. -/
def R_52_finSupp : Ideal R_52 where
  carrier := {x | ∃ N, ∀ n, N ≤ n → x.val n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      change x.val n + y.val n = 0
      rw [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn), add_zero]⟩
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    exact ⟨N, fun n hn => by
      change c.val n * x.val n = 0
      rw [hN n hn, mul_zero]⟩

/-- The left socle of `RING_000052` is the direct sum `⊕ 𝔽₂`: the finitely supported sequences. -/
theorem R_52_mem_socle_iff (x : R_52) :
    x ∈ Ring.socle R_52 ↔ ∃ N, ∀ n, N ≤ n → x.val n = 0 := by
  constructor
  · intro hx
    have hle : Ring.socle R_52 ≤ R_52_finSupp := by
      rw [socle_eq_sSup_atoms]
      refine sSup_le fun I hI => ?_
      obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
      obtain ⟨n, hn⟩ : ∃ n, y.val n ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hy0 (Subtype.ext (funext hc))
      have hval : y.val n = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases (y.val n)).resolve_left hn
      have hye : y * R_52_e n = R_52_e n := by
        refine (R_52_mul_e y n).resolve_left fun hzero => ?_
        have h1 : (y * R_52_e n).val n = (0 : R_52).val n := by rw [hzero]
        rw [show ((y * R_52_e n).val n) = y.val n * (R_52_e n).val n from rfl, R_52_e_apply,
          hval] at h1
        simp at h1
      have heI : R_52_e n ∈ I := by
        rw [← hye]; exact Ideal.mul_mem_right _ I hyI
      have hspan : Ideal.span {R_52_e n} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 heI
      have hIeq : I = Ideal.span {R_52_e n} :=
        ((hI.le_iff.mp hspan).resolve_left (R_52_isAtom_span_e n).1).symm
      rw [hIeq, Ideal.span_singleton_le_iff_mem]
      exact ⟨n + 1, fun m hm => by
        rw [R_52_e_apply]
        simp only [ite_eq_right_iff, one_ne_zero]
        omega⟩
    exact hle hx
  · rintro ⟨N, hN⟩
    have hsum : x = ∑ n ∈ Finset.range N, x * R_52_e n := by
      refine Subtype.ext (funext fun m => ?_)
      have hev : ∀ s : Finset ℕ, (∑ n ∈ s, x * R_52_e n).val m
          = ∑ n ∈ s, (x * R_52_e n).val m := fun s =>
        map_sum ((Pi.evalRingHom _ m).comp evConstSubring₂.subtype) _ s
      rw [hev]
      simp only [show ∀ n, (x * R_52_e n).val m = x.val m * (R_52_e n).val m from fun _ => rfl,
        R_52_e_apply]
      by_cases hm : m < N
      · simp [hm]
      · rw [hN m (not_lt.mp hm)]; simp
    rw [hsum]
    exact Submodule.sum_mem _ fun n _ => Ideal.mul_mem_left _ _ (R_52_e_mem_socle n)

/-- `Ring.socle R_52` as a set (`R_52_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_52_socle_eq :
    (Ring.socle R_52 : Set R_52) = {x : R_52 | ∃ N, ∀ n, N ≤ n → x.val n = 0} :=
  Set.ext fun y => R_52_mem_socle_iff (x := y)

/-- The right socle of the commutative ring `R_52`, read off the left one (`R_52_socle_eq`). -/
@[dart_ring_fact]
theorem R_52_socle_op_eq :
    (Ring.socle R_52ᵐᵒᵖ : Set R_52ᵐᵒᵖ) = MulOpposite.op '' {x : R_52 | ∃ N, ∀ n, N ≤ n → x.val n = 0}
      :=
  coe_socle_op_eq _ (R_52_socle_eq)

@[dart_ring_fact]
theorem R_52_units_eq : units R_52 = {1} := units_eq_of_boolean R_52_mul_self

@[dart_ring_fact]
theorem R_52_zeroDivisors_eq : zeroDivisors R_52 = {1}ᶜ := zeroDivisors_eq_of_boolean R_52_mul_self

end DartLean
