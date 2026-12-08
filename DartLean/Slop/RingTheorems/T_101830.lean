module

public import DartLean.Slop.ChainConditions.ACCPCorner
public import DartLean.Slop.Completion.LinearCompactThreads
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Duo.DuoINPerfect

@[expose] public section

/-! # Left linear compactness transfers right ACCP in a left duo ring

Semiperfectness and centrality of idempotents reduce to a local ring. Rewrite each growing
prefix of cofactors of a strict left chain as a radical multiple of the previous prefix,
using right ACCP to exclude unit multiples. The equations expressing the initial element
as a left multiple of each prefix admit compatible solutions by left linear compactness.
Those solutions give a strict right chain. No published source for this rule was found.
-/

namespace DartLean

open MulOpposite LinearCompactThreads

variable {R : Type*} [Ring R]

private theorem false_of_right_radical_chain (hacc : P_88.right R) (a c : ℕ → R)
    (ha : a 0 ≠ 0) (hc : ∀ n, c n ∈ Ring.jacobson R)
    (hstep : ∀ n, a n = a (n + 1) * c n) : False := by
  refine false_of_radical_chain (R := Rᵐᵒᵖ) hacc (op ∘ a) (op ∘ c) (by simpa)
    (fun n => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hc n)) ?_
  exact fun n => congrArg op (hstep n)

private theorem not_isUnit_of_transport (hacc : P_88.right R) {p b d : R}
    (hp : p ≠ 0) (hb : b ∈ Ring.jacobson R) (he : p * b = d * p) : ¬ IsUnit d := by
  rintro ⟨u, rfl⟩
  let a (n : ℕ) := (↑u⁻¹ : R) ^ n * p
  apply false_of_right_radical_chain hacc a (fun _ => b) (by simpa [a]) (fun _ => hb)
  intro n
  change (↑u⁻¹ : R) ^ n * p = ((↑u⁻¹ : R) ^ (n + 1) * p) * b
  rw [mul_assoc, he, pow_succ, mul_assoc ((↑u⁻¹ : R) ^ n), ← mul_assoc (↑u⁻¹ : R),
    Units.inv_mul, one_mul]

private theorem false_of_left_radical_chain [IsLocalRing R] (hduo : P_84.left R)
    (hacc : P_88.right R) (hlc : P_170.left R) (a b : ℕ → R) (ha₀ : a 0 ≠ 0)
    (hbJ : ∀ n, b n ∈ Ring.jacobson R) (hb : ∀ n, b n * a (n + 1) = a n) : False := by
  let p : ℕ → R := Nat.rec 1 (fun n r => r * b n)
  have hp (n : ℕ) : p n * a n = a 0 := by
    induction n with
    | zero => exact one_mul _
    | succ n ih =>
      change p n * b n * a (n + 1) = a 0
      rw [mul_assoc, hb, ih]
  have hpne (n : ℕ) : p n ≠ 0 := fun h => ha₀ (by simpa [h] using (hp n).symm)
  choose d hd using fun n => DuoIN.duoL hduo (p n) (b n)
  have hdJ (n : ℕ) : d n ∈ Ring.jacobson R :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
      (not_isUnit_of_transport hacc (hpne n) (hbJ n) (hd n))
  let X (n : ℕ) : AffineSubspace R R :=
    (AffineSubspace.mk' (a 0) ⊥).comap (LinearMap.mulRight R (p n)).toAffineMap
  have hX (n : ℕ) (y : R) : y ∈ X n ↔ y * p n = a 0 := by
    simp [X, AffineSubspace.mem_comap, vsub_eq_sub, sub_eq_zero, LinearMap.mulRight_apply]
  have hne (n : ℕ) : ∃ y, y ∈ X n := by
    obtain ⟨y, hy⟩ := DuoIN.duoL hduo (p n) (a n)
    exact ⟨y, (hX _ _).mpr (hy.symm.trans (hp n))⟩
  let f (n : ℕ) := (LinearMap.mulRight R (d n)).toAffineMap
  have hmap (n : ℕ) : (X (n + 1)).map (f n) ≤ X n := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hz
    apply (hX n _).mpr
    change y * d n * p n = a 0
    rw [mul_assoc, ← hd n]
    exact (hX (n + 1) y).mp hy
  obtain ⟨y, hy, hstep⟩ := exists_thread (p170_left_iff_isLinearlyCompact R |>.mp hlc) f X hne hmap
  refine false_of_right_radical_chain hacc y d ?_ hdJ fun n => (hstep n).symm
  intro hz
  have hy₀ := (hX 0 _).mp (hy 0)
  rw [hz, zero_mul] at hy₀
  exact ha₀ hy₀.symm

private theorem left_accp_of_isLocalRing [IsLocalRing R] (hduo : P_84.left R)
    (hacc : P_88.right R) (hlc : P_170.left R) : P_88.left R := by
  change WellFoundedGT {I : Ideal R // I.IsPrincipal}
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨I, hI⟩ => ?_⟩
  choose g hg using fun n => (I n).property.principal
  have hnot (n : ℕ) : g (n + 1) ∉ (I n).val := by
    intro hm
    apply (hI n).not_ge
    change (I (n + 1)).val ≤ (I n).val
    rw [hg]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hm
  let a (n : ℕ) := g (n + 1)
  have ha₀ : a 0 ≠ 0 := by
    intro he
    apply hnot 0
    rw [show g (0 + 1) = 0 from he]
    exact zero_mem _
  have hfactor (n : ℕ) : ∃ b, b * a (n + 1) = a n := by
    have hm : g (n + 1) ∈ (I (n + 2)).val := (hI (n + 1)).le (by
      rw [hg]; exact Ideal.mem_span_singleton_self _)
    rw [hg] at hm
    exact Ideal.mem_span_singleton'.mp hm
  choose b hb using hfactor
  have hbJ (n : ℕ) : b n ∈ Ring.jacobson R := by
    refine TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr ?_
    rintro ⟨u, hu⟩
    apply hnot (n + 1)
    have hm : g (n + 1) ∈ (I (n + 1)).val := by rw [hg]; exact Ideal.mem_span_singleton_self _
    have he : (↑u⁻¹ : R) * a n = a (n + 1) := by
      rw [← hb, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    change a (n + 1) ∈ (I (n + 1)).val
    rw [← he]
    exact Ideal.mul_mem_left _ _ hm
  exact false_of_left_radical_chain hduo hacc hlc a b ha₀ hbJ hb

@[dart_ring_theorem]
theorem T_101830 : P_84.left R ∧ P_88.right R ∧ P_170.left R → P_88.left R := by
  rintro ⟨hduo, hacc, hlc⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · change WellFoundedGT {I : Ideal R // I.IsPrincipal}
    exact wellFounded_iff_isEmpty_descending_chain.mpr
      ⟨fun ⟨f, hf⟩ => (hf 0).ne (Subtype.ext (Subsingleton.elim _ _))⟩
  obtain ⟨n, e, he, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (p25_of_isLinearlyCompact ((p170_left_iff_isLinearlyCompact R).mp hlc))
  have hcen : ∀ i, IsMulCentral (e i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (DuoIN.comm_of_duo hduo (he.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hz := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact zero_ne_one hz
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_88
    (fun i => (he.idem i).Corner) (he.ringEquivOfIsMulCentral hcen) fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  exact left_accp_of_isLocalRing (MP_7_P_84 (he.idem i) hduo)
    (ACCPCorner.P_88_right_corner (he.idem i) hacc) (MP_7_P_170 (he.idem i) hlc)

/-- The opposite-ring form of `T_101830`. -/
theorem T_101830_right : P_84.right R ∧ P_88.left R ∧ P_170.right R → P_88.right R :=
  fun ⟨hduo, hacc, hlc⟩ => T_101830 (R := Rᵐᵒᵖ) ⟨hduo, (RingProperty.left_iff_right_op R).mp hacc, hlc⟩

end DartLean
