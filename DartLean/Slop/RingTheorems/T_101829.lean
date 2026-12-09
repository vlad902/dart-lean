module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.ACCPCorner
public import DartLean.Slop.Completion.LinearCompactThreads
public import DartLean.Slop.Duo.DuoINPerfect
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_89.Meta

@[expose] public section

/-! # Left ACCP from right ACCP in reversible semiperfect left duo rings

On each local factor, a strict ascending chain of principal left ideals gives radical
cofactors `bᵢ` and cumulative prefixes `pᵢ`, with `pᵢ bᵢ = dᵢ pᵢ`. Right ACCP forces
each `dᵢ` into the Jacobson radical. The left annihilators of the prefixes stabilize by
left ACC on annihilators. Reversibility then transports the resulting congruences to a
strict ascending chain of principal right ideals, a contradiction. Semiperfectness and
left duo reduce the general ring to finitely many local corners.

The proof is developed here; no published theorem with this exact implication is known. -/

namespace DartLean

open MulOpposite LinearCompactThreads

variable {R : Type*} [Ring R]

private theorem left_accp_of_isLocalRing [IsLocalRing R] (hduo : P_84.left R)
    (haccR : P_88.right R) (hrev : P_35 R) (hann : P_89.left R) : P_88.left R := by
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
      rw [hg]
      exact Ideal.mem_span_singleton_self _)
    rw [hg] at hm
    exact Ideal.mem_span_singleton'.mp hm
  choose b hb using hfactor
  have hbJ (n : ℕ) : b n ∈ Ring.jacobson R := by
    refine TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr ?_
    rintro ⟨u, hu⟩
    apply hnot (n + 1)
    have hm : g (n + 1) ∈ (I (n + 1)).val := by
      rw [hg]
      exact Ideal.mem_span_singleton_self _
    have he : (↑u⁻¹ : R) * a n = a (n + 1) := by
      rw [← hb, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    change a (n + 1) ∈ (I (n + 1)).val
    rw [← he]
    exact Ideal.mul_mem_left _ _ hm
  let p : ℕ → R := Nat.rec 1 (fun n r => r * b n)
  have hp (n : ℕ) : p n * a n = a 0 := by
    induction n with
    | zero => exact one_mul _
    | succ n ih =>
      change p n * b n * a (n + 1) = a 0
      rw [mul_assoc, hb, ih]
  have hpne (n : ℕ) : p n ≠ 0 := fun h =>
    ha₀ (by simpa [h] using (hp n).symm)
  choose d hd using fun n => DuoIN.duoL hduo (p n) (b n)
  have hdJ (n : ℕ) : d n ∈ Ring.jacobson R :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
      (not_isUnit_of_transport haccR (hpne n) (hbJ n) (hd n))
  let L (n : ℕ) : Ideal R := leftAnnihilator {p n}
  have hLmono (n : ℕ) : L n ≤ L (n + 1) := by
    intro x hx
    apply mem_leftAnnihilator_singleton.mpr
    rw [show p (n + 1) = p n * b n from rfl, ← mul_assoc,
      mem_leftAnnihilator_singleton.mp hx, zero_mul]
  let A (n : ℕ) : LeftAnnihilatorPoset R :=
    ⟨L n, ⟨{p n}, rfl⟩⟩
  have hAmono : Monotone A := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hLmono j)
  obtain ⟨N, hN⟩ :=
    (wellFoundedGT_leftAnnihilatorPoset hann).monotone_chain_condition
      ⟨A, hAmono⟩
  have hLstable (i : ℕ) (hi : N ≤ i) : L N = L i :=
    congrArg Subtype.val (hN i hi)
  have hy_exists (i : ℕ) : ∃ y : R, y * p i = a 0 := by
    obtain ⟨z, hz⟩ := DuoIN.duoL hduo (p i) (a i)
    exact ⟨z, hz.symm.trans (hp i)⟩
  choose y hy using hy_exists
  let z (i : ℕ) := p N * y (N + i)
  let c (i : ℕ) := d (N + i)
  have hz0 : z 0 ≠ 0 := by
    intro hzero
    have hyann : y N * p N = 0 := hrev _ _ (by simpa [z] using hzero)
    exact ha₀ ((hy N).symm.trans hyann)
  have hstep (i : ℕ) : z i = z (i + 1) * c i := by
    let k := N + i
    have hdiff : y k - y (k + 1) * d k ∈ L k := by
      have hnext : y (k + 1) * d k * p k = a 0 := by
        calc
          y (k + 1) * d k * p k = y (k + 1) * (d k * p k) := by rw [mul_assoc]
          _ = y (k + 1) * (p k * b k) := by rw [← hd k]
          _ = y (k + 1) * p (k + 1) := by rfl
          _ = a 0 := hy (k + 1)
      apply mem_leftAnnihilator_singleton.mpr
      rw [sub_mul, hy k, hnext, sub_self]
    have hdiffN : y k - y (k + 1) * d k ∈ L N := by
      exact (hLstable k (by dsimp [k]; exact Nat.le_add_right N i)).symm ▸ hdiff
    have hrev' : p N * (y (N + i) - y (N + (i + 1)) * d (N + i)) = 0 := by
      simpa [k, Nat.add_assoc] using
        hrev _ _ (mem_leftAnnihilator_singleton.mp hdiffN)
    have heq := sub_eq_zero.mp (by simpa [mul_sub] using hrev')
    dsimp [z, c]
    calc
      p N * y (N + i) = p N * (y (N + (i + 1)) * d (N + i)) := heq
      _ = p N * y (N + (i + 1)) * d (N + i) := by rw [← mul_assoc]
  exact false_of_right_radical_chain (R := R) haccR z c hz0
    (fun i => hdJ (N + i)) hstep

@[dart_ring_theorem]
theorem T_101829 :
    P_84.left R ∧ P_88.right R ∧ P_25 R ∧ P_35 R ∧ P_89.left R → P_88.left R := by
  rintro ⟨hduo, haccR, h25, hrev, hann⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · change WellFoundedGT {I : Ideal R // I.IsPrincipal}
    exact wellFounded_iff_isEmpty_descending_chain.mpr
      ⟨fun ⟨f, hf⟩ => (hf 0).ne (Subtype.ext (Subsingleton.elim _ _))⟩
  obtain ⟨n, e, he, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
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
  have hrevCorner : P_35 (he.idem i).Corner := by
    change ∀ a b : (he.idem i).Corner, a * b = 0 → b * a = 0
    intro a b hab
    apply Subtype.ext
    exact hrev a.val b.val (by simpa using congrArg Subtype.val hab)
  exact left_accp_of_isLocalRing (MP_7_P_84 (he.idem i) hduo)
    (ACCPCorner.P_88_right_corner (he.idem i) haccR) hrevCorner
    (MP_7_P_89 (he.idem i) hann)

end DartLean
