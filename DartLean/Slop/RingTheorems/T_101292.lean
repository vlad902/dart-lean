module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_570
public import DartLean.Slop.RingTheorems.T_101293.BezoutMcCoyCorners

@[expose] public section

namespace DartLean

/-! # `T_101292` — left Bézout, left McCoy, and left nonsingular imply Abelian

A left regular element generates an essential left ideal in a directly finite left
Bézout ring. The shared Peirce decomposition writes a corner element `q` as `a b q`
with `1 - a b` left regular, so the left annihilator of `q` is essential. The same
reasoning applied at the new idempotent puts `a b` in the left singular ideal. If that
ideal is contained in the Jacobson radical, then `1 - a b` is a unit and `q = 0`.

This is the project's own proof. A search for the stated nonsingularity implication
found no literature source.
-/

namespace BezoutMcCoyCorners

variable {R : Type*} [Ring R]

/-- In a directly finite left Bézout ring, an element with zero left annihilator
generates an essential left ideal. -/
private theorem isEssential_span_of_left_regular [IsBezout R] [IsDedekindFiniteMonoid R]
    {z : R} (hz : ∀ r : R, r * z = 0 → r = 0) : IsEssential (Ideal.span {z}) := by
  classical
  intro K hK hdisj
  obtain ⟨x, hxK, hx⟩ := (Submodule.ne_bot_iff K).mp hK
  let I : Ideal R := Ideal.span {z, x}
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG I ⟨{z, x}, by simp [I]⟩).principal
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  have hxI : x ∈ I := Ideal.subset_span (by simp)
  have hdI : d ∈ I := hd ▸ Submodule.mem_span_singleton_self d
  rw [hd, Ideal.mem_span_singleton'] at hzI hxI
  obtain ⟨a, ha⟩ := hzI
  obtain ⟨b, hb⟩ := hxI
  obtain ⟨v, w, hvw⟩ := Submodule.mem_span_pair.mp hdI
  simp only [smul_eq_mul] at hvw
  have hav : (1 - a * v) * z = (a * w) * x := by
    calc (1 - a * v) * z = a * ((v * z + w * x) - v * z) := by
          rw [hvw, sub_mul, one_mul, mul_sub, ha, mul_assoc]
      _ = (a * w) * x := by rw [add_sub_cancel_left, mul_assoc]
  have huv : (1 - a * v) * z = 0 := by
    have hm : (1 - a * v) * z ∈ (Ideal.span {z}) ⊓ K :=
      ⟨Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, hav ▸ (Ideal.mul_mem_left K _ hxK)⟩
    rwa [hdisj, Submodule.mem_bot] at hm
  have hav₁ : a * v = 1 := (sub_eq_zero.mp (hz _ huv)).symm
  have hva : v * a = 1 := mul_eq_one_comm.mp hav₁
  have hw : w * x = 0 := by
    have hz' : (a * w) * x = 0 := hav.symm.trans huv
    calc w * x = v * ((a * w) * x) := by rw [← mul_assoc v, ← mul_assoc v, hva, one_mul]
      _ = 0 := by rw [hz', mul_zero]
  have hmem : x ∈ (Ideal.span {z}) ⊓ K := by
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨b * v, ?_⟩, hxK⟩
    rwa [mul_assoc, ← add_zero (v * z), ← hw, hvw]
  rw [hdisj, Submodule.mem_bot] at hmem
  exact hx hmem

/-- Every off-diagonal element in a left Bézout left McCoy ring is left singular. -/
theorem isEssential_leftAnnihilator_of_corner [IsBezout R] (hm : P_156.left R)
    {e q : R} (he : IsIdempotentElem e) (heq : e * q = q) (hqe : q * e = 0) :
    IsEssential (leftAnnihilator {q}) := by
  let _ : IsDedekindFiniteMonoid R := T_570 hm
  obtain ⟨p, a, b, ha, hag, hgb, _, hab⟩ := exists_split he heq hqe
  have hreg : ∀ z : R, z * (1 - a * b) = 0 → z = 0 := by
    intro z hz
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    exact p.eq_zero_of_fixed hm ha hag hgb hz.symm
  refine (isEssential_span_of_left_regular hreg).mono (Ideal.span_le.mpr ?_)
  apply Set.singleton_subset_iff.mpr
  exact mem_leftAnnihilator_singleton.mpr (by rw [sub_mul, one_mul, hab, sub_self])

/-- Left Bézout and left McCoy imply Abelian whenever the left singular ideal
is contained in the Jacobson radical. -/
theorem abelian_of_singular_subset_jacobson [IsBezout R] (hm : P_156.left R)
    (hJ : ∀ x ∈ singularIdeal R, x ∈ Ring.jacobson R) : P_40 R := by
  by_contra hn
  obtain ⟨e, x, he, hx⟩ := exists_nonzero_corner hn
  let q := e * x * (1 - e)
  have heq : e * q = q := by dsimp [q]; rw [← mul_assoc, ← mul_assoc, he.eq]
  have hqe : q * e = 0 := by
    dsimp [q]
    rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  obtain ⟨p, a, b, ha, hag, _, _, hab⟩ := exists_split he heq hqe
  have hs := isEssential_leftAnnihilator_of_corner hm p.target_idempotent
    (q := p.t * a) (by rw [← mul_assoc, p.target_t]) (by rw [mul_assoc, hag, mul_zero])
  have hsa : p.s * (p.t * a) = a := by rw [← mul_assoc, p.st, ha]
  have habJ : a * b ∈ Ring.jacobson R := by
    apply hJ
    rw [mem_singularIdeal]
    exact isEssential_leftAnnihilator_mul_right (hsa ▸ isEssential_leftAnnihilator_mul hs p.s) b
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson habJ
  have hzero : (1 - a * b) * q = 0 := by rw [sub_mul, one_mul, hab, sub_self]
  apply hx
  change q = 0
  calc q = ↑u⁻¹ * ((1 - a * b) * q) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hzero, mul_zero]

end BezoutMcCoyCorners

variable {R : Type*} [Ring R]

/-- Left Bézout and left McCoy with left nonsingularity imply Abelian. -/
@[dart_ring_theorem]
theorem T_101292 : P_67.left R ∧ P_156.left R ∧ P_73.left R → P_40 R := by
  rintro ⟨hb, hm, hs⟩
  have : IsBezout R := hb
  apply BezoutMcCoyCorners.abelian_of_singular_subset_jacobson hm
  intro x hx
  rw [(show IsLeftNonsingular R from hs) x (mem_singularIdeal.mp hx)]
  exact zero_mem _

/-- Mirror of `T_101292`. -/
theorem T_101292_mirror : P_67.right R ∧ P_156.right R ∧ P_73.right R → P_40 R := by
  rintro ⟨hb, hm, hs⟩
  exact (SymmetricRingProperty.symmetric_iff R P_40).mpr (T_101292 (R := Rᵐᵒᵖ) ⟨hb, hm, hs⟩)

end DartLean
