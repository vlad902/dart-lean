module

public import DartLean.Slop.Modules.HereditaryProductAnnihilators
public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

namespace DartLean

/-! # T_101420

The Jacobson radical of a left hereditary, right principally injective ring has square zero.
A nonzero product of two radical elements would give arbitrarily long strict increase of
product annihilators. The Bass relation module forbids this.
-/

open MulOpposite

variable {R : Type*} [Ring R]

private theorem exists_left_support (hR : IsLeftRickartRing R) (v : R) :
    ∃ p : R, IsIdempotentElem p ∧ p * v = v ∧ ∀ x : R, x * v = 0 ↔ x * p = 0 := by
  obtain ⟨e, he, h⟩ := hR v
  refine ⟨1 - e, ?_, ?_, fun x => ?_⟩
  · change (1 - e) * (1 - e) = 1 - e
    rw [sub_mul, mul_sub, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero, one_mul]
  · rw [sub_mul, one_mul, (h e).mpr he.eq, sub_zero]
  · rw [h, mul_sub, mul_one, sub_eq_zero]
    exact eq_comm

private theorem exists_right_annihilator_growth (hR : IsLeftRickartRing R)
    (hPI : P_95.right R) {z v : R} (hz : z ∈ Ring.jacobson R) (hzv : z * v ≠ 0) :
    ∃ t : R, z * (v * t) ≠ 0 ∧ ∃ x : R, x * v ≠ 0 ∧ x * (v * t) = 0 := by
  classical
  have hPI' (a b : R) (h : ∀ t : R, a * t = 0 → b * t = 0) :
      ∃ c : R, b = c * a := by
    obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp hPI (op a) (op b)
      (fun t ht => unop_injective (h t.unop (by simpa using congrArg unop ht)))
    exact ⟨c.unop, by simpa using congrArg unop hc⟩
  obtain ⟨p, hp, hpv, hann⟩ := exists_left_support hR v
  have hzp : z * p ≠ 0 := fun h => hzv ((hann z).mpr h)
  have hfind : ∃ t : R, (z * p) * t = 0 ∧ p * t ≠ 0 := by
    by_contra! h
    obtain ⟨c, hc⟩ := hPI' (z * p) p h
    have hpJ : p ∈ Ring.jacobson R := by
      rw [hc]
      exact (Ring.jacobson R).mul_mem_left c (Ideal.mul_mem_right p _ hz)
    have hunit := isUnit_one_sub_of_mem_jacobson hpJ
    have hzero : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.eq, sub_self]
    exact hzp (by rw [hunit.mul_right_eq_zero.mp hzero, mul_zero])
  obtain ⟨t, hzt, ht⟩ := hfind
  obtain ⟨q, hq, hqu, ha⟩ := exists_left_support hR (p * t)
  have hpq : p * q = q := by
    have hzero : (1 - p) * (p * t) = 0 := by rw [← mul_assoc, sub_mul, one_mul, hp.eq, sub_self, zero_mul]
    have h := (ha (1 - p)).mp hzero
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  let k := q * p
  have hkp : k * p = k := by change (q * p) * p = q * p; rw [mul_assoc, hp.eq]
  have hpk : p * k = k := by change p * (q * p) = q * p; rw [← mul_assoc, hpq]
  have hk : k * k = k := by change (q * p) * (q * p) = q * p; rw [mul_assoc, ← mul_assoc p q p, hpq, ← mul_assoc, hq.eq]
  have hkt : k * t = p * t := by change (q * p) * t = p * t; rwa [mul_assoc]
  have hk0 : k ≠ 0 := fun he => ht (hkt ▸ (by rw [he, zero_mul] : k * t = 0))
  have hkv : k * v ≠ 0 := fun h => hk0 (hkp ▸ (hann k).mp h)
  have hzk : z * k = 0 := by
    change z * (q * p) = 0
    rw [← mul_assoc, (ha z).mp (by rwa [← mul_assoc]), zero_mul]
  have hn : ¬ ∃ c : R, z * v = c * (k * v) := by
    rintro ⟨c, hc⟩
    have h : (z - c * k) * v = 0 := by rw [sub_mul, mul_assoc, hc, sub_self]
    have hc' := (hann _).mp h
    rw [sub_mul, mul_assoc, hkp, sub_eq_zero] at hc'
    have hzpk : (z * p) * k = 0 := by rwa [mul_assoc, hpk]
    have hck : c * k = 0 := by rwa [hc', mul_assoc, hk] at hzpk
    exact hzp (hc'.trans hck)
  have hchoose : ∃ t : R, (k * v) * t = 0 ∧ (z * v) * t ≠ 0 := by
    by_contra! hh
    exact hn (hPI' _ _ hh)
  obtain ⟨b, hb, hb₀⟩ := hchoose
  exact ⟨b, by simpa [mul_assoc] using hb₀, k, hkv, by simpa [mul_assoc] using hb⟩

/-- The Jacobson radical has square zero under left heredity and right principal injectivity. -/
theorem jacobson_sq_eq_bot_of_leftHereditary_of_rightPInjective
    (hR : P_70.left R) (hPI : P_95.right R) : Ring.jacobson R ^ 2 = ⊥ := by
  classical
  rw [show (2 : ℕ) = 1 + 1 by rfl, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun z hz w hw => (Submodule.mem_bot R).mpr ?_)
  by_contra hzw
  have hRick := isLeftRickartRing_of_isLeftHereditaryRing hR
  refine HereditaryProductAnnihilators.not_strict_growth_of_successors hR
    (Ring.jacobson R) ?_ (fun v => z * v ≠ 0) hw hzw
    (fun _ hv => exists_right_annihilator_growth hRick hPI hz hv)
  intro L hL
  by_contra hbot
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have : Module.Projective R L := hR L
  exact jacobson_smul_top_ne_top_of_projective L hL

@[dart_ring_theorem]
theorem T_101420 : P_70.left R ∧ P_95.right R → P_21 R :=
  fun ⟨hR, hPI⟩ => ⟨2, jacobson_sq_eq_bot_of_leftHereditary_of_rightPInjective hR hPI⟩

end DartLean
