module

public import DartLean.Slop.Distributive.DistributivePIOre
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

namespace DartLean.CoherentPIRadical

/-! # Normal powers and maximal ideals of distributive PI domains

Uniform normalizing powers in all chain localizations give global normalization and preserve
maximal-ideal membership for the resulting coefficients.
-/

open DistributiveNoetherianDuo DistributivePIOre OreLocalization MulOpposite nonZeroDivisors

universe u

variable {A : Type u} [Ring A] [IsDomain A]

section

variable [OreSet A⁰]

/-- The power (a^k) normalizes the left chain localization at every maximal left ideal. -/
private def NormalizesLoc (a : A) (k : ℕ) : Prop :=
  ∀ (M : Ideal A) (g : Good M), M.IsMaximal →
    ∀ v ∈ loc g, ∃ w ∈ loc g, ι a ^ k * v = w * ι a ^ k

private theorem normalizesLoc_mul {a : A} {k : ℕ} (h : NormalizesLoc a k) (m : ℕ) :
    NormalizesLoc a (k * m) := fun M g hM => pow_mul_normalizes (loc g) (h M g hM) m

private theorem exists_normalizesLoc (hd : P_104.left A) (hpi : P_51 A) {a : A}
    (ha : a ≠ 0) : ∃ k, 0 < k ∧ NormalizesLoc a k := by
  obtain ⟨d, f, hf, h1, hid⟩ := P51.exists_multilinear hpi
  obtain ⟨t, -, z, hzc, ⟨j, hj⟩, hz⟩ := exists_central_relation hpi hf h1 hid a
  refine ⟨t.factorial, Nat.factorial_pos _, fun M g _ => ?_⟩
  obtain ⟨k, hk1, hkt, hkl⟩ := exists_pow_normalizes (loc g)
    (fun X hX Y hY => loc_comparable hd g hX hY)
    (fun j => ι (z j)) (fun j q => ι_central (hzc j) q) (fun j => ι_mem_loc g _)
    ⟨j, ι_ne_zero hj⟩ (ι_mem_loc g a) (ι_ne_zero ha)
    (by rw [← map_zero (ι : A →+* Qt A), ← hz, map_sum]; simp [map_mul, map_pow])
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk1 hkt
  rw [hm]
  exact pow_mul_normalizes (loc g) hkl m

private theorem exists_normalizing_coefficient (hd : P_104.left A) {a : A} {k : ℕ}
    (h : NormalizesLoc a k) (d : A) : ∃ b, a ^ k * d = b * a ^ k := by
  have hm : a ^ k * d ∈ Ideal.span {a ^ k} := by
    apply DistributiveHelpers.mem_span_singleton_of_forall_isMaximal
    intro M hM
    have g := good_of_distrib hd hM
    obtain ⟨v, hv, he⟩ := h M g hM (ι d) (ι_mem_loc g d)
    obtain ⟨c, b, hc, hcv⟩ := (mem_loc g).mp hv
    refine ⟨c, hc, b, ι_injective ?_⟩
    simp only [map_mul, map_pow]
    rw [he, ← mul_assoc, hcv]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hm
  exact ⟨b, hb.symm⟩

/-- If a local normalizing relation has an invertible right coefficient in the chain
localization, its left coefficient is outside the same maximal ideal. -/
private theorem notMem_of_relation_of_notMem (hd : P_104.left A) {a : A} {k : ℕ}
    (h : NormalizesLoc a k) (ha : a ≠ 0) {M : Ideal A} (hM : M.IsMaximal)
    {d b : A} (he : a ^ k * d = b * a ^ k) (hdM : d ∉ M) : b ∉ M := by
  have g := good_of_distrib hd hM
  have hd0 : (ι d : Qt A) ≠ 0 := ι_ne_zero fun hz => hdM (hz.symm ▸ M.zero_mem)
  obtain ⟨w, hw, he'⟩ := h M g hM (ι d)⁻¹ (inv_mem_loc g hdM)
  have he'' := congrArg (ι : A →+* Qt A) he
  simp only [map_mul, map_pow] at he''
  have hcancel : ι b * w = (1 : Qt A) := by
    apply mul_right_cancel₀ (pow_ne_zero _ (ι_ne_zero ha))
    calc ι b * w * ι a ^ k = ι b * (w * ι a ^ k) := mul_assoc _ _ _
      _ = ι b * (ι a ^ k * (ι d)⁻¹) := by rw [← he']
      _ = ι a ^ k := by rw [← mul_assoc, ← he'', mul_assoc, mul_inv_cancel₀ hd0, mul_one]
      _ = 1 * ι a ^ k := (one_mul _).symm
  obtain ⟨c, t, hc, hcw⟩ := (mem_loc g).mp hw
  have hw' : w * ι b = (1 : Qt A) := (mul_eq_one_comm.mp hcancel)
  have hct : t * b = c := ι_injective (by
    rw [map_mul, ← hcw, mul_assoc, hw', mul_one])
  exact fun hb => hc (hct ▸ M.mul_mem_left t hb)

end

/-- A common positive power of a nonzero element admits left normalizing coefficients that
preserve membership in every maximal right ideal. -/
theorem exists_pow_mul_eq_preserving_right_maximal
    (hdl : P_104.left A) (hdr : P_104.right A) (hpi : P_51 A) {a : A} (ha : a ≠ 0) :
    ∃ k, 0 < k ∧ ∀ d : A, ∃ b : A, a ^ k * d = b * a ^ k ∧
      ∀ (M : Ideal Aᵐᵒᵖ), M.IsMaximal → op d ∈ M → op b ∈ M := by
  let : OreSet A⁰ := (nonempty_oreSet_of_distrib hdl).some
  let : OreSet (Aᵐᵒᵖ)⁰ := (nonempty_oreSet_of_distrib hdr).some
  obtain ⟨l, hl, hlocl⟩ := exists_normalizesLoc hdl hpi ha
  have hao : op a ≠ 0 := fun h => ha (congrArg unop h)
  obtain ⟨r, hr, hlocr⟩ := exists_normalizesLoc (A := Aᵐᵒᵖ) hdr (P_51.symmetric hpi)
    hao
  have hlocl' := normalizesLoc_mul hlocl r
  have hlocr' : NormalizesLoc (op a) (l * r) := by
    rw [Nat.mul_comm]
    exact normalizesLoc_mul hlocr l
  refine ⟨l * r, Nat.mul_pos hl hr, fun d => ?_⟩
  obtain ⟨b, hb⟩ := exists_normalizing_coefficient hdl hlocl' d
  refine ⟨b, hb, fun M hM hdM => ?_⟩
  by_contra hbM
  have he : (op a) ^ (l * r) * op b = op d * (op a) ^ (l * r) := by
    simpa using congrArg op hb.symm
  exact notMem_of_relation_of_notMem hdr hlocr' hao hM he hbM hdM

end DartLean.CoherentPIRadical
