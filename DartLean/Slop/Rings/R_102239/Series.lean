module

public import DartLean.Slop.PowerSeries.SkewPowerSeries
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-! # The subrings of the skew fraction division ring -/

namespace DartLean.R102239.Series

open SkewPowerSeries OreLocalization

variable {K : Type*} [Field K] (σ : K ≃+* K)

abbrev A := SkewPowerSeries K σ.toRingHom

instance : IsDomain (A σ) := isDomain_of_injective σ.injective

private theorem left_comparable (a b : A σ) :
    (∃ c, c * b = a) ∨ ∃ c, c * a = b := by
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by simp [hb]⟩
  obtain ⟨m, hm, ha'⟩ := exists_ord ha
  obtain ⟨n, hn, hb'⟩ := exists_ord hb
  rcases le_total n m with h | h
  · obtain ⟨c, hc, _⟩ := exists_mul_eq_left σ.apply_symm_apply a b n _
      (inv_mul_cancel₀ hn) hb' (fun q hq => ha' q (lt_of_lt_of_le hq h))
    exact Or.inl ⟨c, hc⟩
  · obtain ⟨c, hc, _⟩ := exists_mul_eq_left σ.apply_symm_apply b a m _
      (inv_mul_cancel₀ hm) ha' (fun q hq => hb' q (lt_of_lt_of_le hq h))
    exact Or.inr ⟨c, hc⟩

private theorem right_comparable (a b : A σ) :
    (∃ c, b * c = a) ∨ ∃ c, a * c = b := by
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by simp [hb]⟩
  obtain ⟨m, hm, ha'⟩ := exists_ord ha
  obtain ⟨n, hn, hb'⟩ := exists_ord hb
  rcases le_total n m with h | h
  · obtain ⟨c, hc, _⟩ := exists_mul_eq_right a b n _
      (mul_inv_cancel₀ hn) hb' (fun q hq => ha' q (lt_of_lt_of_le hq h))
    exact Or.inl ⟨c, hc⟩
  · obtain ⟨c, hc, _⟩ := exists_mul_eq_right b a m _
      (mul_inv_cancel₀ hm) ha' (fun q hq => hb' q (lt_of_lt_of_le hq h))
    exact Or.inr ⟨c, hc⟩

noncomputable instance : OreSet (nonZeroDivisors (A σ)) :=
  Classical.choice (nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => by
    rcases left_comparable σ r s with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨c, 1, by simpa using hc.symm⟩
    · have h : c ≠ 0 := by
        rintro rfl
        exact nonZeroDivisors.coe_ne_zero s (by simpa using hc.symm)
      exact ⟨1, ⟨c, mem_nonZeroDivisors_of_ne_zero h⟩, by simpa using hc⟩)

abbrev Q := OreLocalization (nonZeroDivisors (A σ)) (A σ)

noncomputable abbrev numer : A σ →+* Q σ := numeratorRingHom

theorem numer_injective : Function.Injective (numer σ) :=
  numeratorHom_inj fun _ hs _ h => (mul_eq_zero.mp h).resolve_left
    (nonZeroDivisors.coe_ne_zero ⟨_, hs⟩)

private theorem numer_or_inv (q : Q σ) :
    q ∈ (numer σ).range ∨ q⁻¹ ∈ (numer σ).range := by
  induction q using OreLocalization.ind with
  | _ r s =>
    have hq : numer σ (s : A σ) * (r /ₒ s) = numer σ r :=
      OreLocalization.mul_cancel
    have hs : numer σ (s : A σ) ≠ 0 :=
      map_ne_zero_iff _ (numer_injective σ) |>.mpr (nonZeroDivisors.coe_ne_zero s)
    rcases right_comparable σ r s with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, mul_left_cancel₀ hs (by rw [hq, ← map_mul, hc])⟩
    · have hr : r ≠ 0 := by
        rintro rfl
        exact nonZeroDivisors.coe_ne_zero s (by simpa using hc.symm)
      have hr' : numer σ r ≠ 0 := (map_ne_zero_iff _ (numer_injective σ)).mpr hr
      have hh : (r /ₒ s) * numer σ c = 1 := mul_left_cancel₀ hs (by
        rw [← mul_assoc, hq, ← map_mul, hc, mul_one])
      exact Or.inr ⟨c, eq_inv_of_mul_eq_one_right hh⟩

noncomputable def V (O : ValuationSubring K) : Subring (Q σ) :=
  (O.toSubring.comap (constantCoeff (σ := σ.toRingHom))).map (numer σ)

theorem mem_V_iff (O : ValuationSubring K) (f : A σ) :
    numer σ f ∈ V σ O ↔ f.coeff 0 ∈ O := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact (numer_injective σ h) ▸ hg
  · intro h
    exact ⟨f, h, rfl⟩

private theorem inverse_series {a : A σ} (ha : a.coeff 0 ≠ 0) :
    ∃ b : A σ, numer σ b = (numer σ a)⁻¹ ∧ b.coeff 0 = (a.coeff 0)⁻¹ := by
  obtain ⟨b, hb, hb'⟩ := exists_mul_eq_right (1 : A σ) a 0 _
    (mul_inv_cancel₀ ha) (fun _ h => (Nat.not_lt_zero _ h).elim)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  exact ⟨b, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hb, map_one]), by simpa using hb'⟩

theorem total (O : ValuationSubring K) (q : Q σ) : q ∈ V σ O ∨ q⁻¹ ∈ V σ O := by
  by_cases h : q ∈ (numer σ).range
  · obtain ⟨a, rfl⟩ := h
    rcases O.mem_or_inv_mem (a.coeff 0) with h | h
    · exact Or.inl ((mem_V_iff σ O a).mpr h)
    · by_cases ha : a.coeff 0 = 0
      · exact Or.inl ((mem_V_iff σ O a).mpr (ha ▸ O.zero_mem))
      · obtain ⟨b, hb, hb'⟩ := inverse_series σ ha
        exact Or.inr (hb ▸ (mem_V_iff σ O b).mpr (hb' ▸ h))
  · obtain ⟨b, hb⟩ := (numer_or_inv σ q).resolve_left h
    have hb' : b.coeff 0 = 0 := by
      by_contra hn
      obtain ⟨a, ha, _⟩ := inverse_series σ hn
      exact h ⟨a, by rw [ha, hb, inv_inv]⟩
    exact Or.inr (hb ▸ (mem_V_iff σ O b).mpr (hb' ▸ O.zero_mem))

noncomputable def scalar : K →+* Q σ := (numer σ).comp CHom

theorem scalar_injective : Function.Injective (scalar σ) := by
  intro a b h
  have hc : (CHom a : A σ) = CHom b := numer_injective σ h
  have h0 := congrArg (fun x : A σ => x.coeff 0) hc
  change (SkewPowerSeries.C a : A σ).coeff 0 = (SkewPowerSeries.C b : A σ).coeff 0 at h0
  rw [coeff_C, coeff_C, ite_eq_left rfl, ite_eq_left rfl] at h0
  exact h0

noncomputable def t : Q σ := numer σ X

theorem t_ne_zero : t σ ≠ 0 :=
  (map_ne_zero_iff _ (numer_injective σ)).mpr X_ne_zero

theorem scalar_mul_t (a : K) : scalar σ a * t σ = t σ * scalar σ (σ a) := by
  change numer σ (SkewPowerSeries.C a) * numer σ X =
    numer σ X * numer σ (SkewPowerSeries.C (σ a))
  rw [← map_mul, ← map_mul]
  exact congrArg (numer σ) (C_mul_X (σ := σ.toRingHom) a)

@[simp] theorem scalar_mem_V (O : ValuationSubring K) (a : K) :
    scalar σ a ∈ V σ O ↔ a ∈ O := by
  change numer σ (SkewPowerSeries.C a) ∈ V σ O ↔ a ∈ O
  rw [mem_V_iff, coeff_C, ite_eq_left rfl]

theorem t_scalar_mul_mem_V (O : ValuationSubring K) (a : K) {q : Q σ}
    (hq : q ∈ V σ O) : t σ * scalar σ a * q ∈ V σ O := by
  obtain ⟨f, _, rfl⟩ := hq
  change (numer σ X * numer σ (CHom a)) * numer σ f ∈ V σ O
  rw [← map_mul, ← map_mul, mem_V_iff]
  rw [coeff_zero_mul, coeff_zero_mul, coeff_X, ite_eq_right (by decide), zero_mul, zero_mul]
  exact O.zero_mem

theorem scalar_mul_inv_t_notMem (O : ValuationSubring K) {a : K} (ha : a ≠ 0) :
    scalar σ a * (t σ)⁻¹ ∉ V σ O := by
  rintro ⟨f, _, hf⟩
  have h := congrArg (fun q => q * t σ) hf
  change numer σ f * numer σ X = (scalar σ a * (t σ)⁻¹) * t σ at h
  rw [mul_assoc, inv_mul_cancel₀ (t_ne_zero σ), mul_one, ← map_mul] at h
  have heq : f * X = CHom a := numer_injective σ h
  have h0 := congrArg (fun x : A σ => x.coeff 0) heq
  change (f * X).coeff 0 = (SkewPowerSeries.C a : A σ).coeff 0 at h0
  rw [coeff_zero_mul, coeff_X, ite_eq_right (by decide), mul_zero, coeff_C, ite_eq_left rfl] at h0
  exact ha h0.symm

end DartLean.R102239.Series
