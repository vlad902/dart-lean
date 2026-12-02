module

public import DartLean.Slop.Radicals.FibredChainCore
public import DartLean.Slop.Distributive.DistributiveChainTwoPrimal
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.Annihilators.Annihilator

@[expose] public section

/-! # FPF compactness for strict annihilator growth

The annihilator constraints of a chain of principal right cosets give a submodule of
`R × R` by taking the union of the graphs of the associated right multipliers.
Its quotient is a faithful two-generator module. The FPF condition over a local
ring provides a unit coefficient, hence a single multiplier satisfying every
annihilator constraint. Strict growth recovers actual membership in each coset.
-/

namespace DartLean.ChainFPF

open FibredChain ChainTwoPrimal

universe u v

variable {R : Type u} [Ring R]

private theorem eq_mul_of_clelem {w w' z z' a : R}
    (h : CosetLE w z w' z') (ha : a * z' = 0) : a * z = 0 ∧ a * w = a * w' := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := h
  refine ⟨by rw [hs, ← mul_assoc, ha, zero_mul], sub_eq_zero.mp ?_⟩
  rw [← mul_sub, hr, ← mul_assoc, ha, zero_mul]

theorem compact_of_strict [IsLocalRing R] (hc : RChain R) (hfpf : P_79.left R)
    {ι : Type v} (w z : ι → R)
    (hchain : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i))
    (hnext : ∀ i, ∃ j, CosetLE (w j) (z j) (w i) (z i) ∧
      leftAnnihilator {z i} < leftAnnihilator {z j}) :
    ∃ c, ∀ i, ∃ r, c - w i = z i * r := by
  classical
  by_cases hn : Nonempty ι
  · let i₀ : ι := Classical.choice hn
    obtain ⟨j₀, _, hj₀⟩ := hnext i₀
    obtain ⟨m, hm, hmi⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hj₀)
    rw [mem_leftAnnihilator_singleton] at hm hmi
    have hm₀ : m ≠ 0 := by intro h; exact hmi (by rw [h, zero_mul])
    let G : Submodule R (R × R) :=
      { carrier := {v | ∃ i, v.1 * z i = 0 ∧ v.2 = -(v.1 * w i)}
        zero_mem' := ⟨i₀, by simp⟩
        add_mem' := by
          rintro a b ⟨i, hai, hai'⟩ ⟨j, hbj, hbj'⟩
          rcases hchain i j with hij | hji
          · obtain ⟨hb, hb'⟩ := eq_mul_of_clelem hij hbj
            exact ⟨i, by simp [add_mul, hai, hb], by simp [add_mul, hai', hbj', hb', add_comm]⟩
          · obtain ⟨ha, ha'⟩ := eq_mul_of_clelem hji hai
            exact ⟨j, by simp [add_mul, ha, hbj], by simp [add_mul, hai', hbj', ha', add_comm]⟩
        smul_mem' := by
          rintro r a ⟨i, ha, ha'⟩
          exact ⟨i, by simp [smul_eq_mul, mul_assoc, ha],
            by simp [smul_eq_mul, mul_assoc, ha']⟩ }
    have key (a : R) (ha : G.mkQ (0, a) = 0) : a = 0 := by
      obtain ⟨i, _, hi⟩ := (Submodule.Quotient.mk_eq_zero G).mp ha
      simpa using hi
    let : FaithfulSMul R ((R × R) ⧸ G) := ⟨fun {a b} h => by
      have hh := h (G.mkQ (0, 1))
      have hh' : G.mkQ (0, a - b) = 0 := by
        rw [show ((0, a - b) : R × R) = a • (0, 1) - b • (0, 1) by simp [smul_eq_mul],
          map_sub, map_smul, map_smul, hh, sub_self]
      exact sub_eq_zero.mp (key _ hh')⟩
    let J := IsLocalRing.nonunitsIdeal R
    have hpq : ∃ f : ((R × R) ⧸ G) →ₗ[R] R,
        IsUnit (f (G.mkQ (1, 0))) ∨ IsUnit (f (G.mkQ (0, 1))) := by
      by_contra! h
      have htr := FPFKasch.one_mem_of_trace (N := (R × R) ⧸ G) hfpf J (fun f v => ?_)
      · exact (show ¬ IsUnit (1 : R) from htr) isUnit_one
      obtain ⟨⟨a, b⟩, rfl⟩ := G.mkQ_surjective v
      obtain ⟨hp, hq⟩ := h f
      have hab : ((a, b) : R × R) = a • (1, 0) + b • (0, 1) := by simp [smul_eq_mul]
      rw [hab, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      exact J.add_mem (J.smul_mem a hp) (J.smul_mem b hq)
    obtain ⟨f, hf⟩ := hpq
    set p := f (G.mkQ (1, 0))
    set q := f (G.mkQ (0, 1))
    have hrel (i : ι) (a : R) (ha : a * z i = 0) : a * p = a * w i * q := by
      have hk : G.mkQ (a, -(a * w i)) = 0 :=
        (Submodule.Quotient.mk_eq_zero G).mpr ⟨i, ha, rfl⟩
      have hpair : ((a, -(a * w i)) : R × R) = a • (1, 0) - (a * w i) • (0, 1) := by
        simp [smul_eq_mul]
      apply sub_eq_zero.mp
      have h := congrArg f hk
      rw [hpair, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, map_zero] at h
      exact h
    have hq : IsUnit q := by
      by_contra hnq
      have hp : IsUnit p := hf.resolve_right hnq
      have hqJ : IsJ q := mem_jacobson_iff_isUnit.mp (IsLocalRing.mem_jacobson_of_not_isUnit hnq)
      have hj := hqJ.mul_left (w j₀)
      have hu : IsUnit (p - w j₀ * q) := by
        simpa [sub_eq_add_neg] using hj.isUnit_add hp (-1)
      have he : m * (p - w j₀ * q) = 0 := by rw [mul_sub, ← mul_assoc, hrel j₀ m hm, sub_self]
      exact hm₀ (hu.mul_left_eq_zero.mp he)
    obtain ⟨Q, hQ⟩ := hq
    let c := p * (↑Q⁻¹ : R)
    have hc' (i : ι) (a : R) (ha : a * z i = 0) : a * (c - w i) = 0 := by
      rw [mul_sub, ← mul_assoc, hrel i a ha, ← hQ, mul_assoc, Units.mul_inv, mul_one, sub_self]
    refine ⟨c, fun i => ?_⟩
    obtain ⟨j, ⟨⟨s, hs⟩, _⟩, hlt⟩ := hnext i
    have hmem : ∃ r, c - w j = z i * r := by
      rcases hc (c - w j) (z i) with h | ⟨r, hr⟩
      · exact h
      · exfalso
        refine (not_le_of_gt hlt) (fun a ha => ?_)
        rw [mem_leftAnnihilator_singleton] at ha ⊢
        rw [hr, ← mul_assoc, hc' j a ha, zero_mul]
    obtain ⟨r, hr⟩ := hmem
    refine ⟨r + s, ?_⟩
    rw [mul_add, ← hr, ← hs]
    abel
  · exact ⟨0, fun i => (hn ⟨i⟩).elim⟩

end DartLean.ChainFPF
