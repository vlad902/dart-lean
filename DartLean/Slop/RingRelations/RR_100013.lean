module

public import DartLean.Slop.Products.EvConstTail
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_96.Def

@[expose] public section

namespace DartLean

namespace RR_100013Aux

/-- The identification `S_96 = ℤ` (the prime subring of `ℚ`). -/
noncomputable def eS : S_96 ≃+* ℤ :=
  (RingEquiv.ofBijective (Int.castRingHom ℚ).rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h),
      (Int.castRingHom ℚ).rangeRestrict_surjective⟩).symm

theorem eS_cast (t : S_96) : ((eS t : ℤ) : ℚ) = (t : ℚ) := by
  have h := congrArg Subtype.val (eS.symm_apply_apply t)
  simpa [eS] using h

/-- The tail map `R_96 → ℤ`. -/
noncomputable def τ : R_96 →+* ℤ := eS.toRingHom.comp (EvConst.tail S_96)

theorem τ_eq {a : R_96} {n : ℤ} {N : ℕ} (h : ∀ i ≥ N, a.val i = (n : ℚ)) : τ a = n := by
  apply Int.cast_injective (α := ℚ)
  have := EvConst.tailFun_eq S_96 (a := a) (b := (n : ℚ)) h
  rw [τ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eS_cast]
  exact this

theorem exists_eq (a : R_96) : ∃ N : ℕ, ∀ i ≥ N, a.val i = ((τ a : ℤ) : ℚ) := by
  obtain ⟨b, hb, N, hN⟩ := mem_EvConst.mp a.property
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := hb
  rw [hN i hi, τ_eq hN]
  rfl

theorem mul_apply (a b : R_96) (i : ℕ) : (a * b).val i = a.val i * b.val i := rfl

/-- The idempotents of `R_96` with tail `1`. -/
def S : Submonoid R_96 where
  carrier := {s | τ s = 1 ∧ s * s = s}
  one_mem' := ⟨map_one _, mul_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul, ha, hb, mul_one], ?_⟩
    calc a * b * (a * b) = (a * a) * (b * b) := by ring
      _ = a * b := by rw [ha', hb']

/-- The indicator of `[N, ∞)`, as an element of `R_96`. -/
def indicator (N : ℕ) : R_96 :=
  ⟨fun i => if N ≤ i then 1 else 0, 1, ⟨1, by simp⟩, N, fun i hi => by simp [hi]⟩

theorem indicator_mem (N : ℕ) : indicator N ∈ S := by
  refine ⟨τ_eq (N := N) fun i hi => by simp [indicator, hi], ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : N ≤ i <;> simp [indicator, h, mul_apply]

end RR_100013Aux

open RR_100013Aux in
/-- `RING_000001` (`ℤ`) `LOCALIZATION_OF` `RING_000096` (`R(ℚ, ℤ)`), inverting the idempotents with
eventual value `1` (indicators of cofinite sets): this kills exactly the finitely supported
sequences `⊕ ℚ`, the kernel of the tail map. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100013 : LocalizationOf R_1 R_96 := by
  let _ : Algebra R_96 ℤ := τ.toAlgebra
  have hloc : IsLocalization S ℤ := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs, -⟩
      simp only [RingHom.algebraMap_toAlgebra, hs, isUnit_one]
    · intro z
      refine ⟨(⟨constSeq (z : ℚ), constSeq_mem_EvConst ⟨z, rfl⟩⟩, 1), ?_⟩
      change z * τ (1 : R_96) = τ _
      rw [map_one, mul_one]
      exact (τ_eq (N := 0) fun _ _ => rfl).symm
    · intro a b hab
      simp only [RingHom.algebraMap_toAlgebra] at hab
      obtain ⟨N, hN⟩ := exists_eq a
      obtain ⟨M, hM⟩ := exists_eq b
      refine ⟨⟨indicator (max N M), indicator_mem _⟩, ?_⟩
      apply Subtype.ext
      funext i
      by_cases h : max N M ≤ i
      · have h1 := hN i (le_trans (le_max_left _ _) h)
        have h2 := hM i (le_trans (le_max_right _ _) h)
        simp [indicator, mul_apply, h1, h2, hab]
      · rw [max_le_iff] at h
        simp [indicator, h, mul_apply]
  exact ⟨S, ⟨(IsLocalization.algEquiv S (Localization S) ℤ).symm.toRingEquiv⟩⟩

end DartLean
