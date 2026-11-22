module

public import DartLean.Slop.Rings.R_43.Socle

@[expose] public section

namespace DartLean

open TrivSqZeroExt

/-! # `RING_000043` has an essential socle (`PROP_000101`, recorded **true**)

DART's reason: *"not hard to verify that for every `(n,x) ∉ M` you can pick `y ∈ M` such that
`(n,x)(0,y) = (0, ny) ≠ 0`."*  That is the first case below, with `y = single p 1` for a prime
`p ∤ n`.  The case `(n,x) ∈ M` that DART leaves implicit is handled by
`R_43.exists_prime_killed_multiple`: a nonzero `x ∈ ⨁_p ℤ/p` has a nonzero integer multiple
killed by a prime, and such an element spans a *minimal* ideal, hence one inside the socle. -/

theorem P_101_R_43_left : P_101.left (TrivSqZeroExt ℤ R_43M) := by
  intro I hI
  obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rcases eq_or_ne (fst z) 0 with hfz | hfz
  · -- `z = (0, m)` with `m ≠ 0`
    have hzeq : z = inr (snd z) := TrivSqZeroExt.ext (by rw [hfz, fst_inr]) (by rw [snd_inr])
    have hm : snd z ≠ 0 := fun h => hz0 (by rw [hzeq, h]; exact TrivSqZeroExt.inr_zero _)
    obtain ⟨n, q, hne, hkill⟩ := R_43.exists_prime_killed_multiple hm
    have hatom : IsAtom (Ideal.span {(inr (n • snd z) : TrivSqZeroExt ℤ R_43M)}) :=
      R_43.isAtom_span_inr hne hkill
    have hsoc : (inr (n • snd z) : TrivSqZeroExt ℤ R_43M) ∈ Ring.socle (TrivSqZeroExt ℤ R_43M) := by
      rw [socle_eq_sSup_atoms]
      have hle : Ideal.span {(inr (n • snd z) : TrivSqZeroExt ℤ R_43M)}
          ≤ sSup {p : Ideal (TrivSqZeroExt ℤ R_43M) | IsAtom p} := le_sSup hatom
      exact hle (Ideal.mem_span_singleton_self _)
    have hmemI : (inr (n • snd z) : TrivSqZeroExt ℤ R_43M) ∈ I := by
      rw [← R_43.zsmul_inr, ← hzeq, zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ hzI
    intro hbot
    have := hbot ▸ (Submodule.mem_inf.mpr ⟨hsoc, hmemI⟩)
    rw [Ideal.mem_bot] at this
    exact hne (by
      have h2 := congrArg TrivSqZeroExt.snd this
      rwa [snd_inr, snd_zero] at h2)
  · obtain ⟨p, hp⟩ := R_43.exists_prime_not_dvd _ hfz
    obtain ⟨hmemK, hne⟩ := R_43.mem_K_of_mul z hp
    intro hbot
    have := hbot ▸ (Submodule.mem_inf.mpr
      ⟨R_43.K_le_socle p hmemK, Ideal.mul_mem_right _ _ hzI⟩)
    rw [Ideal.mem_bot] at this
    exact hne this

/-- **`RING_000043` has an essential left socle.** -/
@[dart_ring_property]
theorem P_101_left_R_43 : P_101.left R_43 := P_101_R_43_left

/-- **`RING_000043` has an essential right socle**, by commutativity from `P_101_left_R_43`
(`R_43` is commutative). -/
@[dart_ring_property]
theorem P_101_right_R_43 : P_101.right R_43 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_101_left_R_43

end DartLean
