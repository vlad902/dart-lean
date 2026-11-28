module

public import DartLean.Slop.RingTheorems.T_101469
public import DartLean.Slop.RingTheorems.T_101415.Spectrum
public import DartLean.Slop.ChainConditions.JonahACCP

@[expose] public section

/-! # The maximal ideal of a local J-2 ring is finitely generated

* `NotJ2.eq_bot_of_isJ2_of_le_mul`: in a J-2 ring, a nil ideal `N` with `N ≤ N * N` is zero.
  The nilradical of a J-2 ring is T-nilpotent (`IsJ2.exists_prod_eq_zero_of_isNilpotent`, the core
  of `T_101469`), and Nakayama holds for T-nilpotent ideals without finite generation
  (`eq_of_le_sup_smul`).
* `NotJ2.fg_maximalIdeal_of_isJ2`: a local J-2 ring `(R, 𝔪)` has finitely generated `𝔪`.  Choose
  finitely generated `I, F ⊆ 𝔪` with `𝔪 = I + 𝔪²` (finite cotangent space,
  `NotJ2.finite_cotangentSpace_of_isJ2`) and `𝔪 ⊆ √F` (`Spec R` is Noetherian,
  `J2Krull.exists_fg_le_radical`).  In `R ⧸ (I + F)` the image `𝔫` of `𝔪` is nil and `𝔫 ≤ 𝔫²`, so
  `𝔫 = 0` and `𝔪 = I + F`.

No countability or dimension hypothesis is needed (compare
`NotJ2.fg_maximalIdeal_of_isJ2_of_countable`).  A consequence: for every prime `P` of a J-2 ring,
`P R_P` is finitely generated.
-/

universe u

namespace DartLean

namespace NotJ2

variable {R : Type u} [CommRing R]

/-- **A nil ideal `N` of a J-2 ring with `N ≤ N * N` is zero.** -/
theorem eq_bot_of_isJ2_of_le_mul (hJ : IsJ2 R) {N : Ideal R} (hnil : ∀ x ∈ N, IsNilpotent x)
    (hle : N ≤ N * N) : N = ⊥ := by
  have hT : IsLeftTNilpotent N := fun f hf =>
    hJ.exists_prod_eq_zero_of_isNilpotent f fun i => hnil _ (hf i)
  exact eq_of_le_sup_smul (X := R) hT bot_le (by rwa [bot_sup_eq, Ideal.smul_eq_mul])

/-- **The maximal ideal of a local J-2 ring is finitely generated.** -/
theorem fg_maximalIdeal_of_isJ2 [IsLocalRing R] (hJ : IsJ2 R) :
    (IsLocalRing.maximalIdeal R).FG := by
  set 𝔪 := IsLocalRing.maximalIdeal R
  have := finite_cotangentSpace_of_isJ2 hJ
  obtain ⟨I, hIfg, hI𝔪, h𝔪I⟩ := exists_fg_sup_sq_of_finite_cotangentSpace (R := R)
  obtain ⟨F, hFfg, hF𝔪, h𝔪F⟩ := J2Krull.exists_fg_le_radical hJ 𝔪
  set K := I ⊔ F
  let π := Ideal.Quotient.mk K
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hJK : IsJ2 (R ⧸ K) := hJ.of_finiteType inferInstance
  have hIK : I.map π = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_left
  have hbot : 𝔪.map π = ⊥ := by
    refine eq_bot_of_isJ2_of_le_mul hJK (fun x hx => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hx
      obtain ⟨n, hn⟩ := h𝔪F hr
      refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right hn
    · calc 𝔪.map π ≤ (I ⊔ 𝔪 ^ 2).map π := Ideal.map_mono h𝔪I
        _ = 𝔪.map π * 𝔪.map π := by
          rw [Ideal.map_sup, hIK, bot_sup_eq, Ideal.map_pow, sq]
  have h𝔪K : 𝔪 ≤ K := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hbot
    exact hbot
  rw [le_antisymm h𝔪K (sup_le hI𝔪 hF𝔪)]
  exact Submodule.FG.sup hIfg hFfg

end NotJ2

end DartLean
