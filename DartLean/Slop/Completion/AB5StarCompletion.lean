module

public import DartLean.Slop.Completion.AB5StarRing
public import DartLean.Slop.Excellence.CompleteLocalJ2
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.RegularLocalRing.Flat
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Filtration

@[expose] public section

universe u

namespace DartLean

/-! # Noetherian local AB5\* rings are J-1

`AB5Ring.isOpen_regularLocus_of_isNoetherianRing`: let `(A, 𝔪)` be a Noetherian local
ring whose ideal lattice is AB5\*, with completion `Â`.

1. Every ideal `𝔞` of `Â` is extended from `A` (`AB5Ring.map_comap_adicCompletion`).  With
   `Iₙ = (𝔞 + 𝔪ⁿÂ) ∩ A`, the ideals of `Â` above `𝔪ⁿÂ` correspond to those of `A` above `𝔪ⁿ`,
   so `Iₙ + 𝔪ᵏ = I_k` for `n ≥ k`; AB5\* gives `I_k = 𝔪ᵏ + ⋂ₙ Iₙ`, hence
   `𝔞 + 𝔪ᵏÂ = (⋂ₙ Iₙ)Â + 𝔪ᵏÂ` for all `k`, and Krull's intersection theorem in `Â` gives
   `𝔞 = (⋂ₙ Iₙ)Â`.
2. So `Q ↦ Q ∩ A` is a bijection `Spec Â → Spec A` (faithful flatness gives surjectivity) mapping
   `V(𝔞)` onto `V(𝔞 ∩ A)`, and every prime `Q` of `Â` is `(Q ∩ A)Â`.  The flat local map
   `A_p → Â_Q` then carries the maximal ideal onto the maximal ideal, so `A_p` is regular iff
   `Â_Q` is (Matsumura, *Commutative Ring Theory*, Thm 23.7, as
   `TauCeti.isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq`).
3. `Â` is a complete Noetherian local ring, hence J-2 (`IsJ2.of_isAdicComplete`, Stacks 07PJ), so
   its singular locus is closed, and its image `Sing A` is closed.

The argument is this project's.
-/

namespace AB5Ring

open IsLocalRing

/-- **Krull's intersection theorem**, ideal form: in a Noetherian local ring every ideal is closed
in the `𝔪`-adic topology. -/
theorem iInf_sup_pow_le {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (𝔟 : Ideal B) : ⨅ k : ℕ, (𝔟 ⊔ maximalIdeal B ^ k) ≤ 𝔟 := by
  intro x hx
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ 𝔟) (maximalIdeal B)
    (maximalIdeal.isMaximal B).ne_top
  have hmem : (Ideal.Quotient.mk 𝔟 x) ∈
      (⨅ i : ℕ, maximalIdeal B ^ i • ⊤ : Submodule B (B ⧸ 𝔟)) := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx k)
    have : Ideal.Quotient.mk 𝔟 (b + y) = y • (1 : B ⧸ 𝔟) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [h, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **Every ideal of the completion of a Noetherian local AB5\* ring is extended.** -/
theorem map_comap_adicCompletion (hab : IsAB5Star A A)
    (𝔞 : Ideal (AdicCompletion (maximalIdeal A) A)) :
    (𝔞.comap (algebraMap A _)).map (algebraMap A _) = 𝔞 := by
  let ι := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hfg : (maximalIdeal A).FG := (maximalIdeal A).fg_of_isNoetherianRing
  have hmax : maximalIdeal (AdicCompletion (maximalIdeal A) A) = (maximalIdeal A).map ι :=
    AdicCompletion.maximalIdeal_eq_map
  have hcm : ∀ J : Ideal A, (J.map ι).comap ι = J := fun J =>
    Ideal.comap_map_eq_self_of_faithfullyFlat J
  have hsurj : ∀ (n : ℕ) (x : AdicCompletion (maximalIdeal A) A), ∃ a : A,
      x - ι a ∈ (maximalIdeal A ^ n).map ι := by
    intro n x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
    refine ⟨a, ?_⟩
    rw [← AdicCompletion.ker_evalₐ_eq_map_pow hfg n, RingHom.mem_ker, map_sub, ← ha]
    change _ - AdicCompletion.evalₐ (maximalIdeal A) n
      (AdicCompletion.of (maximalIdeal A) A a) = 0
    rw [AdicCompletion.evalₐ_of, sub_self]
  let I : ℕ → Ideal A := fun n => (𝔞 ⊔ (maximalIdeal A ^ n).map ι).comap ι
  have hpow : ∀ n, maximalIdeal A ^ n ≤ I n := fun n => Ideal.map_le_iff_le_comap.mp le_sup_right
  have hmapI : ∀ n, (I n).map ι = 𝔞 ⊔ (maximalIdeal A ^ n).map ι := by
    intro n
    refine le_antisymm Ideal.map_comap_le (sup_le ?_ (Ideal.map_mono (hpow n)))
    intro x hx
    obtain ⟨a, ha⟩ := hsurj n x
    have haI : a ∈ I n := by
      rw [Ideal.mem_comap]
      have : ι a = x - (x - ι a) := by ring
      rw [this]
      exact sub_mem (Ideal.mem_sup_left hx) (Ideal.mem_sup_right ha)
    have : x = ι a + (x - ι a) := by ring
    rw [this]
    exact add_mem (Ideal.mem_map_of_mem ι haI) (Ideal.map_mono (hpow n) ha)
  have hanti : Antitone I := fun m n hmn =>
    Ideal.comap_mono (sup_le_sup_left (Ideal.map_mono (Ideal.pow_le_pow_right hmn)) _)
  have hstab : ∀ k n, k ≤ n → I n ⊔ maximalIdeal A ^ k = I k := by
    intro k n hkn
    rw [← hcm (I n ⊔ maximalIdeal A ^ k), ← hcm (I k), Ideal.map_sup, hmapI, hmapI, sup_assoc,
      sup_eq_right.mpr (Ideal.map_mono (Ideal.pow_le_pow_right hkn) :
        (maximalIdeal A ^ n).map ι ≤ (maximalIdeal A ^ k).map ι)]
  have hkey : ∀ k, I k ≤ maximalIdeal A ^ k ⊔ ⨅ n, I n := by
    intro k
    refine le_trans ?_ (iInf_sup_le hab (maximalIdeal A ^ k) I hanti)
    refine le_iInf fun n => ?_
    rcases le_total k n with hkn | hnk
    · rw [sup_comm, hstab k n hkn]
    · exact (hanti hnk).trans le_sup_right
  set J := ⨅ n, I n
  have hle1 : 𝔞 ≤ J.map ι := by
    refine le_trans ?_ (iInf_sup_pow_le (J.map ι))
    refine le_iInf fun k => ?_
    calc 𝔞 ≤ (I k).map ι := by rw [hmapI]; exact le_sup_left
      _ ≤ (maximalIdeal A ^ k ⊔ J).map ι := Ideal.map_mono (hkey k)
      _ = J.map ι ⊔ maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ k := by rw [Ideal.map_sup, Ideal.map_pow, hmax, sup_comm]
  have hle2 : J.map ι ≤ 𝔞 := by
    refine le_trans ?_ (iInf_sup_pow_le 𝔞)
    refine le_iInf fun k => ?_
    rw [hmax, ← Ideal.map_pow, ← hmapI]
    exact Ideal.map_mono (iInf_le I k)
  rw [le_antisymm hle1 hle2, hcm]

/-- A Noetherian local AB5\* ring is J-1. -/
theorem isOpen_regularLocus_of_isNoetherianRing (hab : IsAB5Star A A) :
    IsOpen (regularLocus A) := by
  set B := AdicCompletion (maximalIdeal A) A
  set ι := algebraMap A B
  let φ := PrimeSpectrum.comap ι
  have hext := map_comap_adicCompletion hab
  have hsurj : Function.Surjective φ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
  have hreg : ∀ Q : PrimeSpectrum B, φ Q ∈ regularLocus A ↔ Q ∈ regularLocus B := by
    intro Q
    let p : Ideal A := Q.asIdeal.comap ι
    have hlo : Q.asIdeal.LiesOver p := ⟨rfl⟩
    let : Algebra (Localization.AtPrime p) (Localization.AtPrime Q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver p Q.asIdeal
    have hmap : (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q.asIdeal)) =
        maximalIdeal (Localization.AtPrime Q.asIdeal) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A B, ← Ideal.map_map,
        hext Q.asIdeal, Localization.AtPrime.map_eq_maximalIdeal]
    exact (TauCeti.isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq hmap).symm
  have hclosed : IsClosed (regularLocus B)ᶜ :=
    IsJ2.of_isAdicComplete B B (by infer_instance)
  rw [← isClosed_compl_iff]
  have hcompl : (regularLocus A)ᶜ = φ '' (regularLocus B)ᶜ := by
    ext p
    obtain ⟨Q, rfl⟩ := hsurj p
    constructor
    · intro h
      exact ⟨Q, fun hQ => h ((hreg Q).mpr hQ), rfl⟩
    · rintro ⟨Q', hQ', hQQ'⟩ h
      rw [← hQQ'] at h
      exact hQ' ((hreg Q').mp h)
  rw [hcompl]
  obtain ⟨𝔟, h𝔟⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  rw [h𝔟]
  have himg : φ '' PrimeSpectrum.zeroLocus (𝔟 : Set B) =
      PrimeSpectrum.zeroLocus ((𝔟.comap ι : Ideal A) : Set A) := by
    ext p
    simp only [Set.mem_image, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact Ideal.comap_mono hQ
    · intro hp
      obtain ⟨Q, rfl⟩ := hsurj p
      refine ⟨Q, ?_, rfl⟩
      rw [← hext 𝔟, ← hext Q.asIdeal]
      exact Ideal.map_mono hp
  rw [himg]
  exact PrimeSpectrum.isClosed_zeroLocus _

end AB5Ring

end DartLean
