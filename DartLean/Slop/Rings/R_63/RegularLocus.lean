module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Modules.PruferTwoGroup

@[expose] public section

/-! # The regular locus of `RING_000063 = T(ℤ, ℤ(2^∞))`

The primes of `T = ℤ ⋉ M` (`M = ℤ(2^∞)`) are `𝔭 ⋉ M` for `𝔭 ∈ Spec ℤ`, and the regular locus is
exactly the basic open `D((2, 0))`:

* if `(2, 0) ∉ P`, every element `(0, m)` of the kernel of `T ↠ ℤ` is killed by some
  `(2ᴺ, 0) ∉ P`, so `T_P ≅ ℤ_𝔭` is regular (`NotJ2.isRegularLocalRing_comap_of_surjective`);
* if `(2, 0) ∈ P`, every element outside `P` has odd first coordinate, which acts injectively on
  `(0, 1/2)`; this nonzero square-zero element survives in `T_P`, which is not a domain. -/

universe u

open TrivSqZeroExt

namespace DartLean

namespace R_63

/-- The underlying `TrivSqZeroExt` type of `R_63` (definitionally `R_63`). -/
abbrev T : Type u := TrivSqZeroExt ℤ Pru2.PruferTwo.{u}

/-- Every element of `ℤ(2^∞)` is killed by a power of `2`. -/
theorem exists_two_pow_smul_eq_zero (x : Pru2.PruferTwo.{u}) : ∃ N : ℕ, ((2 : ℤ) ^ N) • x = 0 := by
  obtain ⟨k, m, hm⟩ := Pru2.exists_smul_e (Pru2.PruferTwo.equivPru x)
  refine ⟨k, Pru2.PruferTwo.equivPru.injective ?_⟩
  rw [map_zsmul, ← hm, map_zero, smul_comm, Pru2.two_pow_smul_e_self, smul_zero]

/-- The witness `1/2 ∈ ℤ(2^∞)`. -/
def half : Pru2.PruferTwo.{u} := ULift.up (Pru2.e 1)

theorem half_ne_zero : half.{u} ≠ 0 := fun h => Pru2.e_one_ne_zero (congrArg ULift.down h)

/-- An odd integer does not kill `1/2`. -/
theorem odd_smul_half_ne_zero {n : ℤ} (hn : Odd n) : n • half.{u} ≠ 0 := by
  obtain ⟨k, rfl⟩ := hn
  have h2 : (2 : ℤ) • half.{u} = 0 := by
    apply Pru2.PruferTwo.equivPru.injective
    rw [map_zsmul, map_zero]
    exact Pru2.two_pow_smul_e_self 1
  rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add, one_smul]
  exact half_ne_zero

theorem snd_mul' (x y : T.{u}) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [snd_mul, op_smul_eq_smul]

/-- The square-zero ideal lies in every prime. -/
theorem inr_mem (P : Ideal T.{u}) [P.IsPrime] (m : Pru2.PruferTwo.{u}) :
    (inr m : T.{u}) ∈ P :=
  NilKernel.trivSqZeroExt_kerIdeal_le_nilradical.trans (nilradical_le_prime P)
    ((mem_kerIdeal_iff_inr _ _ _).mpr (by simp))

/-- The projection `R_63 ↠ ℤ`. -/
noncomputable abbrev π : T.{u} →+* ℤ := NilKernel.trivFst (D := ℤ) (M := Pru2.PruferTwo.{u})

theorem ker_π_le (P : Ideal T.{u}) [P.IsPrime] : RingHom.ker π.{u} ≤ P := by
  intro x hx
  have : x = inr x.snd := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simpa using hx
    · simp
  rw [this]
  exact inr_mem P _

/-- **The regular locus of `R_63` is `D((2, 0))`.** -/
theorem regularLocus_eq :
    regularLocus T.{u} = (PrimeSpectrum.basicOpen (inl 2 : T.{u}) :
      Set (PrimeSpectrum T.{u})) := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hreg h2
    refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero P (inr half) (by rw [inr_mul_inr])
      (fun s hs hsx => ?_) hreg
    have hodd : Odd s.fst := by
      rcases Int.even_or_odd s.fst with ⟨c, hc⟩ | hc
      · refine absurd ?_ hs
        have : s = inl 2 * inl c + inr s.snd := by
          refine TrivSqZeroExt.ext ?_ ?_
          · simp [hc]; ring
          · simp
        rw [this]
        exact P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ h2) (inr_mem P.asIdeal _)
      · exact hc
    have hsnd := congrArg TrivSqZeroExt.snd hsx
    rw [snd_mul', snd_inr, fst_inr, zero_smul, add_zero, snd_zero] at hsnd
    exact odd_smul_half_ne_zero hodd hsnd
  · intro h2
    change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
    have hker := ker_π_le P.asIdeal
    have hQ : (P.asIdeal.map π).IsPrime :=
      Ideal.map_isPrime_of_surjective (f := π) NilKernel.trivFst_surjective hker
    have hPQ : (P.asIdeal.map π).comap π = P.asIdeal := by
      rw [Ideal.comap_map_of_surjective' π NilKernel.trivFst_surjective, sup_eq_left.mpr hker]
    refine NotJ2.isRegularLocalRing_comap_of_surjective π NilKernel.trivFst_surjective
      (P.asIdeal.map π) P.asIdeal hPQ ?_
    intro x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.asIdeal.primeCompl]
    obtain ⟨N, hN⟩ := exists_two_pow_smul_eq_zero x.snd
    have hx0 : x.fst = 0 := RingHom.mem_ker.mp hx
    refine ⟨⟨inl ((2 : ℤ) ^ N), fun h => h2 (P.isPrime.mem_of_pow_mem N (by rwa [inl_pow]))⟩, ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hx0]
    · rw [snd_mul', fst_inl, snd_inl, hN, smul_zero, add_zero, snd_zero]

/-- The nil prime `0 ⋉ M` avoids `(2, 0)`. -/
theorem kerPrime_mem_basicOpen :
    (⟨RingHom.ker π.{u}, RingHom.ker_isPrime _⟩ : PrimeSpectrum T.{u}) ∈
      PrimeSpectrum.basicOpen (inl 2 : T.{u}) := by
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  rw [RingHom.mem_ker] at h
  exact two_ne_zero (α := ℤ) h

end R_63

end DartLean
