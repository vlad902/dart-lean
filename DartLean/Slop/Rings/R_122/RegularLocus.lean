module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_122.TorsionWitness
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Rings.R_122.Def

@[expose] public section

/-! # The regular locus of `RING_000122 = T(ℤ_[2], ℚ_[2]/ℤ_[2])`

`Spec R_122` has two points: the nil prime `0 ⋉ M` and the maximal ideal.  The regular locus is
exactly the basic open `D((2, 0))`:

* a prime `P ∌ (2, 0)` has every element of the form `(0, m)` (a nonzero first coordinate is
  `2ᵛ·unit`), and `(0, m)` is killed by `(2ᴺ, 0) ∉ P`, so `R_P` is a field;
* a prime `P ∋ (2, 0)` contains every element with non-unit first coordinate, so the square-zero
  element `(0, 1/2)` survives in `R_P`, which is therefore not a domain.

Also: every element of `ℚ_[2]/ℤ_[2]` is killed by a power of `2`
(`DartLean.Zpinf.exists_two_pow_smul_eq_zero`). -/

open TrivSqZeroExt

namespace DartLean

namespace R_122

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_122` (definitionally `R_122`). -/
local notation "T" => TrivSqZeroExt ℤ_[2] Zpinf

/-- The square-zero ideal lies in every prime. -/
theorem inr_mem (P : Ideal T) [hP : P.IsPrime] (m : Zpinf) : (inr m : T) ∈ P :=
  nilradical_le_prime P (mem_nilradical.mpr (R_122.isNilpotent_of_fst_eq_zero (fst_inr _ _)))

theorem inl_fst_mem (P : Ideal T) [P.IsPrime] {x : T} (hx : x ∈ P) :
    (inl x.fst : T) ∈ P := by
  have : (inl x.fst : T) = x - inr x.snd := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  rw [this]
  exact P.sub_mem hx (inr_mem P _)

/-- In a prime avoiding `(2, 0)`, every element has first coordinate `0`. -/
theorem fst_eq_zero_of_mem (P : Ideal T) [hP : P.IsPrime] (h2 : (inl 2 : T) ∉ P)
    {x : T} (hx : x ∈ P) : x.fst = 0 := by
  by_contra h0
  obtain ⟨u, v, huv⟩ : ∃ (u : ℤ_[2]ˣ) (v : ℕ), x.fst = u * 2 ^ v :=
    ⟨_, _, by simpa using PadicInt.unitCoeff_spec h0⟩
  have hmem : (inl ((2 : ℤ_[2]) ^ v) : T) ∈ P := by
    have := P.mul_mem_left (inl ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) (inl_fst_mem P hx)
    rwa [← inl_mul, huv, ← mul_assoc, Units.inv_mul, one_mul] at this
  rw [← inl_pow] at hmem
  exact h2 (hP.mem_of_pow_mem _ hmem)

/-- In a prime containing `(2, 0)`, every element with non-unit first coordinate lies. -/
theorem mem_of_not_isUnit_fst (P : Ideal T) [P.IsPrime] (h2 : (inl 2 : T) ∈ P)
    {s : T} (hs : ¬ IsUnit s.fst) : s ∈ P := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hs
  obtain ⟨c, hc⟩ := hs
  have : s = inl 2 * inl c + inr s.snd := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hc]
    · simp
  rw [this]
  exact P.add_mem (P.mul_mem_right _ h2) (inr_mem P _)

/-- **The regular locus of `T` is `D((2, 0))`.** -/
theorem regularLocus_eq :
    regularLocus T = (PrimeSpectrum.basicOpen (inl 2 : T) : Set (PrimeSpectrum T)) := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hreg h2
    refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero P (inr (R_122_wit 0))
      (by rw [inr_mul_inr]) (fun s hs hsx => ?_) hreg
    have hu : IsUnit s.fst := by
      by_contra hu
      exact hs (mem_of_not_isUnit_fst P.asIdeal h2 hu)
    have hsnd := congrArg TrivSqZeroExt.snd hsx
    rw [R_122.snd_mul', snd_inr, fst_inr, zero_smul, add_zero, snd_zero] at hsnd
    have hw : R_122_wit 0 = 0 := by
      rw [← one_smul ℤ_[2] (R_122_wit 0), ← hu.unit.inv_mul, mul_smul, IsUnit.unit_spec, hsnd,
        smul_zero]
    exact R_122_wit_smul 0 (by rw [pow_zero, one_smul, hw])
  · intro h2
    refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero P fun x hx => ?_
    have hx0 := fst_eq_zero_of_mem P.asIdeal h2 hx
    obtain ⟨N, hN⟩ := DartLean.Zpinf.exists_two_pow_smul_eq_zero x.snd
    refine ⟨inl ((2 : ℤ_[2]) ^ N), fun h => h2 (P.isPrime.mem_of_pow_mem N (by rwa [inl_pow])), ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hx0]
    · rw [R_122.snd_mul', fst_inl, snd_inl, hN, smul_zero, add_zero, snd_zero]

/-- The nil prime `0 ⋉ M` avoids `(2, 0)`. -/
theorem kerPrime_mem_basicOpen :
    (⟨RingHom.ker (NilKernel.trivFst (D := ℤ_[2]) (M := Zpinf)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum T) ∈ PrimeSpectrum.basicOpen (inl 2 : T) := by
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  rw [RingHom.mem_ker] at h
  exact two_ne_zero (α := ℤ_[2]) h

end R_122

end DartLean
