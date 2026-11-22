module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Rings.R_54.Subsets

@[expose] public section

/-! # The regular locus of `RING_000054 = T(ℤ_(2), ℚ/ℤ_(2))`

`Spec R_54` has two points: the nil prime `0 ⋉ V` and the maximal ideal.  The regular locus is
exactly the basic open `D((2, 0))`:

* a prime `P ∌ (2, 0)` has every element of the form `(0, m)` (a nonzero first coordinate is
  `unit · 2ᵛ`), and `(0, m)` is killed by `(2ᴺ, 0) ∉ P`, so `R_P` is a field;
* a prime `P ∋ (2, 0)` contains every element with non-unit first coordinate, so the square-zero
  element `(0, [1/2])` survives in `R_P`, which is therefore not a domain. -/

open TrivSqZeroExt

namespace DartLean

namespace R_54

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_54` (definitionally `R_54`). -/
local notation "T" => TrivSqZeroExt R_69 Zpinf

/-- Every element of `ℤ(2^∞)` is killed by a power of `2 ∈ ℤ_(2)`. -/
theorem exists_two_pow_smul_eq_zero (m : Zpinf) : ∃ N : ℕ, ((2 : R_69) ^ N) • m = 0 := by
  obtain ⟨N, hN⟩ := Zpinf.exists_two_pow_smul_eq_zero m
  exact ⟨N, by rw [Zpinf.r69_smul_def, map_pow, R_69ToPadic_two, hN]⟩

/-- The square-zero ideal lies in every prime. -/
theorem inr_mem (P : Ideal T) [hP : P.IsPrime] (m : Zpinf) : (inr m : T) ∈ P :=
  nilradical_le_prime P (mem_nilradical.mpr (isNilpotent_of_fst_eq_zero (fst_inr _ _)))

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
  obtain ⟨v, u, huv⟩ := exists_unit_mul_two_pow h0
  have hmem : (inl ((2 : R_69) ^ v) : T) ∈ P := by
    have := P.mul_mem_left (inl ((u⁻¹ : R_69ˣ) : R_69)) (inl_fst_mem P hx)
    rwa [← inl_mul, huv, ← mul_assoc, Units.inv_mul, one_mul] at this
  rw [← inl_pow] at hmem
  exact h2 (hP.mem_of_pow_mem _ hmem)

/-- In a prime containing `(2, 0)`, every element with non-unit first coordinate lies. -/
theorem mem_of_not_isUnit_fst (P : Ideal T) [P.IsPrime] (h2 : (inl 2 : T) ∈ P)
    {s : T} (hs : ¬ IsUnit s.fst) : s ∈ P := by
  obtain ⟨c, hc⟩ := two_dvd_of_not_isUnit hs
  have : s = inl 2 * inl c + inr s.snd := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hc]
    · simp
  rw [this]
  exact P.add_mem (P.mul_mem_right _ h2) (inr_mem P _)

/-- **The regular locus of `R_54` is `D((2, 0))`.** -/
theorem regularLocus_eq :
    regularLocus T = (PrimeSpectrum.basicOpen (inl 2 : T) : Set (PrimeSpectrum T)) := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hreg h2
    refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero P (inr half)
      (by rw [inr_mul_inr]) (fun s hs hsx => ?_) hreg
    have hu : IsUnit s.fst := by
      by_contra hu
      exact hs (mem_of_not_isUnit_fst P.asIdeal h2 hu)
    have hsnd := congrArg TrivSqZeroExt.snd hsx
    rw [snd_mul', snd_inr, fst_inr, zero_smul, add_zero, snd_zero] at hsnd
    exact half_ne_zero (eq_zero_of_isUnit_smul hu hsnd)
  · intro h2
    refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero P fun x hx => ?_
    have hx0 := fst_eq_zero_of_mem P.asIdeal h2 hx
    obtain ⟨N, hN⟩ := exists_two_pow_smul_eq_zero x.snd
    refine ⟨inl ((2 : R_69) ^ N), fun h => h2 (P.isPrime.mem_of_pow_mem N (by rwa [inl_pow])), ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hx0]
    · rw [snd_mul', fst_inl, snd_inl, hN, smul_zero, add_zero, snd_zero]

/-- The nil prime `0 ⋉ V` avoids `(2, 0)`. -/
theorem kerPrime_mem_basicOpen :
    (⟨RingHom.ker (NilKernel.trivFst (D := R_69) (M := Zpinf)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum T) ∈ PrimeSpectrum.basicOpen (inl 2 : T) := by
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  rw [RingHom.mem_ker] at h
  exact irreducible_two.ne_zero h

end R_54

end DartLean
