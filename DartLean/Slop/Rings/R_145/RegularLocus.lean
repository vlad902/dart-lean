module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Rings.R_144.RegularLocus
public import DartLean.Slop.Rings.R_145.Localization
public import DartLean.Slop.Rings.R_145.P_100

@[expose] public section

/-! # The regular locus of `RING_000145 = T(R_144, Q/S_ℳ)`

Every prime `P` of `R_145` contains the nil ideal `0 ⋉ E` (`E = Q/S_ℳ`), so it is determined by
the prime `p = {a | (a, 0) ∈ P}` of `R_144`, which is `0`, `ℳ` or `𝒩`.  The regular locus is the
basic open `D((z, 0))`, `z = x(1 - x)`:

* `p = 0` (the nil prime): every element of `P` is `(0, e)`, killed by some `(xᵏ, 0) ∉ P`, so
  `R_P` is a field;
* `p = ℳ`: elements outside `P` have first coordinate outside `ℳ`, which acts injectively on `E`,
  so a square-zero `(0, e) ≠ 0` survives in `R_P`, which is not a domain;
* `p = 𝒩`: `R_P ≅ D₂ ≅ (R_144)_𝒩` (`localizationAtNprime145Equiv`), which is not regular
  (`R_144_regularLocus_eq`).

And `z` lies in every nonzero prime of `R_144` (`z144_mem_of_isPrime`). -/

open TrivSqZeroExt

namespace DartLean

variable {prm : R_145.Param}

namespace R_145

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_145` (definitionally `R_145`). -/
local notation "T" => TrivSqZeroExt (R_144 prm) (Mod145 prm)

/-- The square-zero ideal lies in every prime. -/
theorem inr_mem (P : Ideal T) [hP : P.IsPrime] (m : Mod145 prm) : (inr m : T) ∈ P := by
  refine hP.mem_of_pow_mem 2 ?_
  rw [pow_two, inr_mul_inr]
  exact P.zero_mem

theorem mem_iff (P : Ideal T) [P.IsPrime] (x : T) : x ∈ P ↔ (inl x.fst : T) ∈ P := by
  constructor
  · intro hx
    have h := P.sub_mem hx (inr_mem P x.snd)
    have he : x - inr x.snd = inl x.fst := by
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp
    rwa [he] at h
  · intro h
    rw [← inl_fst_add_inr_snd_eq x]
    exact P.add_mem h (inr_mem P _)

/-- The prime of `R_144` under `P`. -/
noncomputable def base (P : Ideal T) : Ideal (R_144 prm) := P.comap (inlHom (R_144 prm)
    (Mod145 prm))

theorem mem_base {P : Ideal T} {a : R_144 prm} : a ∈ base P ↔ (inl a : T) ∈ P := Iff.rfl

theorem snd_mul_inr' (c : T) (n : Mod145 prm) : (c * inr n).snd = c.fst • n := by
  rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero]

/-- **The regular locus of `T` is `D((z, 0))`.** -/
theorem regularLocus_eq :
    regularLocus T = (PrimeSpectrum.basicOpen (inl (z144 prm) : T) : Set (PrimeSpectrum T)) := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  have hbp : (base P.asIdeal).IsPrime := Ideal.comap_isPrime _ _
  constructor
  · intro hreg hz
    have hb0 : base P.asIdeal ≠ ⊥ := fun h => z144_ne_zero (by
      have : z144 prm ∈ base P.asIdeal := hz
      rwa [h, Ideal.mem_bot] at this)
    have hmax := R_144_isMaximal_of_isPrime hbp hb0
    rcases isMaximal_eq hmax with hM | hN
    · -- `p = ℳ`: a square-zero element survives
      have := Mod145_nontrivial (prm := prm)
      obtain ⟨m0, hm0⟩ := exists_ne (0 : Mod145 prm)
      refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero P (inr m0)
        (by rw [inr_mul_inr]) (fun s hs hsx => ?_) hreg
      have hsM : s.fst ∉ M144 prm := fun h => hs ((mem_iff P.asIdeal s).mpr
        (mem_base.mp (hM ▸ h)))
      have h2 := congrArg TrivSqZeroExt.snd hsx
      rw [snd_mul_inr', snd_zero] at h2
      exact hm0 (R_145.eq_zero_of_smul_eq_zero hsM h2)
    · -- `p = 𝒩`: `R_P ≅ (R_144)_𝒩`, which is singular
      have hPN : P.asIdeal = Nprime145 prm := by
        ext x
        rw [mem_iff P.asIdeal x, ← mem_base, hN]
        rfl
      rcases P with ⟨I, hI⟩
      dsimp only at hPN hreg
      subst hPN
      have hreg' : IsRegularLocalRing (Localization.AtPrime (Nprime145 prm)) := hreg
      have hsec : IsRegularLocalRing (Localization.AtPrime (M144sec prm)) :=
        IsRegularLocalRing.of_ringEquiv
          (localizationAtNprime145Equiv.trans (localizationAtM144secEquiv prm).symm)
      have hmem : (⟨M144sec prm, M144sec_isPrime_inst⟩ : PrimeSpectrum (R_144 prm)) ∈
          regularLocus (R_144 prm) := hsec
      rw [R_144_regularLocus_eq, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hmem
      exact hmem z144_mem_M144sec
  · intro hz
    have hb0 : base P.asIdeal = ⊥ := by
      by_contra h
      exact hz (mem_base.mp (z144_mem_of_isPrime hbp h))
    refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero P fun x hx => ?_
    have hx0 : x.fst = 0 := by
      have : x.fst ∈ base P.asIdeal := mem_base.mpr ((mem_iff P.asIdeal x).mp hx)
      rwa [hb0, Ideal.mem_bot] at this
    obtain ⟨k, hk⟩ := Mod145_exists_x_pow_smul_eq_zero x.snd
    refine ⟨inl (x_R144 prm ^ k), fun h => ?_, ?_⟩
    · have : x_R144 prm ^ k ∈ base P.asIdeal := mem_base.mpr h
      rw [hb0, Ideal.mem_bot] at this
      exact x_R144_ne_zero (pow_eq_zero_iff'.mp this).1
    · refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_mul, fst_inl, hx0, mul_zero, fst_zero]
      · rw [snd_mul, fst_inl, snd_inl, hk, hx0, MulOpposite.op_zero, zero_smul, add_zero,
          snd_zero]

/-- The nil prime `0 ⋉ E` avoids `(z, 0)`. -/
theorem kerPrime_mem_basicOpen :
    (⟨RingHom.ker (NilKernel.trivFst (D := R_144 prm) (M := Mod145 prm)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum T) ∈ PrimeSpectrum.basicOpen (inl (z144 prm) : T) := by
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  rw [RingHom.mem_ker] at h
  exact z144_ne_zero h

end R_145

end DartLean
