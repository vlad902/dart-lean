module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Rings.R_43.Properties

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # The regular locus of `RING_000043 = T(ℤ, ⨁_p ℤ/p)` is the single point `0 ⋉ M`

* The nil prime `p₀ = 0 ⋉ M` is regular: every `(0, m)` is killed by `(d, 0) ∉ p₀`, `d > 0` the
  exponent of `m`, so `R_{p₀}` is a field (`ℚ`).
* Every other prime is `Q_p = pℤ ⋉ M`, and the square-zero element `(0, e_p)` survives in
  `R_{Q_p}` (`(s, n)(0, e_p) = 0` iff `p ∣ s`), so `Q_p` is singular.
* For `b ∉ p₀` (i.e. `b.fst ≠ 0`) there is a prime `p ∤ b.fst`, i.e. a singular point `Q_p` in
  `D(b)`.

So `Reg = {p₀}` is not open (J-1 fails) and contains no nonempty open set (J-0 fails). -/

namespace R_43

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_43` (definitionally `R_43`). -/
local notation "T" => TrivSqZeroExt ℤ R_43M

/-- The nil prime `0 ⋉ M`. -/
noncomputable def p₀ : PrimeSpectrum T :=
  ⟨RingHom.ker (NilKernel.trivFst (D := ℤ) (M := R_43M)), RingHom.ker_isPrime _⟩

theorem mem_p₀ {x : T} : x ∈ p₀.asIdeal ↔ x.fst = 0 := RingHom.mem_ker

/-- The maximal ideal `pℤ ⋉ M`. -/
noncomputable def Q (p : Nat.Primes) : PrimeSpectrum T :=
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  ⟨RingHom.ker ((Int.castRingHom (ZMod (p : ℕ))).comp (NilKernel.trivFst (D := ℤ) (M := R_43M))),
    RingHom.ker_isPrime _⟩

theorem mem_Q {p : Nat.Primes} {x : T} : x ∈ (Q p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ x.fst := by
  change ((x.fst : ℤ) : ZMod (p : ℕ)) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- `p₀` is a regular point. -/
theorem p₀_mem_regularLocus : p₀ ∈ regularLocus T := by
  refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero p₀ fun x hx => ?_
  have hx0 := mem_p₀.mp hx
  obtain ⟨d, hd, hdx⟩ := R_43.exists_pos_zsmul_eq_zero x.snd
  refine ⟨inl (d : ℤ), fun h => ?_, ?_⟩
  · rw [mem_p₀, fst_inl] at h
    omega
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_inl, hx0, mul_zero, fst_zero]
    · rw [TrivInt.snd_mul', fst_inl, snd_inl, hx0, hdx, zero_smul, add_zero, snd_zero]

/-- `Q p` is a singular point. -/
theorem Q_notMem_regularLocus (p : Nat.Primes) : Q p ∉ regularLocus T := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero (Q p) (inr (R_43M.single p 1))
    (by rw [inr_mul_inr]) fun s hs h => hs ?_
  rw [mem_Q]
  exact R_43.mem_ker_toSpan_iff.mp h

/-- Every `b` with `b.fst ≠ 0` avoids some singular point. -/
theorem exists_singular_avoiding {b : T} (hb : b.fst ≠ 0) :
    ∃ Q' : PrimeSpectrum T, Q' ∉ regularLocus T ∧ b ∉ Q'.asIdeal := by
  obtain ⟨p, hp⟩ := R_43.exists_prime_not_dvd b.fst hb
  exact ⟨Q p, Q_notMem_regularLocus p, fun h => hp (mem_Q.mp h)⟩

end R_43

/-- **`RING_000043` is not J-1** (`PROP_000141`): its regular locus `{0 ⋉ M}` is not open, since
every basic open neighbourhood `D(b)` of `0 ⋉ M` contains a singular maximal ideal `pℤ ⋉ M`. -/
@[dart_ring_property]
theorem not_P_141_R_43 : ¬ P_141 R_43 := by
  rintro ⟨_, h⟩
  refine NotJ2.not_isOpen_regularLocus_of_forall (B := TrivSqZeroExt ℤ R_43M) R_43.p₀
    R_43.p₀_mem_regularLocus (fun b hb => R_43.exists_singular_avoiding
      (fun h0 => hb (R_43.mem_p₀.mpr h0))) h

end DartLean
