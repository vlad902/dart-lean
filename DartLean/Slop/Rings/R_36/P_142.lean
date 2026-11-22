module

public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Rings.R_36.Krull

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000036` is J-0 (`PROP_000142`)

`R = ℤ + xℚ[x]`.  Every prime `P` with `x ∉ P` contains no nonzero integer `n` (else
`x = n · (x/n) ∈ P`), so `R_P` is the localization of the PID `ℚ[x]` at `P ℚ[x]`, a regular local
ring.  Hence the nonempty open set `D(x)` lies in the regular locus. -/

namespace R_36

open R_36

theorem mem_regularLocus_of_notMem {P : Ideal R_36} (hP : P.IsPrime) (hx : R_36X ∉ P) :
    (⟨P, hP⟩ : PrimeSpectrum R_36) ∈ regularLocus R_36 := by
  have hint : ∀ n : ℤ, n ≠ 0 → (n : R_36) ∉ P := by
    intro n hn hnP
    apply hx
    have hq : (C ((n : ℚ)⁻¹) * X : Polynomial ℚ) ∈ R_36 := C_mul_X_mem_R_36 _
    have : R_36X = (n : R_36) * ⟨_, hq⟩ := by
      apply Subtype.ext
      change (X : Polynomial ℚ) = ((n : R_36) : Polynomial ℚ) * (C ((n : ℚ)⁻¹) * X)
      have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      rw [coe_intCast, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn', C_1, one_mul]
    rw [this]
    exact Ideal.mul_mem_right _ _ hnP
  have hd := disjoint_S36 hint
  set Q := P.map (algebraMap R_36 (Polynomial ℚ)) with hQ
  have hQp : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S36 _ P hP hd
  have hcomap : Q.comap (algebraMap R_36 (Polynomial ℚ)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint S36 _ hP hd
  let T := Localization.AtPrime Q
  have hT : IsLocalization.AtPrime T (Q.comap (algebraMap R_36 (Polynomial ℚ))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S36 T _
  have key : ∀ (I : Ideal R_36) [I.IsPrime], I = P → IsLocalization.AtPrime T I →
      IsLocalization P.primeCompl T := by
    rintro I _ rfl h; exact h
  have hT' := key _ hcomap hT
  let e : Localization.AtPrime P ≃ₐ[R_36] T :=
    IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) T
  change IsRegularLocalRing (Localization.AtPrime P)
  have : IsRegularLocalRing T := inferInstance
  exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

end R_36

/-- **`RING_000036` is J-0** (`PROP_000142`): `D(x) ⊆ Reg(Spec R)`. -/
@[dart_ring_property]
theorem P_142_R_36 : P_142 R_36 := by
  refine ⟨?_, PrimeSpectrum.basicOpen R_36X, (PrimeSpectrum.basicOpen R_36X).isOpen, ?_, ?_⟩
  · infer_instance
  · refine ⟨⟨⊥, inferInstance⟩, ?_⟩
    change R_36X ∉ (⊥ : Ideal R_36)
    exact R_36X_ne_zero
  · intro P hP
    exact R_36.mem_regularLocus_of_notMem P.isPrime hP

end DartLean
