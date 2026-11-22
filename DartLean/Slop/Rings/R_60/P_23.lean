module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_60.Def
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace DartLean

/-- `constTerm` is surjective: every `c : k` is the constant term of `algebraMap k (S prm) c`. -/
theorem R_60.constTerm_surjective (prm : R_60.Param) :
    Function.Surjective (R_60.constTerm prm) := fun c =>
  ⟨algebraMap prm.k (R_60.S prm) c, by simp [R_60.constTerm, RingHom.comp_apply]⟩

instance R_60.ker_constTerm_isMaximal (prm : R_60.Param) :
    (RingHom.ker (R_60.constTerm prm)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (R_60.constTerm prm) (R_60.constTerm_surjective prm)

instance R_60.ker_constTerm_isPrime (prm : R_60.Param) :
    (RingHom.ker (R_60.constTerm prm)).IsPrime :=
  (R_60.ker_constTerm_isMaximal prm).isPrime

/-- **`T prm` is exactly the complement of the maximal ideal `ker(constTerm)`.** -/
theorem R_60.T_eq_primeCompl (prm : R_60.Param) :
    R_60.T prm = (RingHom.ker (R_60.constTerm prm)).primeCompl := by
  ext s
  simp [R_60.mem_T_iff, RingHom.mem_ker]

/-- **`R_60` is `Localization.AtPrime (ker(constTerm))`**, so it is local. -/
noncomputable instance instIsLocalRing_R_60 (prm : R_60.Param) : IsLocalRing (R_60 prm) := by
  have h : IsLocalization (RingHom.ker (R_60.constTerm prm)).primeCompl (R_60 prm) :=
    R_60.T_eq_primeCompl prm ▸ (inferInstance : IsLocalization (R_60.T prm) (R_60 prm))
  exact IsLocalization.AtPrime.isLocalRing (S := R_60 prm) (P := RingHom.ker (R_60.constTerm prm))

/-- **`PROP_000023` (local) holds for `RING_000060`** (Grams' atomic domain): `R_60` is the
localization of `S = k[{Xᵐ : m ∈ M}]` at the complement of the maximal ideal
`ker(constTerm)`, hence local. -/
@[dart_ring_property]
theorem P_23_R_60 (prm : R_60.Param) : P_23 (R_60 prm) := by
  dsimp [P_23]
  infer_instance

end DartLean
