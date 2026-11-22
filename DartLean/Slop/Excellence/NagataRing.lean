module

public import DartLean.Slop.Excellence.N2Japanese
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Nagata rings: definition and permanence

A **Nagata ring** (Stacks [032R](https://stacks.math.columbia.edu/tag/032R), Definition 10.162.1)
is a Noetherian ring `R` such that `R ⧸ p` is N-2 for every prime `p` (`IsNagata`).  This file
proves the elementary permanence properties used in the proof of Nagata's theorem (Stacks
[0334](https://stacks.math.columbia.edu/tag/0334), `DartLean/Slop/Excellence/NagataTheorem.lean`):

* `IsNagata.of_ringEquiv`, `IsNagata.quotient`;
* `IsNagata.of_moduleFinite` — a module-finite algebra over a Nagata ring is Nagata (Stacks
  032T);
* `IsNagata.of_isLocalization` — a localization of a Nagata ring is Nagata (Stacks 032U).

`IsNagata` is TauCeti's `TauCeti.Ring.IsNagata` (`isNagata_iff`), and these are TauCeti's
permanence results read through that bridge.
-/

namespace DartLean

universe u

open scoped nonZeroDivisors

/-- An N-2 domain is Japanese in the `FractionRing` formulation of `P138.IsJapanese`. -/
theorem IsN2.isJapanese {A : Type u} [CommRing A] [IsDomain A] (h : IsN2 A) :
    P138.IsJapanese A :=
  fun L _ _ _ _ hfin => h (FractionRing A) L hfin

/-- N-2 passes to localizations at submonoids of nonzerodivisors. -/
theorem IsN2.of_isLocalization {B C : Type u} [CommRing B] [IsDomain B] [CommRing C] [Algebra B C]
    (T : Submonoid B) [IsLocalization T C] (hT : T ≤ B⁰) (h : IsN2 B) : IsN2 C :=
  have : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors (M := T) C hT
  have := (isN2_iff_isJapanese B).mp h
  (isN2_iff_isJapanese C).mpr (TauCeti.Ring.isJapanese_of_isLocalization T C)

/-- **Nagata ring** (Stacks 032R): Noetherian, and `R ⧸ p` is N-2 for every prime `p`. -/
def IsNagata (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∀ p : Ideal R, p.IsPrime → IsN2 (R ⧸ p)

variable {R S : Type u} [CommRing R] [CommRing S]

theorem IsNagata.isNoetherianRing (h : IsNagata R) : IsNoetherianRing R := h.1

/-- `IsNagata` is TauCeti's `IsNagata`. -/
theorem isNagata_iff (R : Type u) [CommRing R] : IsNagata R ↔ TauCeti.Ring.IsNagata R :=
  ⟨fun h ↦ have := h.1
    { isJapanese_quotient p _ := (isN2_iff_isJapanese _).mp (h.2 p ‹_›) },
    fun _ ↦ ⟨inferInstance, fun _ _ ↦ (isN2_iff_isJapanese _).mpr inferInstance⟩⟩

/-- The quotient by a prime of a Nagata ring is N-2. -/
theorem IsNagata.isN2 (h : IsNagata R) (p : Ideal R) [hp : p.IsPrime] : IsN2 (R ⧸ p) := h.2 p hp

/-- If `f : R → S` is surjective with kernel `q`, `S ≅ R ⧸ q`, so N-2 transfers. -/
theorem isN2_of_surjective_of_isNagata (h : IsNagata R) [IsDomain S] (f : R →+* S)
    (hf : Function.Surjective f) : IsN2 S := by
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  exact IsN2.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf) (h.2 _ hp)

theorem IsNagata.of_ringEquiv (e : R ≃+* S) (h : IsNagata R) : IsNagata S :=
  have := (isNagata_iff R).mp h
  (isNagata_iff S).mpr e.isNagata

theorem IsNagata.quotient (h : IsNagata R) (I : Ideal R) : IsNagata (R ⧸ I) :=
  have := (isNagata_iff R).mp h
  (isNagata_iff _).mpr inferInstance

/-- A module-finite algebra over a Nagata ring is Nagata. -/
theorem IsNagata.of_moduleFinite [Algebra R S] [Module.Finite R S] (h : IsNagata R) :
    IsNagata S :=
  have := (isNagata_iff R).mp h
  (isNagata_iff S).mpr (TauCeti.Ring.IsNagata.of_finite R S)

/-- **Localization commutes with quotients.**  For a localization `Rₛ` of `R` at `M` and a prime
`Q` of `Rₛ` with `q = Q ∩ R`, `Rₛ ⧸ Q` is the localization of `R ⧸ q` at the image of `M`. -/
theorem isLocalization_quotient_of_isLocalization (M : Submonoid R) {Rₛ : Type u} [CommRing Rₛ]
    [Algebra R Rₛ] [IsLocalization M Rₛ] (Q : Ideal Rₛ) :
    IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ Q.comap (algebraMap R Rₛ)) M) (Rₛ ⧸ Q) := by
  have hmk : ∀ r : R, algebraMap (R ⧸ Q.comap (algebraMap R Rₛ)) (Rₛ ⧸ Q)
      (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk Q (algebraMap R Rₛ r) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    change IsUnit (algebraMap (R ⧸ _) (Rₛ ⧸ Q) (algebraMap R (R ⧸ _) m))
    rw [Ideal.Quotient.algebraMap_eq, hmk]
    exact (IsLocalization.map_units Rₛ ⟨m, hm⟩).map _
  · intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M z
    refine ⟨⟨Ideal.Quotient.mk _ r, ⟨_, ⟨m, m.property, rfl⟩⟩⟩, ?_⟩
    change Ideal.Quotient.mk Q z * algebraMap (R ⧸ _) (Rₛ ⧸ Q) (algebraMap R (R ⧸ _) m) =
      algebraMap (R ⧸ _) (Rₛ ⧸ Q) (Ideal.Quotient.mk _ r)
    rw [Ideal.Quotient.algebraMap_eq, hmk, hmk, ← map_mul, hrm]
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨1, ?_⟩
    rw [hmk, hmk, Ideal.Quotient.eq, ← map_sub] at hxy
    rw [Ideal.Quotient.eq.mpr (show x - y ∈ Q.comap (algebraMap R Rₛ) from hxy)]

/-- A localization of a Nagata ring is Nagata. -/
theorem IsNagata.of_isLocalization (M : Submonoid R) {Rₛ : Type u} [CommRing Rₛ] [Algebra R Rₛ]
    [IsLocalization M Rₛ] (h : IsNagata R) : IsNagata Rₛ :=
  have := (isNagata_iff R).mp h
  (isNagata_iff Rₛ).mpr (TauCeti.Ring.IsNagata.of_isLocalization M Rₛ)

end DartLean
