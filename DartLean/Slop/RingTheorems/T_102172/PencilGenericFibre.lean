module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Unramified.Field
public import DartLean.Slop.RingTheorems.T_102172.SectionSpecialization
public import DartLean.Slop.RingTheorems.T_102172.SectionLocalization
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing

@[expose] public section

/-! # The finite reduced generic section of the pencil -/

section

namespace DartLean.J2JapaneseSection

open scoped nonZeroDivisors

/-- A localization of a finite étale algebra at the base's nonzero divisors
is finite and reduced over the fraction field of the base. -/
theorem finite_reduced_of_etale_localization
    (R U K G : Type*) [CommRing R] [CommRing U] [Field K] [CommRing G]
    [Algebra R U] [Algebra R K] [Algebra R G] [Algebra K G] [Algebra U G]
    [IsScalarTower R K G] [IsScalarTower R U G] [IsFractionRing R K]
    [Module.Finite R U] [Algebra.Etale R U]
    [IsLocalization (Algebra.algebraMapSubmonoid U R⁰) G] :
    Module.Finite K G ∧ IsReduced G := by
  let : Algebra.IsPushout R K U G :=
    (Algebra.IsPushout.comm R U K G).mp (Algebra.isPushout_of_isLocalization R⁰ K U G)
  let e := Algebra.IsPushout.equiv R K U G
  let : Algebra.Etale K G := Algebra.Etale.of_equiv e
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.FormallyUnramified.isReduced_of_field K G⟩

end DartLean.J2JapaneseSection

end

section

/-! ## The finite reduced generic section of the pencil -/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial
open scoped nonZeroDivisors

variable {A R K : Type*} [CommRing A] [CommRing R] [IsDomain R] [Field K]
  [Algebra A R] [Algebra A K] [Algebra R K] [IsScalarTower A R K] [IsFractionRing R K]

/-- The generic pencil section is finite and reduced once the section over the
intermediate localization is finite and étale. -/
theorem finite_reduced_pencil_generic
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3)) (cuts : List A) (a b : A) {n : ℕ}
    (hn : cuts.length < n) (hbR : algebraMap A R b ≠ 0) (hbK : algebraMap A K b ≠ 0) :
    let s := pencilSection ε c c₀ c₁ cuts a b hn
    let u := s.map (algebraMap A R)
    let g := s.map (algebraMap A K)
    Module.Finite R u.Sections → Algebra.Etale R u.Sections →
      Module.Finite K g.Sections ∧ IsReduced g.Sections := by
  intro s u g hfin hetale
  let : Module.Finite R u.Sections := hfin
  let : Algebra.Etale R u.Sections := hetale
  let f := algebraMap R K
  let v := u.map f
  have he : v = g := (s.map_comp (algebraMap A R) f).trans <|
    congrArg (fun h => s.map h) (IsScalarTower.algebraMap_eq A R K).symm
  have hu : Function.Injective (mulSection u.ε u.c u.g u.h) :=
    pencilSection_map_injective (algebraMap A R) ε c c₀ c₁ cuts a b hn hbR
  have hg : Function.Injective (mulSection g.ε g.c g.g g.h) :=
    pencilSection_map_injective (algebraMap A K) ε c c₀ c₁ cuts a b hn hbK
  have hv : Function.Injective (mulSection v.ε v.c v.g v.h) := by
    rw [he]
    exact hg
  have hK := v.algebraMap_injective (by exact_mod_cast (Nat.zero_lt_of_lt hn)) hv
  let U : Type _ := u.Sections
  let V : Type _ := v.Sections
  let ringU : CommRing U := inferInstanceAs (CommRing u.Sections)
  let ringV : CommRing V := inferInstanceAs (CommRing v.Sections)
  let algRU : Algebra R U := inferInstanceAs (Algebra R u.Sections)
  let algKV : Algebra K V := inferInstanceAs (Algebra K v.Sections)
  let algRV : Algebra R V := Algebra.compHom V f
  let algUV : Algebra U V :=
    (u.specialize f).toAlgebra' (fun r x => mul_comm (u.specialize f r) x)
  let towerRK := @IsScalarTower.of_algebraMap_eq' R K V _ _ _ _ algKV algRV rfl
  let towerRU := @IsScalarTower.of_algebraMap_eq R U V _ _ _ algRU algUV algRV fun r =>
    (u.specialize_algebraMap f r).symm
  have locV := u.isLocalization_specialize R⁰ (IsFractionRing.injective R K) hu hv hK
  obtain ⟨hfv, hrv⟩ := @finite_reduced_of_etale_localization R U K V _ ringU _ ringV
    algRU _ algRV algKV algUV towerRK towerRU _ hfin hetale locV
  let e := CoverSection.congrSections he
  let : Module.Finite K v.Sections := hfv
  let : IsReduced v.Sections := hrv
  exact ⟨Module.Finite.equiv e.toLinearEquiv, isReduced_of_injective e.symm e.symm.injective⟩

end DartLean.J2JapaneseSection

end
