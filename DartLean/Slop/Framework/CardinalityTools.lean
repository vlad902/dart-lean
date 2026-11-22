module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

@[expose] public section

open Cardinal

namespace DartLean

/-! # Cardinality helpers

Ring-agnostic helpers for the DART `cardinality` (`DIM_000003`) cells. -/

/-- A nontrivial ring receiving a ring map from `ℚ` has characteristic zero. -/
theorem charZero_of_ratHom {R : Type*} [Ring R] [Nontrivial R] (f : ℚ →+* R) : CharZero R :=
  (RingHom.charZero_iff f.injective).mp inferInstance

/-- A countable nontrivial ring receiving a ring map from `ℚ` has cardinality `ℵ₀`. -/
theorem mk_eq_aleph0_of_ratHom {R : Type*} [Ring R] [Nontrivial R] [Countable R] (f : ℚ →+* R) :
    Cardinal.mk R = Cardinal.aleph0 := by
  have := charZero_of_ratHom f
  exact Cardinal.mk_eq_aleph0 R

/-- A countable ring that is not finite has cardinality `ℵ₀`. -/
theorem mk_eq_aleph0_of_not_finite {R : Type*} [Countable R] (h : ¬ Finite R) :
    Cardinal.mk R = Cardinal.aleph0 := by
  have : Infinite R := not_finite_iff_infinite.mp h
  exact Cardinal.mk_eq_aleph0 R

/-- A ring that is not left Noetherian is infinite (finite rings are Noetherian). -/
theorem infinite_of_not_isNoetherianRing {R : Type*} [Ring R] (h : ¬ IsNoetherianRing R) :
    Infinite R :=
  not_finite_iff_infinite.mp fun _ => h (isNoetherian_of_finite R R)

/-- A commutative domain that is not a field is infinite (finite domains are fields). -/
theorem infinite_of_not_isField {R : Type*} [CommRing R] [IsDomain R] (h : ¬ IsField R) :
    Infinite R :=
  not_finite_iff_infinite.mp fun _ => h (Finite.isField_of_domain R)

/-- A nontrivial commutative ring of nonzero Krull dimension is infinite (finite rings are
Artinian, hence of Krull dimension `0`). -/
theorem infinite_of_ringKrullDim_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h : ringKrullDim R ≠ 0) : Infinite R :=
  not_finite_iff_infinite.mp fun _ => by
    have : IsArtinianRing R := IsArtinianRing.of_finite R R
    exact h ((ringKrullDimZero_iff_ringKrullDim_eq_zero (R := R)).mp inferInstance)

/-- A countably infinite product of nontrivial types, each of cardinality at most `𝔠`, has
cardinality `𝔠`. -/
theorem mk_pi_eq_continuum {ι : Type} [Countable ι] [Infinite ι] (A : ι → Type)
    [∀ i, Nontrivial (A i)] (h : ∀ i, #(A i) ≤ 𝔠) : #(∀ i, A i) = 𝔠 := by
  have hι : #ι = ℵ₀ := Cardinal.mk_eq_aleph0 ι
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_pi]
    calc (Cardinal.prod fun i => #(A i)) ≤ Cardinal.prod fun _ : ι => 𝔠 :=
          Cardinal.prod_le_prod _ _ h
      _ = 𝔠 ^ #ι := by simp
      _ = 𝔠 := by rw [hι, Cardinal.continuum_power_aleph0]
  · classical
    have : ∀ i, ∃ a b : A i, a ≠ b := fun i => exists_pair_ne (A i)
    choose a b hab using this
    have hinj : Function.Injective (fun (s : ι → Bool) (i : ι) => if s i then a i else b i) := by
      intro s t hst
      funext i
      have := congrFun hst i
      by_cases hs : s i <;> by_cases ht : t i <;> simp_all [hab i, (hab i).symm]
    have := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_arrow] at this
    simpa [hι, Cardinal.mk_bool, Cardinal.two_power_aleph0] using this

/-- `#ℚ_p = 𝔠`. -/
theorem mk_padic (p : ℕ) [Fact p.Prime] : #(Padic p) = 𝔠 := by
  apply le_antisymm
  · calc #(Padic p) ≤ #(PadicSeq p) := Cardinal.mk_quotient_le
      _ ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
      _ = 𝔠 := by
          rw [Cardinal.mk_arrow]
          simp [Cardinal.aleph0_power_aleph0]
  · exact continuum_le_cardinal_of_nontriviallyNormedField (Padic p)

/-- `#ℤ_p = 𝔠`. -/
theorem mk_padicInt (p : ℕ) [Fact p.Prime] : #(PadicInt p) = 𝔠 := by
  have h1 : #(PadicInt p) ≤ 𝔠 := by
    calc #(PadicInt p) ≤ #(Padic p) := Cardinal.mk_le_of_injective (fun _ _ h => PadicInt.ext h)
      _ = 𝔠 := mk_padic p
  refine le_antisymm h1 ?_
  have hsurj : Function.Surjective
      (fun q : PadicInt p × PadicInt p => (q.1 : Padic p) / (q.2 : Padic p)) := by
    intro x
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := PadicInt p) x
    exact ⟨(a, b), h⟩
  have h2 := Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_prod, mk_padic] at h2
  simp only [Cardinal.lift_id] at h2
  by_contra hlt
  push Not at hlt
  by_cases hfin : #(PadicInt p) < ℵ₀
  · have := Cardinal.mul_lt_aleph0 hfin hfin
    exact absurd (lt_of_le_of_lt h2 this) (not_lt.mpr Cardinal.aleph0_le_continuum)
  · push Not at hfin
    rw [Cardinal.mul_eq_self hfin] at h2
    exact absurd h2 (not_le.mpr hlt)

/-- `#(Fin n → A) = #A` for `A` infinite and `n ≠ 0`. -/
theorem mk_fin_arrow_eq {A : Type*} [Infinite A] (n : ℕ) (hn : n ≠ 0) :
    #(Fin n → A) = #A := by
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id']
  exact Cardinal.power_nat_eq (Cardinal.aleph0_le_mk A) (Nat.one_le_iff_ne_zero.mpr hn)

/-- `#Mₙ(A) = #A` for `A` infinite and `n ≠ 0`. -/
theorem mk_matrix_fin_eq {A : Type*} [Infinite A] (n : ℕ) (hn : n ≠ 0) :
    #(Matrix (Fin n) (Fin n) A) = #A := by
  have : Infinite (Fin n → A) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    infer_instance
  change #(Fin n → Fin n → A) = #A
  rw [mk_fin_arrow_eq n hn, mk_fin_arrow_eq n hn]

/-- `#(ι → R) = 𝔠` for `ι` countably infinite and `R` nontrivial of cardinality at most `𝔠`
(e.g. `MvPowerSeries σ R`, which is definitionally `(σ →₀ ℕ) → R`). -/
theorem mk_arrow_eq_continuum {ι R : Type} [Countable ι] [Infinite ι] [Nontrivial R]
    (h : #R ≤ 𝔠) : #(ι → R) = 𝔠 :=
  mk_pi_eq_continuum (ι := ι) (fun _ => R) (fun _ => h)

/-- `#R[X] = #R` for `R` infinite. -/
theorem mk_polynomial_eq_of_infinite {R : Type*} [Semiring R] [Infinite R] :
    #(Polynomial R) = #R := by
  refine le_antisymm ?_ (Cardinal.mk_le_of_injective Polynomial.C_injective)
  exact Polynomial.cardinalMk_le_max.trans (by simp [Cardinal.aleph0_le_mk R])

/-- The real quaternions are infinite. -/
instance infinite_quaternion_real : Infinite (Quaternion ℝ) :=
  Infinite.of_injective (fun r : ℝ => (r : Quaternion ℝ)) Quaternion.coe_injective

/-- `#ℍ[ℝ] = 𝔠`. -/
theorem mk_quaternion_real : #(Quaternion ℝ) = 𝔠 := by
  rw [Cardinal.mk_quaternionAlgebra_of_infinite, Cardinal.mk_real]

/-- `#C(X, Y) ≤ 𝔠` for `X` separable and `Y` Hausdorff with `#Y ≤ 𝔠`: a continuous map is
determined by its restriction to a countable dense set. -/
theorem mk_continuousMap_le_continuum {X Y : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace Y] [T2Space Y] (h : #Y ≤ 𝔠) : #C(X, Y) ≤ 𝔠 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have inj : Function.Injective (fun (f : C(X, Y)) (d : D) => f d) := by
    intro f g hfg
    refine ContinuousMap.ext fun x => ?_
    have := Continuous.ext_on hDd f.continuous g.continuous (fun d hd => congrFun hfg ⟨d, hd⟩)
    exact congrFun this x
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id]
  calc #Y ^ #D ≤ 𝔠 ^ ℵ₀ := by
        have : Countable D := hDc.to_subtype
        exact (Cardinal.power_le_power_right h).trans
          (Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0)
      _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- A countable product of types of cardinality at most `𝔠` has cardinality at most `𝔠`. -/
theorem mk_pi_le_continuum {ι : Type} [Countable ι] (A : ι → Type) (h : ∀ i, #(A i) ≤ 𝔠) :
    #(∀ i, A i) ≤ 𝔠 := by
  rw [Cardinal.mk_pi]
  calc (Cardinal.prod fun i => #(A i)) ≤ Cardinal.prod fun _ : ι => 𝔠 :=
        Cardinal.prod_le_prod _ _ h
    _ = 𝔠 ^ #ι := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.continuum_power_aleph0

end DartLean
