module

public import DartLean.Slop.Radicals.PrimeRadical
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import DartLean.Slop.Rings.R_201.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

/-! # Classical Krull dimension of `ℍ[X][Y]` and of `RING_000201`

`A = ℍ[X][Y]` has classical Krull dimension `2`.

* `≥ 2`: `0 ⊊ (Y) ⊊ (X, Y)`, the kernels of `A → ℍ[X]` and `A → ℍ` (both onto domains).
* `≤ 2`: `P ↦ P ∩ ℝ[X][Y]` is strictly monotone from the primes of `A` to those of the centre
  `Z = ℝ[X][Y]`.  The operator `T f = ¼(f - i f i - j f j - k f k)` lands in `Z` (coefficientwise
  it is the real part) and keeps `P`, and `f = T f + T(-i f) i + T(-j f) j + T(-k f) k`; so if
  `P ⊊ Q` and `f ∈ Q \ P`, one of the four components lies in `Q ∩ Z \ P ∩ Z`.  And
  `dim Z = 2`.

Then `R_201 = M₂(ℍ[X])[Y] ≅ M₂(ℍ[X][Y])` and `dim Mₙ(R) = dim R`.
-/

namespace DartLean

namespace R_201

open Polynomial

local notation "ℍ" => Quaternion ℝ

/-- `A = ℍ[X][Y]`. -/
abbrev A : Type := Polynomial (Polynomial ℍ)

/-- `Z = ℝ[X][Y]`. -/
abbrev Z : Type := Polynomial (Polynomial ℝ)

/-- The constant `a ∈ ℍ` in `A`. -/
noncomputable def C2 (a : ℍ) : A := C (C a)

/-- The coefficient of `Yᵐ Xⁿ`. -/
noncomputable def cf (f : A) (m n : ℕ) : ℍ := (f.coeff m).coeff n

theorem ext2 {f g : A} (h : ∀ m n, cf f m n = cf g m n) : f = g :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun m => AddMonoidAlgebra.ext <| Finsupp.ext fun n => h m n

@[simp] theorem cf_add (f g : A) (m n : ℕ) : cf (f + g) m n = cf f m n + cf g m n := by
  simp [cf]

@[simp] theorem cf_sub (f g : A) (m n : ℕ) : cf (f - g) m n = cf f m n - cf g m n := by
  simp [cf]

@[simp] theorem cf_C2_mul (a : ℍ) (f : A) (m n : ℕ) : cf (C2 a * f) m n = a * cf f m n := by
  simp [cf, C2, coeff_C_mul]

@[simp] theorem cf_mul_C2 (f : A) (a : ℍ) (m n : ℕ) : cf (f * C2 a) m n = cf f m n * a := by
  simp [cf, C2, coeff_mul_C]

/-- The centre `Z → A`. -/
noncomputable def ι : Z →+* A := mapRingHom (mapRingHom (algebraMap ℝ ℍ))

/-- A polynomial whose coefficients are central is central. -/
theorem comm_of_coeff_comm {S : Type*} [Semiring S] {p : S[X]}
    (h : ∀ i (s : S), p.coeff i * s = s * p.coeff i) (q : S[X]) : p * q = q * p := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [h]

theorem ι_comm (z : Z) (f : A) : ι z * f = f * ι z := by
  refine comm_of_coeff_comm (fun i s => ?_) f
  simp only [ι, coe_mapRingHom, coeff_map]
  exact comm_of_coeff_comm (fun j t => by
    simp only [coeff_map]; exact Algebra.commutes _ t) s

def qk : ℍ := ⟨0, 0, 0, 1⟩
/-- `1/4`. -/
noncomputable def q4 : ℍ := ⟨4⁻¹, 0, 0, 0⟩

/-- The real-part operator `T f = ¼(f - i f i - j f j - k f k)`. -/
noncomputable def T (f : A) : A :=
  C2 q4 * (f - C2 DartLean.qI * f * C2 DartLean.qI - C2 DartLean.qJ * f * C2 DartLean.qJ - C2 qk * f * C2 qk)

theorem T_q (q : ℍ) : q4 * (q - DartLean.qI * q * DartLean.qI - DartLean.qJ * q * DartLean.qJ - qk * q * qk) =
    algebraMap ℝ ℍ q.re := by
  ext <;> simp [DartLean.qI, DartLean.qJ, qk, q4]
  ring

theorem decomp_q (q : ℍ) :
    q = q4 * (q - DartLean.qI * q * DartLean.qI - DartLean.qJ * q * DartLean.qJ - qk * q * qk) +
      q4 * (-DartLean.qI * q - DartLean.qI * (-DartLean.qI * q) * DartLean.qI - DartLean.qJ * (-DartLean.qI * q) * DartLean.qJ - qk * (-DartLean.qI * q) * qk) * DartLean.qI +
      q4 * (-DartLean.qJ * q - DartLean.qI * (-DartLean.qJ * q) * DartLean.qI - DartLean.qJ * (-DartLean.qJ * q) * DartLean.qJ - qk * (-DartLean.qJ * q) * qk) * DartLean.qJ +
      q4 * (-qk * q - DartLean.qI * (-qk * q) * DartLean.qI - DartLean.qJ * (-qk * q) * DartLean.qJ - qk * (-qk * q) * qk) * qk := by
  ext <;> simp [DartLean.qI, DartLean.qJ, qk, q4] <;> ring

theorem cf_T (f : A) (m n : ℕ) :
    cf (T f) m n = q4 * (cf f m n - DartLean.qI * cf f m n * DartLean.qI - DartLean.qJ * cf f m n * DartLean.qJ -
      qk * cf f m n * qk) := by
  simp [T]

theorem decomp (f : A) :
    f = T f + T (C2 (-DartLean.qI) * f) * C2 DartLean.qI + T (C2 (-DartLean.qJ) * f) * C2 DartLean.qJ + T (C2 (-qk) * f) * C2 qk := by
  refine ext2 fun m n => ?_
  simp only [cf_add, cf_mul_C2, cf_T, cf_C2_mul]
  exact decomp_q _

theorem T_mem_range (f : A) : T f ∈ ι.range := by
  rw [ι, mem_map_range]
  intro m
  rw [mem_map_range]
  intro n
  exact ⟨(cf f m n).re, by rw [← T_q, ← cf_T]; rfl⟩

theorem T_mem {P : TwoSidedIdeal A} {f : A} (hf : f ∈ P) : T f ∈ P := by
  refine P.mul_mem_left _ _ (P.sub_mem (P.sub_mem (P.sub_mem hf ?_) ?_) ?_) <;>
    exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hf)

/-- `P ∩ Z`. -/
noncomputable def contr (P : TwoSidedIdeal A) : Ideal Z := Ideal.comap ι P.asIdeal

theorem mem_contr {P : TwoSidedIdeal A} {z : Z} : z ∈ contr P ↔ ι z ∈ P :=
  TwoSidedIdeal.mem_asIdeal

theorem contr_isPrime {P : TwoSidedIdeal A} (hP : IsPrimeIdeal P) : (contr P).IsPrime := by
  refine ⟨fun h => hP.1 ?_, fun {a b} hab => ?_⟩
  · have : (1 : Z) ∈ contr P := h ▸ Submodule.mem_top
    rw [mem_contr, map_one] at this
    exact TwoSidedIdeal.eq_top _ this
  · rw [mem_contr, map_mul] at hab
    have key : ∀ r : A, ι a * r * ι b ∈ P := fun r => by
      rw [mul_assoc, ← ι_comm b r, ← mul_assoc]; exact P.mul_mem_right _ _ hab
    rcases hP.2 (ι a) (ι b) key with h | h
    · exact Or.inl (mem_contr.mpr h)
    · exact Or.inr (mem_contr.mpr h)

theorem contr_strictMono {P Q : TwoSidedIdeal A} (hPQ : P < Q) : contr P < contr Q := by
  refine lt_of_le_of_ne (fun z hz => mem_contr.mpr (hPQ.le (mem_contr.mp hz))) fun h => ?_
  obtain ⟨f, hfQ, hfP⟩ := exists_mem_notMem_of_lt hPQ
  have key : ∀ g ∈ Q, T g ∈ P := fun g hg => by
    obtain ⟨z, hz⟩ := T_mem_range g
    have : z ∈ contr Q := mem_contr.mpr (hz ▸ T_mem hg)
    rw [← h, mem_contr, hz] at this
    exact this
  apply hfP
  rw [decomp f]
  refine P.add_mem (P.add_mem (P.add_mem (key f hfQ) ?_) ?_) ?_ <;>
    exact P.mul_mem_right _ _ (key _ (Q.mul_mem_left _ _ hfQ))

theorem ringClassicalKrullDim_le_two : ringClassicalKrullDim A ≤ 2 := by
  let Φ : {P : TwoSidedIdeal A // IsPrimeIdeal P} → PrimeSpectrum Z :=
    fun P => ⟨contr P.val, contr_isPrime P.property⟩
  have hΦ : StrictMono Φ := fun P Q h => contr_strictMono (show P.val < Q.val from h)
  refine (Order.krullDim_le_of_strictMono Φ hΦ).trans ?_
  change ringKrullDim Z ≤ 2
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  rfl

theorem two_le_ringClassicalKrullDim : 2 ≤ ringClassicalKrullDim A := by
  let φ1 : A →+* Polynomial ℍ := constantCoeff
  let φ2 : A →+* ℍ := constantCoeff.comp constantCoeff
  have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal A) := by
    refine ⟨bot_ne_top, fun a b hab => ?_⟩
    have h1 := (TwoSidedIdeal.mem_bot _).mp (hab 1)
    rw [mul_one] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ((TwoSidedIdeal.mem_bot _).mpr h)
    · exact Or.inr ((TwoSidedIdeal.mem_bot _).mpr h)
  let P0 : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨⊥, hbot⟩
  let P1 : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨TwoSidedIdeal.ker φ1, isPrimeIdeal_ker φ1⟩
  let P2 : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨TwoSidedIdeal.ker φ2, isPrimeIdeal_ker φ2⟩
  have h01 : P0 < P1 := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => ?_
    · change x ∈ (⊥ : TwoSidedIdeal A) at hx
      rw [TwoSidedIdeal.mem_bot] at hx
      rw [hx]; exact zero_mem _
    · have : (X : A) ∈ P1.val := (TwoSidedIdeal.mem_ker φ1).mpr (by simp [φ1])
      rw [← h] at this
      exact X_ne_zero ((TwoSidedIdeal.mem_bot _).mp this)
  have h12 : P1 < P2 := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => ?_
    · change x ∈ TwoSidedIdeal.ker φ2
      rw [TwoSidedIdeal.mem_ker] at hx ⊢
      change constantCoeff (φ1 x) = 0
      rw [hx, map_zero]
    · have : (C X : A) ∈ P2.val := (TwoSidedIdeal.mem_ker φ2).mpr (by simp [φ2])
      rw [← h] at this
      have := (TwoSidedIdeal.mem_ker φ1).mp this
      simp [φ1] at this
  refine Order.le_krullDim_iff.mpr ⟨⟨2, ![P0, P1, P2], fun i => ?_⟩, rfl⟩
  fin_cases i
  · exact h01
  · exact h12

theorem ringClassicalKrullDim_eq_two : ringClassicalKrullDim A = 2 :=
  le_antisymm ringClassicalKrullDim_le_two two_le_ringClassicalKrullDim

end R_201

end DartLean
