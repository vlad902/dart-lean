module

public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Rings.R_194.Lemma22
public import DartLean.Slop.Polynomial.RatFuncCountable

@[expose] public section

/-! # `R_194`: ring-property facts

Proofs of `P_m` facts about `R_194` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000194`.** -/
@[dart_ring_property]
theorem P_1_R_194 (prm : R_194.Param) : P_1 (R_194 prm) := by
  dsimp [P_1]
  infer_instance

end

section

universe u

/-! ### `RING_000194` is a Euclidean domain

Every nonzero `z ∈ R` is `u · θ(A)` with `u` a unit and `A ∈ K[x]` nonzero
(`R_194.exists_factor_loc`, `θ : K[x] → R`).  The Euclidean size of `z ≠ 0` is
`N z = min {deg A | A ≠ 0, z ∣ θ A}`.  It is monotone under divisibility, and division by `d`
reduces modulo a minimizer `D` of `N d`: writing `a = u θ(A)` and `A = Q D + A₀`, the remainder
`u θ(A₀)` divides `θ(A₀)`, so its size is at most `deg A₀ < deg D = N d`. -/

namespace R_194

open Polynomial

variable (prm : R_194.Param.{u})

/-- The Euclidean size of `z`: least degree of a nonzero `A ∈ K[x]` with `z ∣ θ A`. -/
noncomputable def esize (z : Loc prm) : ℕ :=
  sInf {n | ∃ A : Polynomial prm.K, A ≠ 0 ∧ A.natDegree = n ∧ z ∣ θ prm A}

theorem exists_unit_mul_θ (z : Loc prm) (hz : z ≠ 0) :
    ∃ (u : (Loc prm)ˣ) (A : Polynomial prm.K), A ≠ 0 ∧ z = u * θ prm A := by
  obtain ⟨L, u, rfl⟩ := exists_factor_loc prm z hz
  refine ⟨u, (L.map prm.f).prod, ?_, ?_⟩
  · refine List.prod_ne_zero fun h => ?_
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact (prm.f_irreducible i).ne_zero hi
  · rw [map_list_prod, List.map_map]
    rfl

theorem esize_set_nonempty (z : Loc prm) (hz : z ≠ 0) :
    {n | ∃ A : Polynomial prm.K, A ≠ 0 ∧ A.natDegree = n ∧ z ∣ θ prm A}.Nonempty := by
  obtain ⟨u, A, hA, rfl⟩ := exists_unit_mul_θ prm z hz
  exact ⟨_, A, hA, rfl, ⟨((u⁻¹ : (Loc prm)ˣ) : Loc prm), by
    rw [mul_comm (u : Loc prm), mul_assoc, Units.mul_inv, mul_one]⟩⟩

theorem esize_le {z : Loc prm} {A : Polynomial prm.K} (hA : A ≠ 0) (h : z ∣ θ prm A) :
    esize prm z ≤ A.natDegree :=
  Nat.sInf_le ⟨A, hA, rfl, h⟩

theorem exists_esize (z : Loc prm) (hz : z ≠ 0) :
    ∃ A : Polynomial prm.K, A ≠ 0 ∧ A.natDegree = esize prm z ∧ z ∣ θ prm A :=
  Nat.sInf_mem (esize_set_nonempty prm z hz)

theorem esize_le_of_dvd {a c : Loc prm} (hc : c ≠ 0) (h : a ∣ c) : esize prm a ≤ esize prm c := by
  obtain ⟨A, hA, hdeg, hcA⟩ := exists_esize prm c hc
  exact hdeg ▸ esize_le prm hA (h.trans hcA)

theorem θ_injective : Function.Injective (θ prm) := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (R_194.A prm) (Loc prm)) :=
    IsLocalization.injective (M := R_194.Sm prm) (Loc prm)
      (R_194.Core.Sm_le_nonZeroDivisors prm.f prm.b prm.p)
  have h1 := hinj hxy
  exact R_194.Core.pol_injective (congrArg Subtype.val h1)

theorem exists_div (a d : Loc prm) (hd : d ≠ 0) :
    ∃ q : Loc prm, a - d * q = 0 ∨ (a - d * q ≠ 0 ∧ esize prm (a - d * q) < esize prm d) := by
  by_cases ha : a = 0
  · exact ⟨0, Or.inl (by simp [ha])⟩
  obtain ⟨u, A, -, rfl⟩ := exists_unit_mul_θ prm a ha
  obtain ⟨D, hD, hdeg, e, he⟩ := exists_esize prm d hd
  have hDu : IsUnit D.leadingCoeff := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hD)
  refine ⟨u * θ prm (A /ₘ (D * C (D.leadingCoeff)⁻¹)) * θ prm (C (D.leadingCoeff)⁻¹) * e, ?_⟩
  set D' := D * C (D.leadingCoeff)⁻¹ with hD'
  have hD'm : D'.Monic := monic_mul_leadingCoeff_inv hD
  have hrem : (u : Loc prm) * θ prm A - d * (u * θ prm (A /ₘ D') * θ prm (C (D.leadingCoeff)⁻¹) * e)
      = u * θ prm (A %ₘ D') := by
    have hA := modByMonic_add_div A D'
    have : θ prm A = θ prm (A %ₘ D') + θ prm D * θ prm (C (D.leadingCoeff)⁻¹) *
        θ prm (A /ₘ D') := by
      conv_lhs => rw [← hA]
      rw [hD', map_add, map_mul, map_mul]
    rw [this, he]
    ring
  rw [hrem]
  by_cases h0 : A %ₘ D' = 0
  · left; rw [h0, map_zero, mul_zero]
  · right
    refine ⟨mul_ne_zero u.ne_zero ?_, ?_⟩
    · intro h
      exact h0 (θ_injective prm (by rw [h, map_zero]))
    · have hle := esize_le prm h0 (z := (u : Loc prm) * θ prm (A %ₘ D'))
        ⟨((u⁻¹ : (Loc prm)ˣ) : Loc prm), by
          rw [mul_comm (u : Loc prm), mul_assoc, Units.mul_inv, mul_one]⟩
      have hD'1 : D' ≠ 1 := by
        rintro h1; rw [h1, modByMonic_one] at h0; exact h0 rfl
      have hlt : (A %ₘ D').natDegree < D'.natDegree := natDegree_modByMonic_lt A hD'm hD'1
      · have : D'.natDegree = D.natDegree := by
          rw [hD', natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))]
        omega

/-- The Euclidean size, with `0 ↦ 0` and `z ≠ 0 ↦ esize z + 1`. -/
noncomputable def esize' (z : Loc prm) : ℕ := by
  classical exact if z = 0 then 0 else esize prm z + 1

open Classical in
/-- The Euclidean structure on `R`. -/
@[instance_reducible]
noncomputable def isEuclideanDomain : IsEuclideanDomain (Loc prm) where
  nontrivial := inferInstance
  quotient a d := if h : d = 0 then 0 else (exists_div prm a d h).choose
  remainder a d := a - d * (if h : d = 0 then 0 else (exists_div prm a d h).choose)
  quotient_zero a := by simp
  quotient_mul_add_remainder_eq a d := by ring
  r := InvImage (· < ·) (esize' prm)
  r_wellFounded := (measure (esize' prm)).wf
  remainder_lt a d hd := by
    simp only [hd, ↓reduceDIte, InvImage, esize']
    rcases (exists_div prm a d hd).choose_spec with h | ⟨h1, h2⟩
    · simp only [h, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega
  mul_left_not_lt a d hd := by
    simp only [InvImage, esize']
    by_cases ha : a = 0
    · simp [ha]
    simp only [mul_ne_zero ha hd, ha, ↓reduceIte]
    have := esize_le_of_dvd prm (mul_ne_zero ha hd) (dvd_mul_right a d)
    omega

end R_194

/-- **`RING_000194` is a Euclidean domain (`PROP_000113`)**, for every member of the family. -/
@[dart_ring_property]
theorem P_113_R_194 (prm : R_194.Param.{u}) : P_113 (R_194 prm) :=
  ⟨inferInstance, R_194.isEuclideanDomain prm, R_194.esize' prm, fun _ _ h => h⟩

end

section

universe u

/-- **`RING_000194` is countable (`PROP_000149`).** Heitmann's `K` is countable, so
`K(x, y) = K(x)(y)` is countable; `A ⊆ K(x, y)` and `R = A_S` is a quotient of `A × S`. -/
@[dart_ring_property]
theorem P_149_R_194 (prm : R_194.Param.{u}) : P_149 (R_194 prm) := by
  have : Countable (RatFunc prm.K) := countable_ratFunc
  have : Countable (R_194.Core.Amb prm.K) := countable_ratFunc
  have : Countable (R_194.A prm) := Subtype.countable
  exact (IsLocalization.mk'_surjective (M := R_194.Sm prm)
    (S := Localization (R_194.Sm prm))).countable

end

end DartLean
