module

public import DartLean.Slop.Rings.R_74.HurwitzNorm
public import Mathlib.Data.Rat.Floor

@[expose] public section

open Quaternion

namespace DartLean

/-! # The division algorithm for the Hurwitz quaternions

`RING_000074` is a **noncommutative Euclidean domain** for the norm form: for every rational
quaternion `z` there is a Hurwitz quaternion `q` with `normSq (z - q) < 1`.

Rounding each coordinate to the nearest integer gives an all-integer `q₀` with every coordinate
of `e = z - q₀` of absolute value `≤ 1/2`, hence `normSq e ≤ 4 · (1/4) = 1`.  If that is not
already `< 1` then every coordinate of `e` is exactly `±1/2`, so `e` is *itself* a Hurwitz
quaternion (the half-integer branch) and `q₀ + e` gives remainder `0`.

This is exactly the point at which the Hurwitz order beats the Lipschitz order `RING_000075`:
for `ℍ[ℤ]` the bound `normSq e ≤ 1` cannot be improved, and `ℍ[ℤ]` is *not* a principal ideal
ring. -/

private theorem half_int_of_sq_eq {t : ℚ} (h : t ^ 2 = 1 / 4) : ∃ m : ℤ, t = (m : ℚ) + 1 / 2 := by
  have hfac : (t - 1 / 2) * (t + 1 / 2) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨-1, by push_cast; linarith⟩

/-- **The Hurwitz order has covering radius `< 1` for the norm form.** -/
theorem R_74_exists_near (z : Quaternion ℚ) :
    ∃ q : R_74, normSq (z - (q : Quaternion ℚ)) < 1 := by
  set a : ℤ := round z.re with ha
  set b : ℤ := round z.imI with hb
  set c : ℤ := round z.imJ with hc
  set d : ℤ := round z.imK with hd
  set q₀ : Quaternion ℚ := ⟨(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)⟩ with hq₀
  have hq₀H : IsHurwitz q₀ := Or.inl ⟨a, b, c, d, rfl, rfl, rfl, rfl⟩
  set e : Quaternion ℚ := z - q₀ with he
  have hre : e.re = z.re - (a : ℚ) := rfl
  have hi : e.imI = z.imI - (b : ℚ) := rfl
  have hj : e.imJ = z.imJ - (c : ℚ) := rfl
  have hk : e.imK = z.imK - (d : ℚ) := rfl
  have bnd : ∀ t : ℚ, (t - (round t : ℚ)) ^ 2 ≤ 1 / 4 := by
    intro t
    have h1 : |t - (round t : ℚ)| ≤ 1 / 2 := abs_sub_round t
    nlinarith [abs_nonneg (t - (round t : ℚ)), sq_abs (t - (round t : ℚ))]
  have b1 : e.re ^ 2 ≤ 1 / 4 := by rw [hre, ha]; exact bnd _
  have b2 : e.imI ^ 2 ≤ 1 / 4 := by rw [hi, hb]; exact bnd _
  have b3 : e.imJ ^ 2 ≤ 1 / 4 := by rw [hj, hc]; exact bnd _
  have b4 : e.imK ^ 2 ≤ 1 / 4 := by rw [hk, hd]; exact bnd _
  have hnorm : normSq e = e.re ^ 2 + e.imI ^ 2 + e.imJ ^ 2 + e.imK ^ 2 := normSq_def' e
  by_cases hlt : normSq e < 1
  · exact ⟨⟨q₀, hq₀H⟩, hlt⟩
  · -- every coordinate of `e` is exactly `±1/2`, so `e` itself is Hurwitz
    push Not at hlt
    rw [hnorm] at hlt
    have e1 : e.re ^ 2 = 1 / 4 := by linarith
    have e2 : e.imI ^ 2 = 1 / 4 := by linarith
    have e3 : e.imJ ^ 2 = 1 / 4 := by linarith
    have e4 : e.imK ^ 2 = 1 / 4 := by linarith
    obtain ⟨m1, hm1⟩ := half_int_of_sq_eq e1
    obtain ⟨m2, hm2⟩ := half_int_of_sq_eq e2
    obtain ⟨m3, hm3⟩ := half_int_of_sq_eq e3
    obtain ⟨m4, hm4⟩ := half_int_of_sq_eq e4
    have heH : IsHurwitz e := Or.inr ⟨m1, m2, m3, m4, hm1, hm2, hm3, hm4⟩
    refine ⟨⟨q₀ + e, isHurwitz_add hq₀H heH⟩, ?_⟩
    have : z - ((⟨q₀ + e, isHurwitz_add hq₀H heH⟩ : R_74) : Quaternion ℚ) = 0 := by
      change z - (q₀ + e) = 0
      rw [he]; abel
    rw [this, map_zero]
    norm_num

/-- **Left division with remainder in the Hurwitz order.** -/
theorem R_74_left_div (β α : R_74) (hα : α ≠ 0) :
    ∃ q : R_74, normSq ((β : Quaternion ℚ) - (q : Quaternion ℚ) * (α : Quaternion ℚ))
      < normSq ((α : Quaternion ℚ)) := by
  have hα' : (α : Quaternion ℚ) ≠ 0 := fun h => hα (Subtype.ext h)
  obtain ⟨q, hq⟩ := R_74_exists_near ((β : Quaternion ℚ) * (α : Quaternion ℚ)⁻¹)
  refine ⟨q, ?_⟩
  have hsplit : (β : Quaternion ℚ) - (q : Quaternion ℚ) * (α : Quaternion ℚ)
      = ((β : Quaternion ℚ) * (α : Quaternion ℚ)⁻¹ - (q : Quaternion ℚ)) * (α : Quaternion ℚ) := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hα', mul_one]
  rw [hsplit, map_mul]
  calc normSq ((β : Quaternion ℚ) * (α : Quaternion ℚ)⁻¹ - (q : Quaternion ℚ))
        * normSq ((α : Quaternion ℚ))
      < 1 * normSq ((α : Quaternion ℚ)) :=
        mul_lt_mul_of_pos_right hq (lt_of_le_of_ne normSq_nonneg (fun h => hα' (Quaternion.normSq_eq_zero.mp h.symm)))
    _ = normSq ((α : Quaternion ℚ)) := one_mul _

/-- The norm of a Hurwitz quaternion as a natural number. -/
theorem R_74_normSq_nat (x : R_74) : ∃ n : ℕ, normSq ((x : Quaternion ℚ)) = (n : ℚ) := by
  obtain ⟨k, hk⟩ := R_74_normSq_int x.property
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := hk ▸ normSq_nonneg
  have hk0' : 0 ≤ k := by exact_mod_cast hk0
  exact ⟨k.toNat, by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk0').symm⟩

/-- **`RING_000074` is a principal ideal ring**: pick a nonzero element of minimal norm and
divide. -/
instance R_74_isPrincipalIdealRing : IsPrincipalIdealRing R_74 := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · exact ⟨⟨0, by rw [hI, Submodule.span_zero_singleton]⟩⟩
  · set S : Set ℕ :=
      {n | ∃ β : R_74, β ∈ I ∧ β ≠ 0 ∧ normSq ((β : Quaternion ℚ)) = (n : ℚ)} with hS
    have hSne : ∃ n, n ∈ S := by
      obtain ⟨β, hβI, hβ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨n, hn⟩ := R_74_normSq_nat β
      exact ⟨n, β, hβI, hβ0, hn⟩
    obtain ⟨α, hαI, hα0, hαn⟩ : ∃ α : R_74, α ∈ I ∧ α ≠ 0 ∧
        ∀ γ : R_74, γ ∈ I → γ ≠ 0 →
          normSq ((α : Quaternion ℚ)) ≤ normSq ((γ : Quaternion ℚ)) := by
      obtain ⟨α, hαI, hα0, hαeq⟩ := Nat.find_spec hSne
      refine ⟨α, hαI, hα0, fun γ hγI hγ0 => ?_⟩
      obtain ⟨m, hm⟩ := R_74_normSq_nat γ
      have hmS : m ∈ S := ⟨γ, hγI, hγ0, hm⟩
      have := Nat.find_le (h := hSne) hmS
      rw [hαeq, hm]
      exact_mod_cast this
    refine ⟨⟨α, le_antisymm ?_ ?_⟩⟩
    · intro β hβ
      obtain ⟨q, hq⟩ := R_74_left_div β α hα0
      set r : R_74 := β - q * α with hr
      have hrI : r ∈ I := I.sub_mem hβ (I.mul_mem_left q hαI)
      have hrcoe : ((r : R_74) : Quaternion ℚ)
          = (β : Quaternion ℚ) - (q : Quaternion ℚ) * (α : Quaternion ℚ) := rfl
      have hr0 : r = 0 := by
        by_contra hne
        have := hαn r hrI hne
        rw [hrcoe] at this
        exact absurd hq (not_lt.mpr this)
      have hβq : β = q * α := by
        have := sub_eq_zero.mp hr0
        exact this
      rw [hβq]
      exact Submodule.mem_span_singleton.mpr ⟨q, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hαI

end DartLean
