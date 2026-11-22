module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_32.Def

@[expose] public section

open Polynomial

namespace DartLean

namespace R_32

/-- Every sign vector `(ε₁, ε₂) ∈ {±1}²` is the image of a unit of `R_32` (one of `±1`, `±x`). -/
theorem exists_isUnit_toPairQuot {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ u : R_32, IsUnit u ∧ R_32_toPairQuot u = (ε₁, ε₂) := by
  have hx : R_32_toPairQuot (Ideal.Quotient.mk R_32_ideal X) = (1, -1) := by
    rw [R_32_toPairQuot_mk]; simp
  have key : ∃ u : R_32, R_32_toPairQuot u = (ε₁, ε₂) := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨1, by rw [map_one]; rfl⟩
    · exact ⟨_, hx⟩
    · exact ⟨-Ideal.Quotient.mk R_32_ideal X, by rw [map_neg, hx]; rfl⟩
    · exact ⟨-1, by rw [map_neg, map_one]; rfl⟩
  obtain ⟨u, hu⟩ := key
  have huu : u * u = 1 := R_32_toPairQuot_injective (by
    rw [map_mul, map_one, hu]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl)
  exact ⟨u, ⟨{ val := u, inv := u, val_inv := huu, inv_val := huu }, rfl⟩, hu⟩

/-- In `ℤ`, `a = s b` and `b = t a` force `a = ε b` with `ε = ±1`. -/
theorem int_assoc {a b s t : ℤ} (hs : a = s * b) (ht : b = t * a) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a = ε * b := by
  by_cases hb : b = 0
  · exact ⟨1, Or.inl rfl, by rw [hs, hb]; ring⟩
  · have h1 : t * s = 1 := by
      have : b = (t * s) * b := by rw [mul_assoc, ← hs, ← ht]
      exact (mul_left_eq_self₀.mp this.symm).resolve_right hb
    exact ⟨s, Int.eq_one_or_neg_one_of_mul_eq_one' h1 |>.elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2), hs⟩

end R_32

/-- **`RING_000032 = ℤ[x]/(x² − 1)` has the unique generator property** (`PROP_000157`), on the
left.  Embedding `R_32 ↪ ℤ × ℤ`, `f ↦ (f(1), f(−1))`: `Ra = Rb` makes the coordinates of `a` and `b`
agree up to signs `ε₁, ε₂ ∈ {±1}`, and every sign vector is the image of a unit (`±1`, `±x`). -/
@[dart_ring_property]
theorem P_157_left_R_32 : P_157.left R_32 := by
  intro a b hab
  have ha : a ∈ {x : R_32 | ∃ r : R_32, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : R_32 | ∃ r : R_32, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hs' := congrArg R_32_toPairQuot hs
  have ht' := congrArg R_32_toPairQuot ht
  rw [map_mul, Prod.ext_iff] at hs' ht'
  simp only [Prod.fst_mul, Prod.snd_mul] at hs' ht'
  obtain ⟨ε₁, hε₁, h₁⟩ := R_32.int_assoc hs'.1 ht'.1
  obtain ⟨ε₂, hε₂, h₂⟩ := R_32.int_assoc hs'.2 ht'.2
  obtain ⟨u, hu, hu'⟩ := R_32.exists_isUnit_toPairQuot hε₁ hε₂
  refine ⟨u, hu, R_32_toPairQuot_injective ?_⟩
  rw [map_mul, hu', Prod.ext_iff]
  exact ⟨h₁, h₂⟩

/-- `RING_000032` is commutative, so UGP holds on the right as well. -/
@[dart_ring_property]
theorem P_157_right_R_32 : P_157.right R_32 :=
  (RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mp P_157_left_R_32

end DartLean
