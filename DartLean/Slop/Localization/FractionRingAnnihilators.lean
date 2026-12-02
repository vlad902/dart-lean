module

public import DartLean.Slop.RingProperties.P_89.Def
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! # Annihilator chain conditions and total quotient rings -/

namespace DartLean

variable {R : Type*} [CommRing R]

/-- **ACC on annihilators descends from `Q_cl(R)` to `R`.** -/
theorem P_89_left_of_fractionRing (hQ : P_89.left (FractionRing R)) : P_89.left R := by
  intro f hann hmono
  choose X hX using hann
  let ι := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  -- `q · ι x = 0 ↔ r x = 0` for `q · ι s = ι r`.
  have hcancel : ∀ (q : (FractionRing R)) (r : R) (s : nonZeroDivisors R), q * ι s = ι r →
      ∀ x : R, q * ι x = 0 ↔ r * x = 0 := by
    intro q r s hqrs x
    have hu : IsUnit (ι s) := IsLocalization.map_units (FractionRing R) s
    constructor
    · intro h
      apply hinj
      rw [map_mul, map_zero, ← hqrs, mul_right_comm, h, zero_mul]
    · intro h
      have : q * ι x * ι s = 0 := by
        rw [mul_right_comm, hqrs, ← map_mul, h, map_zero]
      exact (hu.mul_left_eq_zero).1 this
  let g : ℕ → Set (FractionRing R) := fun n => {q | ∀ x ∈ ι '' X n, q * x = 0}
  have hgann : ∀ n, ∃ Y : Set (FractionRing R), g n = {a | ∀ x ∈ Y, a * x = 0} := fun n => ⟨_, rfl⟩
  have hgmono : ∀ n, g n ⊆ g (n + 1) := by
    intro n q hq
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) q
    have hr : r ∈ f n := by
      rw [hX n]
      intro y hy
      exact (hcancel q r s hrs y).1 (hq _ ⟨y, hy, rfl⟩)
    have hr' := hmono n hr
    rw [hX (n + 1)] at hr'
    rintro _ ⟨x, hx, rfl⟩
    exact (hcancel q r s hrs x).2 (hr' x hx)
  obtain ⟨n, hn⟩ := hQ g hgann hgmono
  refine ⟨n, fun a ha => ?_⟩
  have hga : ι a ∈ g (n + 1) := by
    rw [hX (n + 1)] at ha
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_mul, ha x hx, map_zero]
  have hga' := hn hga
  rw [hX n]
  intro x hx
  apply hinj
  rw [map_mul, map_zero]
  exact hga' _ ⟨x, hx, rfl⟩

end DartLean
