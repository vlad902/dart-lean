module

public import DartLean.Slop.Products.EventuallyConstSubring
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

/-! # Units and zero divisors of `EvConst`

For the eventually constant sequence ring `EvConst S` over a field: `EvConst.isUnit_iff`
(no zero coordinate, and the eventual value is a unit of `S`) and `EvConst.mem_zeroDivisors_iff`
(some coordinate is zero).
-/

@[expose] public section

namespace DartLean

variable {D : Type*} [Field D] (S : Subring D)

/-- **Units of `R(D, S)`** (`D` a field): the sequences with no zero coordinate whose eventual
value `b` is a unit of `S` (that is, `b, b⁻¹ ∈ S`). -/
theorem EvConst.isUnit_iff (x : EvConst S) :
    IsUnit x ↔ (∀ n, (x : ℕ → D) n ≠ 0) ∧
      ∃ b ∈ S, b⁻¹ ∈ S ∧ ∃ N, ∀ i ≥ N, (x : ℕ → D) i = b := by
  constructor
  · intro hx
    refine ⟨fun n => ?_, ?_⟩
    · have : IsUnit ((x : ℕ → D) n) := hx.map (EvConst.eval S n)
      exact this.ne_zero
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨b, hb, N, hN⟩ := (u : EvConst S).property
      obtain ⟨c, hc, M, hM⟩ := (↑u⁻¹ : EvConst S).property
      have hi : max N M ≥ N ∧ max N M ≥ M := ⟨le_max_left _ _, le_max_right _ _⟩
      have h1 : (u : EvConst S).val (max N M) * (↑u⁻¹ : EvConst S).val (max N M) = 1 :=
        congrFun (congrArg Subtype.val u.mul_inv) (max N M)
      rw [hN _ hi.1, hM _ hi.2] at h1
      have : c = b⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact ⟨b, hb, this ▸ hc, N, hN⟩
  · rintro ⟨h0, b, hb, hbi, N, hN⟩
    refine IsUnit.of_mul_eq_one (⟨fun n => ((x : ℕ → D) n)⁻¹, b⁻¹, hbi, N, fun i hi => by
      simp [hN i hi]⟩ : EvConst S) (Subtype.ext (funext fun n => ?_))
    change (x : ℕ → D) n * ((x : ℕ → D) n)⁻¹ = 1
    exact mul_inv_cancel₀ (h0 n)

/-- **Zero divisors of `R(D, S)`** (`D` a field): the sequences with a zero coordinate. -/
theorem EvConst.mem_zeroDivisors_iff (x : EvConst S) :
    x ∈ zeroDivisors (EvConst S) ↔ ∃ n, (x : ℕ → D) n = 0 := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (fun h => hy (Subtype.ext h) : (y : ℕ → D) ≠ 0)
    refine ⟨n, ?_⟩
    have h1 : (y : ℕ → D) n * (x : ℕ → D) n = 0 := congrFun (congrArg Subtype.val hyx) n
    exact (mul_eq_zero.mp h1).resolve_left hn
  · rintro ⟨n, hn⟩
    refine ⟨⟨Pi.single n 1, 0, S.zero_mem, n + 1, fun i hi => ?_⟩, ?_, ?_⟩
    · exact Pi.single_eq_of_ne (by omega) _
    · intro h
      have h1 : (Pi.single n (1 : D) : ℕ → D) n = (0 : ℕ → D) n := congrFun (congrArg Subtype.val h) n
      simp at h1
    · refine Subtype.ext (funext fun i => ?_)
      change (Pi.single n (1 : D) : ℕ → D) i * (x : ℕ → D) i = 0
      by_cases hi : i = n
      · subst hi; simp [hn]
      · simp [hi]

end DartLean
