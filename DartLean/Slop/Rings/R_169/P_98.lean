module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-- **Every minimal ideal of `R_169` is `ℚγ`.**  If `A = R r` is minimal with `F r ≠ 0`, then
`r b₀ ≠ 0` lies in `A`, so `r = s r b₀` and `1 = F(s)·x₀` in the domain `D`, impossible. -/
theorem eq_span_γ_of_isAtom {A : Ideal R_169} (hA : IsAtom A) :
    A = Ideal.span ({γ_R169} : Set R_169) := by
  obtain ⟨r, hrA, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  have hspan : ∀ z ∈ A, z ≠ 0 → Ideal.span ({z} : Set R_169) = A := fun z hz hz0 =>
    (hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hz)).resolve_left
      (by rw [Ideal.span_singleton_eq_bot]; exact hz0)
  have hFr : F r = 0 := by
    by_contra hF
    set b : R_169 := π_169 (X (.b 0))
    have hrb0 : r * b ≠ 0 := by
      intro h
      have := congrArg F h
      rw [map_mul, F_b, map_zero] at this
      exact hF ((mul_eq_zero.mp this).resolve_right (X_ne_zero _))
    have hrb : r * b ∈ A := Ideal.mul_mem_right _ _ hrA
    have hmem : r ∈ Ideal.span ({r * b} : Set R_169) := by rw [hspan _ hrb hrb0]; exact hrA
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    have h1 := congrArg F hs
    rw [map_mul, map_mul, F_b] at h1
    have h2 : F r * (X (VarD169.x 0) * F s - 1) = 0 := by linear_combination h1
    exact X_mul_ne_one (F s) (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hF))
  have hle : A ≤ Ideal.span ({γ_R169} : Set R_169) := by
    rw [← hspan r hrA hr0, Ideal.span_singleton_le_iff_mem, ← F_eq_zero_iff]
    exact hFr
  exact (isAtom_span_γ.le_iff.mp hle).resolve_left hA.1

end R_169

/-- The socle of `R_169` (`R_169_socle_eq`). -/
@[dart_ring_fact]
theorem R_169_socle_eq : Ring.socle R_169 = Ideal.span ({γ_R169} : Set R_169) := by
  rw [socle_eq_sSup_atoms]
  exact le_antisymm (sSup_le fun A hA => (R_169.eq_span_γ_of_isAtom hA).le) (le_sSup R_169.isAtom_span_γ)

/-- **`RING_000169` has simple socle** (`PROP_000098`), left side: `Soc(R) = ℚγ`, a minimal
ideal. -/
@[dart_ring_property]
theorem P_98_left_R_169 : P_98.left R_169 := by
  change IsSimpleModule R_169 (Ring.socle R_169)
  rw [R_169_socle_eq, isSimpleModule_iff_isAtom]
  exact R_169.isAtom_span_γ

/-- The right socle of the commutative ring `R_169`, read off the left one (`R_169_socle_eq`). -/
@[dart_ring_fact]
theorem R_169_socle_op_eq :
    (Ring.socle R_169ᵐᵒᵖ : Set R_169ᵐᵒᵖ) = MulOpposite.op ''
      (Ideal.span ({γ_R169} : Set R_169) : Set R_169) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_169_socle_eq))

end DartLean
