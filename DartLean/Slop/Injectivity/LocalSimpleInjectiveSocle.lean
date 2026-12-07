module

public import DartLean.Slop.Injectivity.BabaOshiro
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

universe u

namespace DartLean

namespace LocalSimpleInjectiveSocle

/-! # A local simple-injective ring with nonzero socle has simple socles on both sides

Left-handed core of **T_100442** (`DartLean/Slop/RingTheorems/T_100442.lean`), generalizing
Baba–Oshiro, *Classical Artinian Rings and Related Topics* (2009), Fact 10.1.5(1), p. 263.

Let `R` be a local ring that is left simple-injective (`P_107.left`) with a nonzero left socle.

* **Left socle.**  `R = R·1` and `1` is a local idempotent, so by Nicholson–Yousif Lemma 6.11
  (`isSimpleModule_of_isSemisimpleModule_of_le_span`) the semisimple left ideal `socle R` is simple.
* **Right socle.**  Fix `0 ≠ s ∈ socle R`.  For any `x ≠ 0`, the left annihilator of `x` consists of
  nonunits, hence lies in `J(R)`, which kills `s`; so `a x ↦ a s` is a well-defined map
  `R x → R` with simple image `R s` (= the simple left socle).  Simple-injectivity makes it right
  multiplication by some `c`, so `x c = s`.  Thus every nonzero right ideal contains `s`, and
  `s R` is the minimum nonzero right ideal, i.e. the (simple) right socle.

No chain condition and no hypothesis on `J(R)` beyond locality is needed.
-/

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- In a local ring `1` is a local idempotent. -/
theorem isLocalIdempotent_one : IsLocalIdempotent (1 : R) where
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  mem_jacobson_or_isUnit a _ _ := by
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      exact Or.inr ⟨↑u⁻¹, one_mul _, mul_one _, u.mul_inv, u.inv_mul⟩
    · exact Or.inl (IsLocalRing.mem_jacobson_of_not_isUnit ha)

/-- **Left socle of a local left simple-injective ring is simple** (if nonzero). -/
theorem isSimpleModule_socle (hsi : P_107.left R) (h0 : Ring.socle R ≠ ⊥) :
    IsSimpleModule R (Ring.socle R) :=
  isSimpleModule_of_isSemisimpleModule_of_le_span hsi isLocalIdempotent_one
    (by rw [Ideal.span_singleton_one]; exact le_top) h0 (isSemisimpleModule_of_le_socle le_rfl)

/-- **Every nonzero element right-divides into the left socle**: in a local left simple-injective
ring, for `s` in the left socle and `x ≠ 0` there is `c` with `x * c = s`. -/
theorem exists_mul_eq_of_mem_socle (hsi : P_107.left R) {s : R} (hs : s ∈ Ring.socle R) {x : R}
    (hx : x ≠ 0) : ∃ c : R, x * c = s := by
  by_cases hs0 : s = 0
  · exact ⟨0, by simp [hs0]⟩
  have hsoc : IsSimpleModule R (Ring.socle R) :=
    isSimpleModule_socle hsi (fun h => hs0 (by simpa [h] using hs))
  have hle : Ideal.torsionOf R R x ≤ LinearMap.ker (LinearMap.toSpanSingleton R R s) := by
    intro a ha
    rw [Ideal.mem_torsionOf_iff] at ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have haJ : a ∈ Ring.jacobson R := IsLocalRing.mem_jacobson_of_not_isUnit fun hu => hx (by
      obtain ⟨u, rfl⟩ := hu
      have := congrArg (fun y => (↑u⁻¹ : R) * y) ha
      simpa [smul_eq_mul, ← mul_assoc] using this)
    exact jacobson_mul_socle_eq_zero haJ hs
  let f : Ideal.span {x} →ₗ[R] R :=
    ((Ideal.torsionOf R R x).liftQ (LinearMap.toSpanSingleton R R s) hle).comp
      (Ideal.quotTorsionOfEquivSpanSingleton R R x).symm.toLinearMap
  have hfx : f ⟨x, Ideal.mem_span_singleton_self x⟩ = s := by
    have h1 : (Ideal.quotTorsionOfEquivSpanSingleton R R x).symm
        ⟨x, Ideal.mem_span_singleton_self x⟩ = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk]
      simp
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
  have hrange : LinearMap.range f = Ideal.span {s} := by
    simp only [f]
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_liftQ,
      ← LinearMap.span_singleton_eq_range]
  have hspan : Ideal.span {s} = Ring.socle R := by
    have hat := isSimpleModule_iff_isAtom.mp hsoc
    rcases hat.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hs) with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self s : s ∈ (⊥ : Ideal R)) (by simpa using hs0)
    · exact h
  obtain ⟨c, hc⟩ := (extends_iff_eq_mulRight f).mp
    (hsi _ f (by rw [hrange, hspan]; exact hsoc))
  exact ⟨c, by rw [← hc x (Ideal.mem_span_singleton_self x), hfx]⟩

/-- **Left-handed core of T_100442**: a local, left simple-injective ring with nonzero left socle has
a simple left socle and a simple right socle. -/
theorem P_98_left_and_right (hsi : P_107.left R) (h0 : P_100.left R) :
    P_98.left R ∧ P_98.right R := by
  have h0' : Ring.socle R ≠ ⊥ := h0
  refine ⟨isSimpleModule_socle hsi h0', ?_⟩
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0'
  refine P_98_of_isLeast (R := Rᵐᵒᵖ) (Ideal.span {MulOpposite.op s}) ?_ fun I hI => ?_
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact MulOpposite.op_ne_zero_iff s |>.mpr hs0
  · obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨c, hc⟩ := exists_mul_eq_of_mem_socle hsi hs
      (x := MulOpposite.unop y) (by simpa using hy0)
    rw [Ideal.span_singleton_le_iff_mem, ← hc, MulOpposite.op_mul, MulOpposite.op_unop]
    exact I.mul_mem_left _ hyI

end LocalSimpleInjectiveSocle

end DartLean
