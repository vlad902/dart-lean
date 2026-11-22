module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_207.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Regular.StableRangeRefutations

@[expose] public section

/-! # `R_207`: ring-property facts

Proofs of `P_m` facts about `R_207` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000207 = ℚ[x, y]` lacks stable range 1 (`PROP_000027`)

The substitution `x ↦ X`, `y ↦ 0` is a ring hom `ℚ[x, y] →+* ℚ[X]` sending the unimodular pair
`(x, 1 - x²)` (witnessed by `x`) to `(X, 1 - X²)`, and `X + s(1 - X²)` is never a unit of `ℚ[X]`. -/

/-- `PROP_000027` (stable range 1) fails for `RING_000207`. -/
@[dart_ring_property]
theorem not_P_27_R_207 : ¬ P_27 R_207 := by
  let φ : R_207 →+* Polynomial ℚ :=
    (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0) :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ).toRingHom
  have hx : φ (MvPolynomial.X 0) = Polynomial.X := by
    change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial ℚ) else 0)
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = Polynomial.X
    simp
  refine StableRangeRefute.not_isStableRange1_of_hom φ (MvPolynomial.X 0)
    (1 - MvPolynomial.X 0 ^ 2) (MvPolynomial.X 0) (by unfold R_207; ring) fun s => ?_
  rw [map_sub, map_one, map_pow, hx]
  exact StableRangeRefute.not_isUnit_X_add_mul_one_sub_X_sq s

end

section

/-- `ℚ[x, y]` is a UFD (Gauss's theorem, Mathlib's `MvPolynomial` instance). -/
@[dart_ring_property]
theorem P_114_R_207 : P_114 R_207 := by
  dsimp [P_114, R_207]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_, ?_⟩ <;> infer_instance

end

section

/-- `ℚ[x, y]` is a regular ring. -/
@[dart_ring_property]
theorem P_116_R_207 : P_116 R_207 := by
  dsimp [P_116, R_207]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℚ[x, y]` is a Jacobson ring (a finitely generated algebra over a field). -/
@[dart_ring_property]
theorem P_125_R_207 : P_125 R_207 := by
  dsimp [P_125, R_207]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℚ[x, y]` is excellent: a finitely generated algebra over a field is a G-ring (Stacks 07PV),
J-2 (Stacks 07QU) and universally catenary — see `DartLean/Slop/Excellence/FieldExcellent.lean`. -/
@[dart_ring_property]
theorem P_136_R_207 : P_136 R_207 := by
  dsimp [P_136, R_207]
  refine ⟨⟨⟨mul_comm⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · exact isGrothendieckRing_of_finiteType_field R_207 R_207_finiteType
  · exact isJ2_of_finiteType_field R_207 R_207_finiteType
  · exact isUniversallyCatenaryRing_of_finiteType_field R_207 R_207_finiteType

end

section

/-- `ℚ[x, y]` is countable. -/
@[dart_ring_property]
theorem P_149_R_207 : P_149 R_207 := R_207_countable

end

section

namespace R_207

/-- Evaluation `ℚ[x, y] → ℚ` at `(0, a)`. -/
noncomputable def evalAt (a : ℚ) : R_207 →+* ℚ :=
  MvPolynomial.eval (![0, a] : Fin 2 → ℚ)

theorem evalAt_surjective (a : ℚ) : Function.Surjective (evalAt a) := fun q =>
  ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩

/-- The maximal ideal `(x, y - a)`, as the kernel of evaluation at `(0, a)`. -/
noncomputable def mx (a : ℚ) : Ideal R_207 := RingHom.ker (evalAt a)

instance (a : ℚ) : (mx a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAt_surjective a)

theorem evalAt_X0 (a : ℚ) : evalAt a (MvPolynomial.X 0) = 0 := MvPolynomial.eval_X _

theorem evalAt_X1 (a : ℚ) : evalAt a (MvPolynomial.X 1) = a := MvPolynomial.eval_X _

theorem evalAt_C (a q : ℚ) : evalAt a (MvPolynomial.C q) = q := MvPolynomial.eval_C q

end R_207

open R_207 in
/-- `RING_000207 = ℚ[x, y]` is **not an `h`-local domain** (`PROP_000166`): the nonzero ideal
`(x)` lies in the infinitely many maximal ideals `(x, y - a)`, `a ∈ ℚ`. -/
@[dart_ring_property]
theorem not_P_166_R_207 : ¬ P_166 R_207 := by
  rintro ⟨_, _, hh⟩
  let X0 : R_207 := MvPolynomial.X 0
  have hX0 : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
  have hfin := hh.finite_maximal (Ideal.span {X0})
    (by simpa [Ideal.span_singleton_eq_bot] using hX0)
  have hinj : Function.Injective (fun a : ℚ => mx a) := by
    intro a b hab
    have hmem : (MvPolynomial.X 1 - MvPolynomial.C a : R_207) ∈ mx a := by
      rw [mx, RingHom.mem_ker, map_sub, evalAt_X1, evalAt_C, sub_self]
    have hab' : mx a = mx b := hab
    rw [hab', mx, RingHom.mem_ker, map_sub, evalAt_X1, evalAt_C, sub_eq_zero] at hmem
    exact hmem.symm
  have hS : ∀ a : ℚ, mx a ∈ {m : Ideal R_207 | m.IsMaximal ∧ Ideal.span {X0} ≤ m} := by
    intro a
    refine ⟨inferInstance, ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, mx, RingHom.mem_ker]
    exact evalAt_X0 a
  exact (Set.infinite_of_injective_forall_mem hinj hS) hfin

end

end DartLean
