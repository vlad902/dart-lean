module

public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.Rings.R_199.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_3.Properties
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Matrix.ICMatrixPID
public import DartLean.Slop.Rings.R_198.Properties
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_70.Meta

@[expose] public section

/-! # `R_199`: ring-property facts

Proofs of `P_m` facts about `R_199` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `PROP_000070` (hereditary) for `RING_000199`, `M₂(ℍ[X])`

`ℍ[X]` is hereditary on both sides (`P_70_left_R_198` / `P_70_right_R_198`), and hereditariness
passes to matrix rings (`MP_2_P_70`).  For the right-hand cell,
`RingProperty.right_matrix_of_MP_2` applies `MP_2_P_70` to `R_198ᵐᵒᵖ` and transports along
`RingEquiv.mopMatrix : M₂(Rᵐᵒᵖ) ≃+* M₂(R)ᵐᵒᵖ`. -/

@[dart_ring_property]
theorem P_70_left_R_199 : P_70.left R_199 :=
  MP_2_P_70 (R := R_198) 2 (by norm_num) P_70_left_R_198

@[dart_ring_property]
theorem P_70_right_R_199 : P_70.right R_199 :=
  RingProperty.right_matrix_of_MP_2 MP_2_P_70 (R := R_198) 2 (by norm_num) P_70_right_R_198

end

section

open Polynomial MulOpposite

/-- **A non-summand criterion for left ideals.** If `c` is left regular, `c * m ∈ L` but `m ∉ L`,
then the left ideal `L` is not a direct summand of `S`.  Writing `1 = l + q` with `l ∈ L`, `q ∈ p`,
the element `c * m * q = c * m - c * m * l` lies in `L ⊓ p = ⊥`, so `m * q = 0` and `m = m * l ∈ L`. -/
theorem not_isCompl_of_regular_mul_mem {S : Type*} [Ring S] (L : Submodule S S) (c m : S)
    (hc : IsLeftRegular c) (hcm : c * m ∈ L) (hm : m ∉ L) : ¬ ∃ p : Submodule S S, IsCompl L p := by
  rintro ⟨p, hp⟩
  have h1 : (1 : S) ∈ L ⊔ p := hp.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨l, hl, q, hq, hlq⟩ := Submodule.mem_sup.mp h1
  have hqp : c * m * q ∈ p := by
    have := p.smul_mem (c * m) hq; rwa [smul_eq_mul] at this
  have hqL : c * m * q ∈ L := by
    have h2 : c * m * q = c * m - c * m * l := by
      have h3 : c * m = c * m * (l + q) := by rw [hlq, mul_one]
      rw [mul_add] at h3
      rw [eq_sub_iff_add_eq, add_comm, ← h3]
    rw [h2]
    refine L.sub_mem hcm ?_
    have := L.smul_mem (c * m) hl; rwa [smul_eq_mul] at this
  have h0 : c * m * q = 0 := by
    have : c * m * q ∈ L ⊓ p := ⟨hqL, hqp⟩
    rwa [hp.inf_eq_bot, Submodule.mem_bot] at this
  have hmq : m * q = 0 := hc (show c * (m * q) = c * 0 by rw [← mul_assoc, h0, mul_zero])
  apply hm
  have : m = m * l := by
    calc m = m * (l + q) := by rw [hlq, mul_one]
      _ = m * l := by rw [mul_add, hmq, add_zero]
  rw [this]
  have := L.smul_mem m hl; rwa [smul_eq_mul] at this

local notation "D" => Polynomial (Quaternion ℝ)

namespace R_199

/-- `e = E₀₀`. -/
noncomputable def e : Matrix (Fin 2) (Fin 2) D := !![1, 0; 0, 0]
/-- `f = E₀₀ + X E₁₀`. -/
noncomputable def f : Matrix (Fin 2) (Fin 2) D := !![1, 0; X, 0]
/-- `m = E₁₀`. -/
noncomputable def m : Matrix (Fin 2) (Fin 2) D := !![0, 0; 1, 0]
/-- The central scalar matrix `X · 1`. -/
noncomputable def c : Matrix (Fin 2) (Fin 2) D := !![X, 0; 0, X]

theorem e_idem : IsIdempotentElem e := by
  unfold IsIdempotentElem e; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem f_idem : IsIdempotentElem f := by
  unfold IsIdempotentElem f; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem X_mul_ne_one (p : D) : X * p ≠ 1 := by
  intro h
  have := congrArg (fun q : D => q.coeff 0) h
  simp at this

/-- Membership in the left ideal `Rᵐᵒᵖ (op e) ⊔ Rᵐᵒᵖ (op f)`, read as the right ideal `eR + fR`. -/
theorem mem_sup_iff (x : (Matrix (Fin 2) (Fin 2) D)ᵐᵒᵖ) :
    x ∈ Ideal.span {op e} ⊔ Ideal.span {op f} ↔
      ∃ A B : Matrix (Fin 2) (Fin 2) D, unop x = e * A + f * B := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨unop a, unop b, by simp⟩
  · rintro ⟨A, B, h⟩
    refine Submodule.mem_sup.mpr ⟨op A • op e, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), op B • op f, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), ?_⟩
    apply unop_injective
    simp [h]

end R_199

open R_199 in
/-- **`RING_000199 = M₂(ℍ[X])` is not right quasi-continuous** (`PROP_000109`, DART side `3`).

In `D² = ℍ[X]²` (columns), `A = (1,0)ᵀD` and `B = (1,X)ᵀD` are summands with `A ∩ B = 0`, but
`A + B = D ⊕ XD` is essential, proper and not a summand: condition (C3) fails.  Matrix-wise: the
idempotents `e = E₀₀`, `f = E₀₀ + X E₁₀` have `eR ∩ fR = 0`, while `X E₁₀ = (f - e) E₀₀ ∈ eR + fR`
and `E₁₀ ∉ eR + fR` (its `(1,0)` entry would be a multiple `X b` of `X`), so `eR + fR` is not a
summand (`not_isCompl_of_regular_mul_mem`, `X` being a central non-zero-divisor). -/
@[dart_ring_property]
theorem not_P_109_right_R_199 : ¬ P_109.right R_199 := by
  rintro ⟨-, h⟩
  have hX : (X : D) ≠ 0 := X_ne_zero
  have he : IsIdempotentElem (op e : (Matrix (Fin 2) (Fin 2) D)ᵐᵒᵖ) := by
    change op e * op e = op e; rw [← op_mul, e_idem.eq]
  have hf : IsIdempotentElem (op f : (Matrix (Fin 2) (Fin 2) D)ᵐᵒᵖ) := by
    change op f * op f = op f; rw [← op_mul, f_idem.eq]
  have hinf : Ideal.span {op e} ⊓ Ideal.span {op f} =
      (⊥ : Ideal (Matrix (Fin 2) (Fin 2) D)ᵐᵒᵖ) := by
    refine eq_bot_iff.mpr fun x ⟨hxe, hxf⟩ => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxe
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxf
    have hb' : f * unop b = e * unop a := by
      have := congrArg unop hb; simpa using this
    have hrow : ∀ j, (unop b) 0 j = 0 := by
      intro j
      have := congrArg (fun M => M 1 j) hb'
      simpa [e, f, Matrix.mul_apply, hX] using this
    have hfb : f * unop b = 0 := by
      refine Matrix.ext fun i j => ?_; fin_cases i <;> simp [f, Matrix.mul_apply, hrow]
    rw [Submodule.mem_bot, ← hb]
    apply unop_injective
    simpa using hfb
  obtain hp := h (op e) (op f) he hf hinf
  refine not_isCompl_of_regular_mul_mem _ (op c) (op m) ?_ ?_ ?_ hp
  · intro y z hyz
    have h1 : unop y * c = unop z * c := by
      have := congrArg unop hyz; simpa using this
    apply unop_injective
    refine Matrix.ext fun i j => ?_
    have := congrArg (fun M => M i j) h1
    fin_cases j <;> simpa [c, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, hX] using this
  · refine (mem_sup_iff _).mpr ⟨-!![1, 0; 0, 0], !![1, 0; 0, 0], ?_⟩
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [m, c, e, f, Matrix.mul_apply]
  · intro hmem
    obtain ⟨A, B, hAB⟩ := (mem_sup_iff _).mp hmem
    have := congrArg (fun M => M 1 0) hAB
    simp [m, e, f, Matrix.vecMul, dotProduct] at this
    exact X_mul_ne_one _ this.symm

end

section

/-- DART records `PROP_000149` (countable) as **false on both sides** for `RING_000199`
(`M₂(ℍ[X])`), with the reason "ring=3 lacks property=149 and is SUBRING_OF ring=199".

DART's stated route is `MP_3_P_149` (subrings) applied contrapositively to `R_3 = ℝ`, but that
structural link is *not* realised at the Lean level here: `ℝ ⊆ M₂(ℍ[X])` (as constant scalar
matrices) is not built as a `Subring R_199` anywhere in this repo.  Rather than bundle the subring
plus the `RingEquiv ↥S ≃+* R_3`, this reproduces DART's actual reasoning directly, as the same
chain of injections that the subring would encode:
`ℝ ↪ ℍ` (`algebraMap`, injective out of a division ring), `ℍ ↪ ℍ[X]` (`Polynomial.C`), and
`ℍ[X] ↪ M₂(ℍ[X])` (constant matrices).  Countability pulls back along each, so a countable
`R_199` would make `R_3 = ℝ` countable, contradicting `not_P_149_R_3` (`#ℝ = 𝔠`).

`P_149` is a `SymmetricRingProperty`, so this covers `has_on_left = has_on_right = false`. -/
@[dart_ring_property]
theorem not_P_149_R_199 : ¬ P_149 R_199 := by
  dsimp [P_149, R_199]
  intro h
  have h1 : Countable (Polynomial (Quaternion ℝ)) :=
    Function.Injective.countable
      (f := fun p : Polynomial (Quaternion ℝ) =>
        (Matrix.of fun _ _ => p : Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))))
      (fun p q hpq => by
        simpa using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ)) => M 0 0) hpq)
  have h2 : Countable (Quaternion ℝ) := Polynomial.C_injective.countable
  refine not_P_149_R_3 ?_
  dsimp [P_149, R_3]
  exact (algebraMap ℝ (Quaternion ℝ)).injective.countable

end

section

/-- **`R_199 = M₂(ℍ[X])` is an IC ring** (`PROP_000158`, recorded by DART as true on both sides,
`input` origin, citing Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005),
Proposition 5.10: *"Since `D[x]` is a PRID, all modules in `P(D[x])` are free. By 5.7, this implies
that `D[x]` is stably IC, so `R = Mₙ(D[x])` is IC."*).

`ℍ[X]` is a (noncommutative) left principal ideal domain — `Polynomial.isPrincipalIdealRing`,
from the left division algorithm, the same input as `P_65_left_R_198` — so every submodule of
`ℍ[X]²`
is free of finite rank (`free_finite_submodule_pi`) and the rank count gives internal cancellation
for the module `ℍ[X]²`, hence for its endomorphism ring `M₂(ℍ[X])`
(`ic_matrix_of_isPrincipalIdealRing`).

Note that IC is not Morita invariant, so this cell genuinely cannot be reduced to `R_198`; and the
matrix size matters, since `R_201 = M₂(ℍ[X])[Y] ≅ M₂(ℍ[X, Y])` is *not* IC. -/
@[dart_ring_property]
theorem P_158_R_199 : P_158 R_199 := by
  have : IsPrincipalIdealRing (Polynomial (Quaternion ℝ)) :=
    Polynomial.isPrincipalIdealRing (Quaternion ℝ)
  exact ic_matrix_of_isPrincipalIdealRing (R := Polynomial (Quaternion ℝ)) 2

end

end DartLean
