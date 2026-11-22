module

public import DartLean.Slop.Rings.R_215.Def
public import DartLean.Slop.Rings.R_215.PolynomialDescentNegatives
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_214.Dimension
public import DartLean.Slop.Rings.R_214.Properties
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_128.Meta
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Rings.R_214.Basis

@[expose] public section

/-! # `R_215`: ring-property facts

Proofs of `P_m` facts about `R_215` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000215`.**  `R_215 = R_214[X]` is a polynomial
ring over a commutative ring. -/
@[dart_ring_property]
theorem P_1_R_215 (prm : R_215.Param.{u}) : P_1 (R_215 prm) := by
  dsimp [P_1, R_215]
  infer_instance

end

section

universe u

/-- `RING_000215 = R_214[X]` has **nil Jacobson radical** (`PROP_000022`): for a commutative ring
`J(R[X])` consists of nilpotents (`jacobson_polynomial_eq_setOf_isNilpotent`). -/
@[dart_ring_property]
theorem P_22_R_215 (prm : R_215.Param.{u}) : P_22 (R_215 prm) := by
  intro x hx
  have h := jacobson_polynomial_eq_setOf_isNilpotent (R_214 prm)
  have hx' : x ∈ (Ring.jacobson (Polynomial (R_214 prm)) : Set (Polynomial (R_214 prm))) := hx
  rw [h] at hx'
  exact hx'

end

section

universe u

/-- `RING_000215 = R_214[X]` is **not co-Hopfian** (`PROP_000083`, left): the indeterminate `X`
is a nonzerodivisor and a non-unit. -/
@[dart_ring_property]
theorem not_P_83_left_R_215 (prm : R_215.Param.{u}) : ¬ P_83.left (R_215 prm) :=
  not_P_83_of_regular_nonunit (R := Polynomial (R_214 prm)) (x := Polynomial.X)
    (fun _ hy => (Polynomial.Monic.mul_left_eq_zero_iff Polynomial.monic_X).mp hy)
    Polynomial.not_isUnit_X

end

section

universe u

/-- **`RING_000215 = R_214[X]` has infinite (left) uniform dimension** (`PROP_000085` fails): the
independent family `u_k R_214` (`not_P_85_left_R_214`) extends coefficientwise to the independent
family `u_k R_214[X]` (`R_215.not_P_85_left`). -/
@[dart_ring_property]
theorem not_P_85_left_R_215 (prm : R_215.Param.{u}) : ¬ P_85.left (R_215 prm) :=
  R_215.not_P_85_left (not_P_85_left_R_214 prm)

end

section

universe u

/-! ### `RING_000215 = R_214[X]` does not have a T-nilpotent radical (`PROP_000097`)

`J(R_214[X])` is the set of nilpotents (`jacobson_polynomial_eq_setOf_isNilpotent`), which
contains the square-zero elements `w_i = x_{2i+3}(x_{2i+1} − x_{2i+2})` (`v₃, v₅, v₇, …`).  Their
products never vanish: with `y = x₁ − x₂` and `M_j = x₃ x₄ ⋯ x_{j+1}`,

`w_0 w_1 ⋯ w_n = (−1)ⁿ y M_{2n+2}`,

because `y M_j x_{j+1} = y M_j x₂` (the relation `x_{k+1}² = x_k x_{k+1}` cascades down) and
`y x₂ = 0`.  And `y M_j = x₁ M_j − x₂ M_j` is a difference of two distinct Heinzer–Lantz basis
elements, hence nonzero. -/

namespace R_214

variable (prm : R_214.Param.{u})

/-- `w_i = x_{2i+3}(x_{2i+1} − x_{2i+2})`. -/
noncomputable def w (i : ℕ) : R_214Base prm :=
  xs prm (2 * i + 2) * (xs prm (2 * i) - xs prm (2 * i + 1))

theorem w_sq (i : ℕ) : w prm i * w prm i = 0 := by
  have r1 := xs_rel prm (2 * i + 1)
  have r0 := xs_rel prm (2 * i)
  rw [w]
  linear_combination (xs prm (2 * i) - xs prm (2 * i + 1)) ^ 2 * r1
    - xs prm (2 * i + 2) * (xs prm (2 * i) - xs prm (2 * i + 1)) * r0

/-- `M_j = x₃ ⋯ x_{j+1}`. -/
noncomputable def M (j : ℕ) : R_214Base prm := ∏ i ∈ Finset.Icc 2 j, xs prm i

theorem M_eq_mono (j : ℕ) : M prm j = mono prm (0, Finset.Icc 2 j) := by simp [M, mono]

theorem ins_Icc_two {k j : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) (e : ℕ) :
    ins k (e, Finset.Icc 2 j) = ins 1 (e, Finset.Icc 2 j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [ins_succ_of_mem (b := (e, _)) (by simp; omega), ih hk (by omega)]

/-- The cascade: `M_j x_{j+1} = M_j x₂` for `j ≥ 2`. -/
theorem M_mul_xs (j : ℕ) (hj : 1 ≤ j) : M prm j * xs prm j = M prm j * xs prm 1 := by
  rw [M_eq_mono, mono_mul_xs, mono_mul_xs, ins_Icc_two hj le_rfl]

theorem y_mul_xs_one : (xs prm 0 - xs prm 1) * xs prm 1 = 0 := by
  have := xs_rel prm 0
  linear_combination -this

theorem prod_w (n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), w prm i = (-1) ^ n * ((xs prm 0 - xs prm 1) * M prm (2 * n + 2)) := by
  induction n with
  | zero =>
    simp [w, M]
    ring
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hc := M_mul_xs prm (2 * n + 2) (by omega)
    have hy := y_mul_xs_one prm
    have hM : M prm (2 * (n + 1) + 2)
        = M prm (2 * n + 2) * xs prm (2 * n + 3) * xs prm (2 * n + 4) := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, M, Finset.prod_Icc_succ_top (by omega),
        Finset.prod_Icc_succ_top (by omega)]
      rfl
    rw [hM, w]
    rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring]
    linear_combination (-1) ^ n * xs prm (2 * n + 4) * (xs prm 0 - xs prm 1) * hc
      + (-1) ^ n * xs prm (2 * n + 4) * M prm (2 * n + 2) * hy

theorem y_mul_M_ne_zero (j : ℕ) : (xs prm 0 - xs prm 1) * M prm j ≠ 0 := by
  have h0 : M prm j * xs prm 0 = mono prm (1, Finset.Icc 2 j) := by
    rw [M_eq_mono, mono_mul_xs]; rfl
  have h1 : M prm j * xs prm 1 = mono prm (0, insert 1 (Finset.Icc 2 j)) := by
    rw [M_eq_mono, mono_mul_xs, show (1 : ℕ) = 0 + 1 from rfl,
      ins_succ_of_notMem (b := (0, _)) (by simp)]
  rw [sub_mul, mul_comm, h0, mul_comm, h1]
  exact mono_sub_mono_ne_zero prm (by simp) (by simp) (by simp)

end R_214

/-- **`RING_000215 = R_214[X]` does not have a (left) T-nilpotent radical** (`PROP_000097`). -/
@[dart_ring_property]
theorem not_P_97_left_R_215 (prm : R_215.Param.{u}) : ¬ P_97.left (R_215 prm) := by
  intro h
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  set f : ℕ → Polynomial (R_214 prm) := fun i => Polynomial.C (ι (R_214.w prm i))
  have hJ : ∀ i, f i ∈ Ring.jacobson (Polynomial (R_214 prm)) := by
    intro i
    have hset := jacobson_polynomial_eq_setOf_isNilpotent (R_214 prm)
    change f i ∈ (Ring.jacobson (Polynomial (R_214 prm)) : Set (Polynomial (R_214 prm)))
    rw [hset]
    refine ⟨2, ?_⟩
    simp only [f, pow_two, ← map_mul, R_214.w_sq, map_zero]
  obtain ⟨n, hn⟩ := h f hJ
  rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range (fun i => f i) (n + 1)] at hn
  simp only [f, ← map_prod, R_214.prod_w] at hn
  rw [Polynomial.C_eq_zero, ← map_zero ι] at hn
  exact R_214.y_mul_M_ne_zero prm _
    (neg_one_pow_mul_eq_zero_iff.mp (R_214.algebraMap_injective prm hn))

end

section

universe u

/-- **`RING_000215 = R_214[X]` has zero socle** (`PROP_000100` fails): for `0 ≠ f`, `Xf ≠ 0` and
`f ∉ R·Xf`, since `f = gXf` gives `f(1 - gX) = 0` with `1 - gX` a nonzerodivisor (McCoy)
(`R_215.socle_eq_bot`). -/
@[dart_ring_property]
theorem not_P_100_left_R_215 (prm : R_215.Param.{u}) : ¬ P_100.left (R_215 prm) :=
  not_P_100_of_socle_eq_bot (R := Polynomial (R_214 prm)) R_215.socle_eq_bot

end

section

universe u

/-- A Jacobson local ring has Krull dimension `≤ 0`: every prime `P` satisfies
`P = P.jacobson = 𝔪`. -/
theorem krullDimLE_zero_of_isJacobsonRing_of_isLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] [IsJacobsonRing R] : Ring.KrullDimLE 0 R := by
  rw [Ring.krullDimLE_zero_iff]
  intro P hP
  have h := (isJacobsonRing_iff_prime_eq.mp ‹_›) P hP
  rw [← h, IsLocalRing.jacobson_eq_maximalIdeal P hP.ne_top]
  exact IsLocalRing.maximalIdeal.isMaximal R

/-- `RING_000215 = R_214[X]` is **not Jacobson** (`PROP_000125`): `R_214[X]` Jacobson would make
`R_214` Jacobson, but `R_214` is local of Krull dimension `1`. -/
@[dart_ring_property]
theorem not_P_125_R_215 (prm : R_215.Param.{u}) : ¬ P_125 (R_215 prm) := by
  rintro ⟨_, h⟩
  have h2 : IsJacobsonRing (R_214 prm) :=
    Polynomial.isJacobsonRing_polynomial_iff_isJacobsonRing.mp h
  have h3 := krullDimLE_zero_of_isJacobsonRing_of_isLocalRing (R := R_214 prm)
  rw [Ring.krullDimLE_iff, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_214_krullDim_eq prm))] at h3
  exact absurd h3 (by decide)

end

section

universe u

/-- **`RING_000215 = R_214[X]` is not J-1** (`PROP_000141`): `Reg(R_214[X])` is the preimage of
`Reg(R_214)` under the open surjection `Spec R_214[X] → Spec R_214`, so J-1 would descend to
`R_214` (`R_215.isOpen_regularLocus`), which is not J-1 (`not_P_141_R_214`). -/
@[dart_ring_property]
theorem not_P_141_R_215 (prm : R_215.Param.{u}) : ¬ P_141 (R_215 prm) := by
  rintro ⟨_, h⟩
  exact not_P_141_R_214 prm ⟨⟨⟨mul_comm⟩⟩,
    R_215.isOpen_regularLocus (A := R_214 prm) h⟩

end

section

universe u

/-- **`RING_000215 = R_214[X]` is not J-0** (`PROP_000142`): a nonempty open set of regular
points of `Spec R_214[X]` maps onto a nonempty open set of regular points of `Spec R_214`
(`R_215.exists_open_regular`), and `R_214` is not J-0 (`not_P_142_R_214`). -/
@[dart_ring_property]
theorem not_P_142_R_215 (prm : R_215.Param.{u}) : ¬ P_142 (R_215 prm) := by
  rintro ⟨_, h⟩
  exact not_P_142_R_214 prm ⟨⟨⟨mul_comm⟩⟩,
    R_215.exists_open_regular (A := R_214 prm) h⟩

end

section

universe u

/-- **`RING_000215 = R_214[X]` is not Armendariz** (`PROP_000155`): Armendariz passes to the
subring `R_214` (`R_215.not_P_155`), which is not Armendariz (`not_P_155_R_214`, witnesses
`(v₃ + v₅ t)(v₃ − v₅ t) = 0`, `v₃ v₅ ≠ 0`). -/
@[dart_ring_property]
theorem not_P_155_R_215 (prm : R_215.Param.{u}) : ¬ P_155 (R_215 prm) :=
  R_215.not_P_155 (not_P_155_R_214 prm)

end

end DartLean
