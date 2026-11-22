module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.Slop.Rings.R_176.MatrixUnits
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.Rings.R_176.Jacobson
public import DartLean.Slop.Rings.R_100103.CenterTopRegular
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.Rings.R_176.Shift
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.PI.AbstractMatrixUnitPI
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

/-! # `R_176`: ring-property facts

Proofs of `P_m` facts about `R_176` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **Idempotents lift modulo `J(RING_000176)`** (`PROP_000026`, DART's `has_on_left = true`),
for DART's own reason *"If `e + J` is idempotent in `R/J`, write `e = d + j` in `R` where `d` is
diagonal; it is easy to see `d` is idempotent"*: `T_ω(ℚ) ⧸ J ≅ ∏_ω ℚ`
(`R_176.quotJacobsonEquiv`), and an idempotent `q` of `∏_ω ℚ` is lifted by the diagonal matrix
`diag(q)`, which is idempotent because `diag(q) diag(q) = diag(q²) = diag(q)`. -/
@[dart_ring_property]
theorem P_26_R_176 : P_26 R_176 := by
  dsimp [P_26]
  intro e' he'
  have hqidem : R_176.quotJacobsonEquiv e' * R_176.quotJacobsonEquiv e'
      = R_176.quotJacobsonEquiv e' := by
    rw [← map_mul, he']
  refine ⟨R_176.diagElt (R_176.quotJacobsonEquiv e'), ?_, ?_⟩
  · change R_176.diagElt _ * R_176.diagElt _ = R_176.diagElt _
    rw [R_176.diagElt_mul, hqidem]
  · refine R_176.quotJacobsonEquiv.injective ?_
    rw [R_176.quotJacobsonEquiv_mk, R_176.diagHom_diagElt]

end

section

/-- **`RING_000176`'s top is von Neumann regular** (`PROP_000031`, DART's `has_on_left = true`),
for DART's own reason *"Top isomorphic to `∏_ω ℚ`"*: `T_ω(ℚ) ⧸ J ≅ ∏_ω ℚ`
(`R_176.quotJacobsonEquiv`), and a product of fields is von Neumann regular coordinatewise. -/
@[dart_ring_property]
theorem P_31_R_176 : P_31 R_176 := by
  have hpi : ∀ x : ℕ → ℚ, ∃ y : ℕ → ℚ, x = x * y * x := by
    intro x
    refine ⟨fun i => (x i)⁻¹, funext fun i => ?_⟩
    by_cases h : x i = 0
    · simp [h]
    · rw [Pi.mul_apply, Pi.mul_apply, mul_inv_cancel₀ h, one_mul]
  exact CenterTopRegular.vnr_of_ringEquiv' R_176.quotJacobsonEquiv.symm hpi

end

section

/-- `RING_000176` is **not an NI ring** (`PROP_000033`): `a = ∑_{i even} E_{i,i+1}` and
`b = ∑_{i odd} E_{i,i+1}` square to zero, but `a + b` is the shift, which is never nilpotent. -/
@[dart_ring_property]
theorem not_P_33_R_176 : ¬ P_33 R_176 := by
  intro h
  have ha : IsNilpotent (R_176.sh Odd) := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact R_176.sh_mul_sh_eq_zero _ _ fun j hj hq hp => by
      have : Even (j - 1) := by rcases hq with ⟨k, hk⟩; exact ⟨k, by omega⟩
      exact (Nat.not_odd_iff_even.mpr this) hp
  have hb : IsNilpotent (R_176.sh Even) := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact R_176.sh_mul_sh_eq_zero _ _ fun j hj hq hp => by
      have : Odd (j - 1) := by rcases hq with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr this) hp
  exact R_176.not_isNilpotent_sh_add
    (fun j ⟨ho, he⟩ => (Nat.not_even_iff_odd.mpr ho) he)
    (fun j => (Nat.even_or_odd j).symm) (h.1 _ _ ha hb)

end

section

open EndFinsupp

/-! ### `RING_000176` is directly irreducible

DART records `PROP_000038` for `T_ω(ℚ)` as `has_on_left = true`.

Let `e` be a central idempotent and `q = diag(e)`.  For `j ≤ i` the matrix unit
`E = E_{j i} = e_j ⊗ e_i^*` lies in `T_ω(ℚ)`, and evaluating `e E = E e` at `e_i` gives

`column_j(e) = e E e_i = E e e_i = q_i · e_j`,

whose `j`-th coordinate reads `q_j = q_i`.  So `q` is constant, and being idempotent in `∏_ω ℚ`
it is `0` or `1`.  In the first case `e` lies in `J = ker diag` and is idempotent, hence `0`; in
the second `1 - e` does, hence `e = 1`. -/

@[dart_ring_property]
theorem P_38_R_176 : P_38 R_176 := by
  dsimp [P_38]
  intro e he hc
  -- the diagonal of `e` is constant
  have hcol : ∀ i j : ℕ, j ≤ i →
      R_176.toEnd e (Finsupp.single j (1 : ℚ))
        = R_176.diagHom e i • Finsupp.single j (1 : ℚ) := by
    intro i j hji
    set E : R_176 := ⟨rankOne i (Finsupp.single j (1 : ℚ)), rankOne_single_mem_R_176Sub' hji⟩
      with hE
    have hEend : R_176.toEnd E = rankOne i (Finsupp.single j (1 : ℚ)) := rfl
    have h := congrArg (fun f : Module.End ℚ (ℕ →₀ ℚ) => f (Finsupp.single i (1 : ℚ)))
      (congrArg R_176.toEnd (hc E))
    simp only [map_mul, hEend, mul_apply_eq_comp, rankOne_apply, Finsupp.single_eq_same,
      one_smul] at h
    rw [R_176.diagHom_apply, entry_def]
    exact h
  have hconst : ∀ i : ℕ, R_176.diagHom e i = R_176.diagHom e 0 := by
    intro i
    have h := congrArg (fun v : ℕ →₀ ℚ => v 0) (hcol i 0 (Nat.zero_le i))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
    have h2 : R_176.diagHom e 0 = R_176.diagHom e i := by
      rw [R_176.diagHom_apply, entry_def]
      exact h
    exact h2.symm
  -- an idempotent diagonal takes values in `{0, 1}`
  have hqidem : R_176.diagHom e * R_176.diagHom e = R_176.diagHom e := by rw [← map_mul, he]
  have hq0 : R_176.diagHom e 0 = 0 ∨ R_176.diagHom e 0 = 1 := by
    have hthis : R_176.diagHom e 0 * R_176.diagHom e 0 = R_176.diagHom e 0 := congrFun hqidem 0
    rcases eq_or_ne (R_176.diagHom e 0) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by rw [hthis, mul_one]))
  rcases hq0 with h0 | h1
  · left
    refine eq_zero_of_isIdempotentElem_of_mem_jacobson he ?_
    rw [R_176.jacobson_eq, RingHom.mem_ker]
    funext i
    rw [hconst i, h0]
    rfl
  · right
    have hsub : (1 : R_176) - e ∈ Ring.jacobson R_176 := by
      rw [R_176.jacobson_eq, RingHom.mem_ker, map_sub, map_one]
      funext i
      rw [Pi.sub_apply, hconst i, h1]
      simp
    have := eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub hsub
    exact (sub_eq_zero.mp this).symm

end

section

/-- `RING_000176` ($T_\omega(\mathbb Q)$) is **not** PI ring (`PROP_000051`,
`has_on_left = has_on_right = false`).

DART's recorded reason is `relationlogic.dl: ring=176 lacks property=51 because ring=44 lacks
property=51 and is SUBRING_OF ring=176` — i.e. `MP_3_P_51` applied contrapositively.  `R_44` is
*not* realised in this repo as a literal Lean-level subring of `R_176` (the two live in unrelated
ambient endomorphism rings), so the fact is proved directly instead, from the matrix units that
`R_176` — `T_ω(ℚ)`, the upper triangular `ω × ω` matrices over `ℚ` — carries.

This is DART's own argument for the source ring: *substitute the first `n` terms of `e_{i,i+1}`
into a multilinear identity*.  Since `P_51` is stated with the monic clause, the multilinearization
step is unnecessary and the single-word separation of
`AbstractMatrixUnits.not_P_51_of_matrixUnits` applies to the ring directly — no ring hom, no
injectivity. -/
@[dart_ring_property]
theorem not_P_51_R_176 : ¬ P_51 R_176 :=
  AbstractMatrixUnits.not_P_51_of_upperMatrixUnits R_176.matrixUnit
    (fun _ _ _ _ hij hkl => R_176.matrixUnit_mul hij hkl) (fun _ _ h => R_176.matrixUnit_ne_zero h)

end

section

open EndFinsupp

/-! ### `RING_000176` is right but not left co-Hopfian

DART records `PROP_000083` for `T_ω(ℚ)` as `has_on_left = false`, `has_on_right = true`.

**Left (false).**  DART's reason verbatim: *"The matrix with 1's on the superdiagonal is left
regular but not left invertible"*.  The shift `S` (`R_176.shift`) satisfies `y S = 0 → y = 0`,
because `y (e_j) = (y ∘ S)(e_{j+1}) = 0` for every `j`; but `S` lies in `J(T_ω(ℚ))`, so it is not
a unit.

**Right (true).**  In `R_176ᵐᵒᵖ` the hypothesis reads `x y = 0 → y = 0` for all `y ∈ T_ω(ℚ)`.  If
some diagonal entry `x_{mm}` vanished, then the `(m+1) × (m+1)` truncation of `x` would be an
upper triangular matrix with a zero on its diagonal, hence singular; a nonzero kernel vector `v`
of it, viewed in `ℕ →₀ ℚ` (supported in `[0, m]`), is killed by `x` — because the rows below `m`
of `x` vanish on `[0, m]` — so the nonzero rank-one matrix `v ⊗ e_m^*` lies in `T_ω(ℚ)` and is
killed by `x`.  So all diagonal entries are nonzero, `diag(x)` is a unit of `∏_ω ℚ`, and units
lift modulo `J` (`isUnit_of_isUnit_quotient_jacobson`).
-/

namespace R_176

/-- Units of `T_ω(ℚ)` are exactly the matrices with nowhere-vanishing diagonal. -/
theorem isUnit_of_diagHom_ne_zero {x : R_176} (h : ∀ i, diagHom x i ≠ 0) : IsUnit x := by
  refine isUnit_of_isUnit_quotient_jacobson R_176 ?_
  have hu : IsUnit (diagHom x) := Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (h i)
  have h2 : IsUnit (quotJacobsonEquiv (Ideal.Quotient.mk (Ring.jacobson R_176) x)) := by
    rw [quotJacobsonEquiv_mk]; exact hu
  have h3 := h2.map (quotJacobsonEquiv.symm : (ℕ → ℚ) →+* R_176 ⧸ Ring.jacobson R_176)
  have h4 : (quotJacobsonEquiv.symm : (ℕ → ℚ) →+* R_176 ⧸ Ring.jacobson R_176)
      (quotJacobsonEquiv (Ideal.Quotient.mk (Ring.jacobson R_176) x))
      = Ideal.Quotient.mk (Ring.jacobson R_176) x := quotJacobsonEquiv.symm_apply_apply _
  rwa [h4] at h3

/-- The `(m+1) × (m+1)` truncation of an element of `T_ω(ℚ)`. -/
noncomputable def trunc (x : R_176) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  fun i j => entry (R_176.toEnd x) i j

theorem trunc_isUpperTriangular (x : R_176) (m : ℕ) : (trunc x m).IsUpperTriangular := by
  intro i j hji
  exact R_176.toEnd_mem x i j hji

theorem det_trunc (x : R_176) (m : ℕ) :
    (trunc x m).det = ∏ i : Fin (m + 1), diagHom x i :=
  Matrix.det_of_isUpperTriangular (trunc_isUpperTriangular x m)

/-- **A vanishing diagonal entry produces a nonzero right annihilator.** -/
theorem exists_mul_eq_zero_of_diagHom_eq_zero {x : R_176} {m : ℕ} (hm : diagHom x m = 0) :
    ∃ y : R_176, y ≠ 0 ∧ x * y = 0 := by
  classical
  have hdet : (trunc x m).det = 0 := by
    rw [det_trunc]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))) ?_
    exact hm
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- lift `v` to a vector of `ℕ →₀ ℚ` supported in `[0, m]`
  set V : ℕ →₀ ℚ := ∑ i : Fin (m + 1), v i • Finsupp.single (i : ℕ) (1 : ℚ) with hV
  have hVapp : ∀ k : ℕ, V k = if hk : k < m + 1 then v ⟨k, hk⟩ else 0 := by
    intro k
    rw [hV, Finsupp.finsetSum_apply]
    by_cases hk : k < m + 1
    · rw [dite_eq_left hk]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (m + 1))]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro b _ hb
        rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
        intro hc
        exact hb (Fin.ext hc)
      · intro hc
        exact absurd (Finset.mem_univ _) hc
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
      intro hc
      exact hk (hc ▸ b.isLt)
  have hVne : V ≠ 0 := by
    intro hc
    refine hv0 (funext fun i => ?_)
    have := congrArg (fun w : ℕ →₀ ℚ => w (i : ℕ)) hc
    rw [hVapp] at this
    rw [dite_eq_left i.isLt] at this
    simpa using this
  have hVsupp : ∀ k, m < k → V k = 0 := by
    intro k hk
    rw [hVapp, dite_eq_right (by omega)]
  -- `x` kills `V`
  have hxV : R_176.toEnd x V = 0 := by
    refine Finsupp.ext fun k => ?_
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have hexp : R_176.toEnd x V k = ∑ i : Fin (m + 1), v i * entry (R_176.toEnd x) k i := by
      rw [hV, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, entry_def]
    rw [hexp]
    by_cases hk : k < m + 1
    · have := congrFun hv ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [R_176.toEnd_mem x k i (by omega), mul_zero]
  refine ⟨⟨rankOne m V, rankOne_mem_R_176Sub hVsupp⟩, ?_, ?_⟩
  · intro hc
    exact hVne (rankOne_eq_zero_iff.mp (congrArg R_176.toEnd hc))
  · refine R_176.toEnd_injective ?_
    rw [map_mul, map_zero]
    change R_176.toEnd x * rankOne m V = 0
    rw [mul_rankOne, hxV]
    exact rankOne_eq_zero_iff.mpr rfl

end R_176

/-- `PROP_000083` (co-Hopfian) fails for `RING_000176` on the left: the shift `S` is left regular
but not a unit, since it lies in `J(T_ω(ℚ))`. -/
@[dart_ring_property]
theorem not_P_83_left_R_176 : ¬ P_83.left R_176 := by
  intro h
  -- the shift is left regular but not a unit
  have hreg : ∀ y : R_176, y * R_176.shift = 0 → y = 0 := by
    intro y hy
    refine R_176.toEnd_injective (LinearMap.ext fun w => Finsupp.ext fun k => ?_)
    have hz : R_176.toEnd y * R_176.shiftEnd = 0 := by
      have := congrArg R_176.toEnd hy
      rwa [map_mul, R_176.toEnd_shift, map_zero] at this
    refine apply_eq_zero_of_forall _ w k fun j _ => ?_
    have := congrArg (fun f : Module.End ℚ (ℕ →₀ ℚ) => f (Finsupp.single (j + 1) (1 : ℚ))) hz
    simp only [mul_apply_eq_comp, R_176.shiftEnd_single, one_smul, R_176.shiftCol,
      LinearMap.zero_apply] at this
    rw [entry_def, this]
    rfl
  have hunit := h R_176.shift hreg
  -- but the shift lies in the radical
  have := Ring.jacobson_lt_top R_176
  have hmem : R_176.shift ∈ Ring.jacobson R_176 := R_176.shift_mem_jacobson
  exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem hunit) this.ne

/-- `PROP_000083` (co-Hopfian) holds for `RING_000176` on the right: a left-regular element of
`T_ω(ℚ)ᵐᵒᵖ` has nowhere-vanishing diagonal, hence is a unit. -/
@[dart_ring_property]
theorem P_83_right_R_176 : P_83.right R_176 := by
  intro X hX
  obtain ⟨x, rfl⟩ : ∃ x : R_176, MulOpposite.op x = X := ⟨X.unop, rfl⟩
  have hx : ∀ y : R_176, x * y = 0 → y = 0 := by
    intro y hy
    have : MulOpposite.op y * MulOpposite.op x = 0 := by
      rw [← MulOpposite.op_mul, hy, MulOpposite.op_zero]
    have := hX _ this
    exact MulOpposite.op_injective (by rw [this, MulOpposite.op_zero])
  have hdiag : ∀ i, R_176.diagHom x i ≠ 0 := by
    intro i hi
    obtain ⟨y, hy0, hxy⟩ := R_176.exists_mul_eq_zero_of_diagHom_eq_zero hi
    exact hy0 (hx y hxy)
  exact (R_176.isUnit_of_diagHom_ne_zero hdiag).op

end

section

/-- `RING_000176 = T_ω(ℚ)` is **left quasi-duo** (`PROP_000096`): `J(T) = ker diagHom` (the strictly
upper triangular matrices) and `T ⧸ J ≅ ∏ ℚ` is commutative, so every commutator lies in `J`. -/
theorem commutator_mem_jacobson_R_176 (x y : R_176) : x * y - y * x ∈ Ring.jacobson R_176 := by
  rw [R_176.jacobson_eq, RingHom.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]

@[dart_ring_property]
theorem P_96_left_R_176 : P_96.left R_176 :=
  DartLean.P_96_of_commutator_mem_jacobson commutator_mem_jacobson_R_176

/-- `RING_000176` is **right quasi-duo**: the same commutator criterion on `R_176ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_96_right_R_176 : P_96.right R_176 := by
  refine DartLean.P_96_of_commutator_mem_jacobson (R := R_176ᵐᵒᵖ) fun x y => ?_
  obtain ⟨a, rfl⟩ : ∃ a : R_176, MulOpposite.op a = x := ⟨x.unop, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : R_176, MulOpposite.op b = y := ⟨y.unop, rfl⟩
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub]
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (commutator_mem_jacobson_R_176 b a)

end

section

open EndFinsupp

/-! ### `T_ω(ℚ)` has essential left socle

Every `x` supported on row `0` (i.e. `E₀₀ x = x`) generates a *minimal* left ideal: for any `a`,
`a E₀₀ = a₀₀ E₀₀` (column `0` of an upper triangular matrix lives in row `0`), so
`a x = a₀₀ x`, and `T x = ℚ x`.  Given a nonzero `B` in a left ideal `K`, pick an entry
`B_{ij} ≠ 0`; then `E_{0i} B` (row `i` of `B` moved to row `0`) is a nonzero element of `K` supported
on row `0`, so `T·E_{0i}B` is a minimal left ideal inside `K`. -/

/-- `a E₀₀ = a₀₀ E₀₀` in `T_ω(ℚ)`. -/
theorem R_176.mul_matrixUnit_zero_zero (a : R_176) :
    a * R_176.matrixUnit 0 0 = entry (R_176.toEnd a) 0 0 • R_176.matrixUnit 0 0 := by
  refine R_176.toEnd_injective ?_
  have hsm : R_176.toEnd (entry (R_176.toEnd a) 0 0 • R_176.matrixUnit 0 0) =
      entry (R_176.toEnd a) 0 0 • R_176.toEnd (R_176.matrixUnit 0 0) := rfl
  rw [hsm, map_mul, R_176.toEnd_matrixUnit le_rfl, MatrixUnits.mu, mul_rankOne]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, rankOne_apply, rankOne_apply, smul_comm]
  congr 1
  refine Finsupp.ext fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [entry_def]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' (Nat.pos_iff_ne_zero.mp hk).symm, smul_zero]
    exact (R_176.toEnd_mem a) k 0 hk

/-- A nonzero `x` with `E₀₀ x = x` generates a minimal left ideal. -/
theorem R_176.isAtom_span_of_row_zero {x : R_176} (hx : x ≠ 0)
    (hrow : R_176.matrixUnit 0 0 * x = x) : IsAtom (Ideal.span ({x} : Set R_176)) := by
  refine isAtom_span_singleton hx fun y hy hy0 => ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  set c := entry (R_176.toEnd a) 0 0
  have hax : a • x = c • x := by
    rw [smul_eq_mul, ← hrow, ← mul_assoc, R_176.mul_matrixUnit_zero_zero, smul_mul_assoc]
  have hc : c ≠ 0 := fun h0 => hy0 (by rw [hax, h0, zero_smul])
  rw [Ideal.mem_span_singleton']
  refine ⟨algebraMap ℚ R_176 c⁻¹, ?_⟩
  rw [hax, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- DART: `RING_000176` (`T_ω(ℚ)`) has **essential left socle**. -/
@[dart_ring_property]
theorem P_101_left_R_176 : P_101.left R_176 := by
  intro K hK
  obtain ⟨B, hBK, hB0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨j, hj⟩ : ∃ j : ℕ, R_176.toEnd B (Finsupp.single j (1 : ℚ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hB0 (R_176.toEnd_injective (LinearMap.ext fun v => Finsupp.ext fun i => ?_))
    rw [map_zero]
    refine apply_eq_zero_of_forall _ v i fun k _ => ?_
    rw [entry_def, hcon k, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hj
  set x : R_176 := R_176.matrixUnit 0 i * B
  have hxK : x ∈ K := K.smul_mem _ hBK
  have hx0 : x ≠ 0 := by
    intro h0
    have := congrArg (fun y : R_176 => R_176.toEnd y (Finsupp.single j (1 : ℚ)) 0) h0
    simp only [x, map_mul, mul_apply_eq_comp, R_176.toEnd_matrixUnit (Nat.zero_le i),
      MatrixUnits.mu, rankOne_apply, map_zero, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    exact hi this
  have hrow : R_176.matrixUnit 0 0 * x = x := by
    simp only [x, ← mul_assoc, R_176.matrixUnit_mul le_rfl (Nat.zero_le i), ite_true]
  have hat := R_176.isAtom_span_of_row_zero hx0 hrow
  intro hbot
  refine hat.1 (le_bot_iff.mp ?_)
  rw [← hbot]
  exact le_inf (le_socle_of_isAtom hat)
    ((Ideal.span_singleton_le_iff_mem _).mpr hxK)

end

section

open EndFinsupp

namespace R_176

namespace Mono

/-- The elements of `T_ω(ℚ)` supported in row `0` and in columns `≥ j`. -/
def rowCarrier (j : ℕ) : Set R_176 :=
  {x | (∀ i c : ℕ, i ≠ 0 → entry (toEnd x) i c = 0) ∧ ∀ i c : ℕ, c < j → entry (toEnd x) i c = 0}

theorem entry_toEnd_mul (z x : R_176) (i c : ℕ) :
    entry (toEnd (z * x)) i c = toEnd z (toEnd x (Finsupp.single c (1 : ℚ))) i := by
  rw [map_mul, entry_def, mul_apply_eq_comp]

theorem entry_toEnd_add (x y : R_176) (i c : ℕ) :
    entry (toEnd (x + y)) i c = entry (toEnd x) i c + entry (toEnd y) i c := by
  simp [entry_def]

theorem entry_toEnd_neg (x : R_176) (i c : ℕ) :
    entry (toEnd (-x)) i c = -entry (toEnd x) i c := by
  simp [entry_def]

/-- The ideal `I_{0,j}`. -/
noncomputable def rowIdeal (j : ℕ) : TwoSidedIdeal R_176 :=
  TwoSidedIdeal.mk' (rowCarrier j)
    ⟨fun i c _ => by simp [entry_def], fun i c _ => by simp [entry_def]⟩
    (fun {x y} hx hy => ⟨fun i c hi => by
        rw [entry_toEnd_add, hx.1 i c hi, hy.1 i c hi, add_zero],
      fun i c hc => by rw [entry_toEnd_add, hx.2 i c hc, hy.2 i c hc, add_zero]⟩)
    (fun {x} hx => ⟨fun i c hi => by rw [entry_toEnd_neg, hx.1 i c hi, neg_zero],
      fun i c hc => by rw [entry_toEnd_neg, hx.2 i c hc, neg_zero]⟩)
    (fun {z x} hx => ⟨fun i c hi => by
        rw [entry_toEnd_mul]
        refine apply_eq_zero_of_forall _ _ i fun k hk => ?_
        have hk0 : k = 0 := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hk (hx.1 k c hne)
        subst hk0
        exact z.property i 0 (Nat.pos_of_ne_zero hi),
      fun i c hc => by
        rw [entry_toEnd_mul]
        refine apply_eq_zero_of_forall _ _ i fun k hk => ?_
        exact absurd (hx.2 k c hc) (Finsupp.mem_support_iff.mp hk)⟩)
    (fun {x z} hx => ⟨fun i c hi => by
        rw [entry_toEnd_mul]
        refine apply_eq_zero_of_forall _ _ i fun k _ => hx.1 i k hi,
      fun i c hc => by
        rw [entry_toEnd_mul]
        refine apply_eq_zero_of_forall _ _ i fun k hk => ?_
        have hkc : k ≤ c := by
          by_contra hlt
          exact Finsupp.mem_support_iff.mp hk (z.property k c (not_le.mp hlt))
        exact hx.2 i k (lt_of_le_of_lt hkc hc)⟩)

theorem mem_rowIdeal {j : ℕ} {x : R_176} :
    x ∈ rowIdeal j ↔ (∀ i c : ℕ, i ≠ 0 → entry (toEnd x) i c = 0) ∧
      ∀ i c : ℕ, c < j → entry (toEnd x) i c = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem rowIdeal_ne_bot (j : ℕ) : rowIdeal j ≠ ⊥ := by
  intro h
  let E : R_176 :=
    ⟨rankOne j (Finsupp.single 0 (1 : ℚ)), rankOne_single_mem_R_176Sub' (Nat.zero_le j)⟩
  have hmem : E ∈ rowIdeal j := by
    rw [mem_rowIdeal]
    refine ⟨fun i c hi => ?_, fun i c hc => ?_⟩
    · by_cases hcj : c = j
      · subst hcj
        change entry (rankOne c (Finsupp.single 0 (1 : ℚ))) i c = 0
        rw [entry_rankOne_self]
        exact Finsupp.single_eq_of_ne hi
      · exact entry_rankOne_of_ne hcj i _
    · exact entry_rankOne_of_ne (Nat.ne_of_lt hc) i _
  rw [h, TwoSidedIdeal.mem_bot] at hmem
  have h0 : rankOne j (Finsupp.single 0 (1 : ℚ)) = 0 := congrArg toEnd hmem
  exact Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp h0)

end Mono

end R_176

/-- `RING_000176 = T_ω(ℚ)` is **not subdirectly irreducible** (`PROP_000178`): the nonzero ideals
`I_{0,j}` (matrices supported in row `0`, columns `≥ j`) have zero intersection. -/
@[dart_ring_property]
theorem not_P_178_R_176 : ¬ P_178 R_176 := by
  rintro ⟨M, hM, hmin⟩
  apply hM
  refine le_bot_iff.mp fun x hx => ?_
  rw [TwoSidedIdeal.mem_bot]
  have hcol : ∀ c : ℕ, R_176.toEnd x (Finsupp.single c (1 : ℚ)) = 0 := fun c =>
    Finsupp.ext fun i =>
      (R_176.Mono.mem_rowIdeal.mp (hmin _ (R_176.Mono.rowIdeal_ne_bot (c + 1)) hx)).2 i c
        (Nat.lt_succ_self c)
  apply R_176.toEnd_injective
  rw [map_zero]
  exact LinearMap.ext fun v => by
    simpa using apply_eq_zero_of_forall_column (R_176.toEnd x) v fun c _ => hcol c

end

end DartLean
