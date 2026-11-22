module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Rings.R_190.MatrixNil
public import DartLean.Slop.Rings.R_190.Subsets
public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.Rings.R_191.P_45
public import DartLean.Slop.Rings.R_191.ZModel
public import DartLean.Slop.Rings.R_190.P_95

@[expose] public section

/-! # `R_191`: ring-property facts

Proofs of `P_m` facts about `R_191` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

variable {prm : R_191.Param}

/-- **`PROP_000022` (nil Jacobson radical) holds for `RING_000191 = M₂(R_190)`.**

`J(M₂(R)) = M₂(J(R))` (`ring_jacobson_matrix`), `J(R_190) = ker augQ_190`
(`R_190_jacobson_eq`), and a square matrix over `ker augQ_190` is nilpotent
(`isNilpotent_matrix_of_augQ_eq_zero_190`) because Rowen's kernel is *locally* nilpotent, not
merely nil. -/
@[dart_ring_property]
theorem P_22_R_191 (prm : R_191.Param) : P_22 (R_191 prm) := by
  intro x hx
  have hx' : x ∈ (Ring.jacobson (R_190 prm)).matrix (Fin 2) := by
    rw [← ring_jacobson_matrix]
    exact hx
  rw [Ideal.mem_matrix] at hx'
  refine isNilpotent_matrix_of_augQ_eq_zero_190 x fun i j => ?_
  have h := hx' i j
  rw [R_190_jacobson_eq, RingHom.mem_ker] at h
  exact h

end

section

variable {prm : R_191.Param}

/-- **`PROP_000025` (semiperfect) holds for `RING_000191 = M₂(R_190)`.**

`R_190` is local (`P_23_R_190`, from Rowen's nil augmentation kernel), a local ring is semiperfect
(`T_96`), and semiperfectness passes to matrix rings (`MP_2_P_25`). -/
@[dart_ring_property]
theorem P_25_R_191 (prm : R_191.Param) : P_25 (R_191 prm) :=
  MP_2_P_25 (R := (R_190 prm)) 2 (by norm_num) (T_96 (P_23_R_190 prm))

end

section

variable {prm : R_191.Param}

/-- **`RING_000191` is not NI** (`PROP_000033`): `E₀₁` and `E₁₀` are nilpotent while their sum is
the swap involution. -/
@[dart_ring_property]
theorem not_P_33_R_191 (prm : R_191.Param) : ¬ P_33 (R_191 prm) :=
  RadicalShape.not_P_33_matrix_two (S := (R_190 prm))

end

section

variable {prm : R_191.Param}

/-! ### `PROP_000046` (π-regular) is **false** for `RING_000191 = M₂(R_190)`

DaRT records no value for this cell (only strong π-regularity, `PROP_000045`, is recorded false),
yet its `METAPROP_000001/000002` refutations for `PROP_000046` cite this ring.  The fact is true
anyway, by the same Cedó–Rowen witness `r = !![x, a; b, 0]` used for `not_P_45_R_191`:

`r ^ (m+1) = !![X, A; B, 0]` with `X` a unit and `A`, `B` of trivial augmentation.  If
`r ^ (m+1) · N · r ^ (m+1) = r ^ (m+1)`, the bottom row gives `B N₀₀ X + B N₀₁ B = B` and
`B N₀₀ A = 0`; multiplying the first on the right by `X⁻¹ A` yields `(1 - B N₀₁)(B X⁻¹ A) = 0`,
and `B N₀₁` is nilpotent (trivial augmentation), so `B X⁻¹ A = 0`, contradicting Cedó–Rowen's
Lemma 3 (`key_nonzero_190`).  (Equivalently: `r ^ (m+1)` is equivalent to `diag(X, -B X⁻¹ A)`, and
a nonzero element of the radical of a local ring is never von Neumann regular.) -/

@[dart_ring_property]
theorem not_P_46_R_191 (prm : R_191.Param) : ¬ P_46 (R_191 prm) := by
  intro h
  obtain ⟨N, n, hn, hN⟩ := h (r_191 prm)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply key_nonzero_190 prm m
  have hXX : Xfun_190 prm m * Ring.inverse (Xfun_190 prm m) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_Xfun_190 prm m)
  have hp := r_191_pow_succ prm m
  generalize r_191 prm ^ (m + 1) = T at hN hp
  have hN' : (T : Matrix (Fin 2) (Fin 2) (R_190 prm)) * (N : Matrix (Fin 2) (Fin 2) (R_190 prm)) *
      (T : Matrix (Fin 2) (Fin 2) (R_190 prm)) = (T : Matrix (Fin 2) (Fin 2) (R_190 prm)) := hN
  have hp' : (T : Matrix (Fin 2) (Fin 2) (R_190 prm)) =
      !![Xfun_190 prm m, x_190 prm ^ m * a_R190 prm; b_R190 prm * x_190 prm ^ m, 0] := hp
  rw [hp', Matrix.eta_fin_two (N : Matrix (Fin 2) (Fin 2) (R_190 prm)), Matrix.mul_fin_two,
    Matrix.mul_fin_two] at hN'
  replace hN := hN'
  have e10 := congrFun (congrFun hN 1) 0
  have e11 := congrFun (congrFun hN 1) 1
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, zero_mul, add_zero] at e10 e11
  set X := Xfun_190 prm m with hX
  set A := x_190 prm ^ m * a_R190 prm with hA
  set B := b_R190 prm * x_190 prm ^ m with hB
  set Xi := Ring.inverse X with hXi
  -- e10 : B * N 0 0 * X + B * N 0 1 * B = B
  -- e11 : B * N 0 0 * A = 0
  have key : B * Xi * A = B * N 0 0 * (X * Xi) * A + B * N 0 1 * (B * Xi * A) := by
    conv_lhs => rw [← e10]
    noncomm_ring
  rw [hXX, mul_one, e11, zero_add] at key
  have h1 : (1 - B * N 0 1) * (B * Xi * A) = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  have hnil : IsNilpotent (B * N 0 1) := by
    apply isNilpotent_of_augQ_eq_zero_190
    rw [map_mul, hB, map_mul, augQ_190_b, zero_mul, zero_mul]
  exact (hnil.isUnit_one_sub.mul_right_eq_zero).mp h1

end

section

variable {prm : R_191.Param}

/-! ### `PROP_000088` (ACC on principal left ideals) holds for `RING_000191 = M₂(R_190)`

The proof has three layers, one file each:

* `RowSpace.lean` — principal left ideals of `M₂(S)` are row spaces, so a strict chain gives a
  strict chain of 2-generated submodules of `S²`; the letter-length valuation and the
  `ℚ(X)`-span of the leading parts stabilize, and what is left is a tower `S g + S hₙ` which the
  closedness of `S g` (`Closure191`) rules out.
* `ClosureQ.lean` — the Closure Theorem on the `β`-word model: the first-big-letter split and a
  Nakayama argument on a finite-dimensional space.
* `ZModel.lean` — `S v = ℚ(X) v + ℚ(X) ⊗ L` for an `L` of the shape the Closure Theorem handles,
  plus the `ℚ(X)`-line lemma; this proves `Closure191`.

Nothing depends on the choice of the basis `S_190` beyond its containing the powers of `X`. -/

/-- **`RING_000191` has ACC on principal left ideals.** -/
@[dart_ring_property]
theorem P_88_left_R_191 (prm : R_191.Param) : P_88.left (R_191 prm) :=
  P_88_left_R_191_of_closure (closure191 prm)

end

section

variable {prm : R_191.Param}

namespace R_191

/-- `t = ab · E₀₀`. -/
noncomputable def tM (prm : R_190.Param) : (R_191 prm) := !![a_R190 prm * b_R190 prm, 0; 0, 0]

/-- `u = a · E₀₀`. -/
noncomputable def uM (prm : R_190.Param) : (R_191 prm) := !![a_R190 prm, 0; 0, 0]

theorem mul_tM_apply (Y : (R_191 prm)) (i j : Fin 2) :
    (Y * tM prm) i j = if j = 0 then Y i 0 * (a_R190 prm * b_R190 prm) else 0 := by
  rw [show Y * tM prm = (show Matrix (Fin 2) (Fin 2) (R_190 prm) from Y) * !![a_R190 prm * b_R190 prm, 0; 0, 0]
    from rfl]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_uM_apply (Y : (R_191 prm)) (i j : Fin 2) :
    (Y * uM prm) i j = if j = 0 then Y i 0 * a_R190 prm else 0 := by
  rw [show Y * uM prm = (show Matrix (Fin 2) (Fin 2) (R_190 prm) from Y) * !![a_R190 prm, 0; 0, 0] from rfl]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem wd {Y Y' : (R_191 prm)} (h : Y * tM prm = Y' * tM prm) : Y * uM prm = Y' * uM prm := by
  refine Matrix.ext fun i j => ?_
  rw [mul_uM_apply, mul_uM_apply]
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    have := congrFun (congrFun h i) 0
    rw [mul_tM_apply, mul_tM_apply] at this
    simp only [ite_true] at this
    have h0 : (Y i 0 - Y' i 0) * (a_R190 prm * b_R190 prm) = 0 := by rw [sub_mul, this, sub_self]
    have h1 := R_190.mul_a_eq_zero_of_mul_ab h0
    rwa [sub_mul, sub_eq_zero] at h1
  · simp [hj]

end R_191

open R_191 in
/-- **`PROP_000095` (principally injective) fails on the left for `RING_000191`** (`M₂(R_190)`):
`Y·t ↦ Y·u` with `t = ab·E₀₀`, `u = a·E₀₀` is well defined since `l(ab) = l(a)` in `R_190`; an
extension is right multiplication by some `C`, giving `a = ab·C₀₀`, impossible by letter length. -/
@[dart_ring_property]
theorem not_P_95_left_R_191 (prm : R_191.Param) : ¬ P_95.left (R_191 prm) := by
  classical
  intro hP
  have hspan : ∀ x ∈ Ideal.span {tM prm}, ∃ y : (R_191 prm), y * tM prm = x :=
    fun x hx => Ideal.mem_span_singleton'.mp hx
  let f : (Ideal.span {tM prm} : Ideal (R_191 prm)) →ₗ[(R_191 prm)] (R_191 prm) :=
    { toFun := fun x => (hspan x.val x.property).choose * uM prm
      map_add' := fun x z => by
        change (hspan (x + z).val (x + z).property).choose * uM prm
          = (hspan x.val x.property).choose * uM prm + (hspan z.val z.property).choose * uM prm
        rw [← add_mul]
        apply wd
        rw [add_mul, (hspan (x + z).val (x + z).property).choose_spec, (hspan x.val x.property).choose_spec,
          (hspan z.val z.property).choose_spec]
        rfl
      map_smul' := fun r x => by
        change (hspan (r • x).val (r • x).property).choose * uM prm
          = r * ((hspan x.val x.property).choose * uM prm)
        rw [← mul_assoc]
        apply wd
        rw [mul_assoc, (hspan (r • x).val (r • x).property).choose_spec, (hspan x.val x.property).choose_spec]
        rfl }
  obtain ⟨g, hg⟩ := hP (tM prm) f
  have h1 := hg (tM prm) (Ideal.mem_span_singleton_self (tM prm))
  have hfab : f ⟨tM prm, Ideal.mem_span_singleton_self (tM prm)⟩ = uM prm := by
    change (hspan (tM prm) (Ideal.mem_span_singleton_self (tM prm))).choose * uM prm = uM prm
    have := wd (Y := (hspan (tM prm) (Ideal.mem_span_singleton_self (tM prm))).choose) (Y' := 1)
      (by rw [(hspan (tM prm) (Ideal.mem_span_singleton_self (tM prm))).choose_spec, one_mul])
    rwa [one_mul] at this
  rw [hfab] at h1
  have h2 : g (tM prm) = tM prm * g 1 := by
    rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
  rw [h2] at h1
  have h3 := congrFun (congrFun h1 0) 0
  have h4 : (tM prm * g 1) 0 0 = a_R190 prm * b_R190 prm * (g 1) 0 0 := by
    rw [show tM prm * g 1 = !![a_R190 prm * b_R190 prm, 0; 0, 0] * (show Matrix (Fin 2) (Fin 2) (R_190 prm) from g 1)
      from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h5 : uM prm 0 0 = a_R190 prm := by simp [uM]
  rw [h4, h5, mul_assoc] at h3
  have hbc : b_R190 prm * (g 1) 0 0 ∈ F190 prm 1 :=
    mul_mem_F190_succ (by simp [b_R190]) (by rw [F190_zero]; trivial)
  have hmem : a_R190 prm * (b_R190 prm * (g 1) 0 0) ∈ F190 prm 2 :=
    mul_mem_F190_succ (by simp [a_R190]) hbc
  rw [h3, mem_F190, evL_190_a, mem_DegSub190] at hmem
  have := hmem (some (true, nilGL190, false, one_S190 prm)) (by simp)
  simp [deg190, nilGL190] at this

end

end DartLean
