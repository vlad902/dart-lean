module

public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

/-! # `ω × ω` matrices: entries, rank-one maps, and the two subset facts they give

`Module.End K (ι →₀ K)` is the ring of **column-finite** `ι × ι` matrices over `K`: an
endomorphism `f` is determined by the columns `f (single j 1)`, each of which is a finitely
supported vector, and there is no constraint tying the columns together.  (For `ι = ℕ`, `K = ℚ`
this is DART's `RING_000015`; see `DartLean/Slop/Rings/R_15/Def.lean`.)

Several DART rings are subrings of this one cut out by a condition on the *matrix entries*
(`RING_000173` = `ℚ + FM_ω(ℚ)`, `RING_000174` = `RCFM_ω(ℚ)`, `RING_000176` = `T_ω(ℚ)`).  This file
collects what they share:

* `EndFinsupp.entry f i j` — the `(i, j)` entry, and `EndFinsupp.apply_eq_zero_of_forall`, the
  fact that `f v i` only sees the columns of `f` indexed by `v.support`.
* `EndFinsupp.rankOne i w` — the rank-one map `v ↦ v i • w`, i.e. the matrix with `w` in column
  `i` and zeros elsewhere.
* Two subset facts for any subring `S` of `End K (ι →₀ K)` that contains enough rank-one maps:
  its **Jacobson radical is zero** (`jacobson_eq_bot_of_rankOne`, the usual density/primitivity
  argument, run through quasi-regularity so that no simple-module machinery is needed) and it is
  **left / right nonsingular** (`isLeftNonsingular_of_rankOne`,
  `isLeftNonsingular_mop_of_rankOne`).

Everything is phrased through an injective ring hom `φ : S →+* Module.End K (ι →₀ K)` rather than
through a `Subring`/`Subalgebra` coercion, so that it applies verbatim to a ring *defined* as a
subalgebra's coercion to a type.
-/

namespace EndFinsupp

/-! ### Entries -/

section Semiring

variable {K ι : Type*} [Semiring K]

/-- The `(i, j)` entry of the (column-finite) matrix of `f`: the `i`-th coordinate of the image of
the `j`-th basis vector. -/
noncomputable def entry (f : Module.End K (ι →₀ K)) (i j : ι) : K := f (Finsupp.single j 1) i

theorem entry_def (f : Module.End K (ι →₀ K)) (i j : ι) :
    entry f i j = f (Finsupp.single j 1) i := rfl

/-- **Reading a coordinate of `f v` only involves the columns of `f` in the support of `v`.**

If every entry of row `i` at a column in `v.support` vanishes then `f v i = 0`: the functional
`v ↦ (f v) i` kills the basis vectors `single j 1` for `j ∈ v.support`, hence their span, which
contains `v`.  (No finiteness assumption on row `i` itself is needed, and no sum manipulation:
the whole point is that `v` lives in a finitely generated coordinate subspace.) -/
theorem apply_eq_zero_of_forall (f : Module.End K (ι →₀ K)) (v : ι →₀ K) (i : ι)
    (h : ∀ j ∈ v.support, entry f i j = 0) : f v i = 0 := by
  have hv : v ∈ Finsupp.supported K K (↑v.support : Set ι) := by
    simp [Finsupp.mem_supported]
  rw [Finsupp.supported_eq_span_single] at hv
  have hker : Submodule.span K ((fun j => Finsupp.single j (1 : K)) '' (↑v.support : Set ι))
      ≤ LinearMap.ker (FunLike.evalLinearMap K (ι →₀ K) i ∘ₗ f) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (h j hj)
  exact LinearMap.mem_ker.mp (hker hv)

/-- The vector form of `apply_eq_zero_of_forall`: if `f` kills every basis vector in the support
of `v` then it kills `v`. -/
theorem apply_eq_zero_of_forall_column (f : Module.End K (ι →₀ K)) (v : ι →₀ K)
    (h : ∀ j ∈ v.support, f (Finsupp.single j (1 : K)) = 0) : f v = 0 := by
  have hv : v ∈ Finsupp.supported K K (↑v.support : Set ι) := by
    simp [Finsupp.mem_supported]
  rw [Finsupp.supported_eq_span_single] at hv
  have hker : Submodule.span K ((fun j => Finsupp.single j (1 : K)) '' (↑v.support : Set ι))
      ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (h j hj)
  exact LinearMap.mem_ker.mp (hker hv)

/-! ### Rank-one maps -/

/-- The rank-one endomorphism `v ↦ v i • w`: as a matrix, `w` sitting in column `i`, all other
columns zero. -/
noncomputable def rankOne (i : ι) (w : ι →₀ K) : Module.End K (ι →₀ K) :=
  (FunLike.evalLinearMap K (ι →₀ K) i).smulRight w

@[simp] theorem rankOne_apply (i : ι) (w v : ι →₀ K) : rankOne i w v = v i • w := rfl

@[simp] theorem rankOne_single_self (i : ι) (w : ι →₀ K) :
    rankOne i w (Finsupp.single i (1 : K)) = w := by
  rw [rankOne_apply, Finsupp.single_eq_same, one_smul]

theorem rankOne_single_of_ne {i j : ι} (h : j ≠ i) (w : ι →₀ K) :
    rankOne i w (Finsupp.single j (1 : K)) = 0 := by
  rw [rankOne_apply, Finsupp.single_eq_of_ne' h, zero_smul]

theorem entry_rankOne_self (i k : ι) (w : ι →₀ K) : entry (rankOne i w) k i = w k := by
  rw [entry_def, rankOne_single_self]

theorem entry_rankOne_of_ne {i j : ι} (h : j ≠ i) (k : ι) (w : ι →₀ K) :
    entry (rankOne i w) k j = 0 := by
  rw [entry_def, rankOne_single_of_ne h, FunLike.coe_zero, Pi.zero_apply]

theorem rankOne_eq_zero_iff {i : ι} {w : ι →₀ K} : rankOne i w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [rankOne, h]⟩
  have := congrArg (fun f : Module.End K (ι →₀ K) => f (Finsupp.single i (1 : K))) h
  simpa using this

theorem rankOne_mul (i j : ι) (w u : ι →₀ K) :
    rankOne i w * rankOne j u = rankOne j (u i • w) := by
  ext v
  simp

/-- Composing a rank-one map with anything on the left just moves the column: `f ∘ (w ⊗ e_i*)`
is `(f w) ⊗ e_i*`. -/
theorem mul_rankOne (f : Module.End K (ι →₀ K)) (i : ι) (w : ι →₀ K) :
    f * rankOne i w = rankOne i (f w) := by
  ext v
  simp

end Semiring

/-! ### Semiprimitivity and nonsingularity from rank-one maps -/

section Abstract

variable {S : Type*} [Ring S]

/-- A ring is left nonsingular as soon as every nonzero `x` admits a nonzero `p` with
`l(x) ⊓ Sp = 0`. -/
theorem isLeftNonsingular_of_exists
    (h : ∀ x : S, x ≠ 0 → ∃ p : S, p ≠ 0 ∧ ∀ y : S, y * p * x = 0 → y * p = 0) :
    IsLeftNonsingular S := by
  intro x hx
  by_contra hx0
  obtain ⟨p, hp, hkey⟩ := h x hx0
  have hne : Ideal.span {p} ≠ ⊥ := fun hbot => hp (by
    have : p ∈ (⊥ : Ideal S) := hbot ▸ Ideal.subset_span (Set.mem_singleton p)
    simpa using this)
  apply hx (Ideal.span {p}) hne
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hz2
  rw [smul_eq_mul] at hz1 ⊢
  exact (Submodule.mem_bot _).mpr (hkey y (mem_leftAnnihilator_singleton.mp hz1))

/-- The right-handed mirror: `Sᵐᵒᵖ` is left nonsingular (i.e. `S` is right nonsingular) as soon as
every nonzero `x` admits a nonzero `p` with `r(x) ⊓ pS = 0`. -/
theorem isLeftNonsingular_mop_of_exists
    (h : ∀ x : S, x ≠ 0 → ∃ p : S, p ≠ 0 ∧ ∀ y : S, x * (p * y) = 0 → p * y = 0) :
    IsLeftNonsingular Sᵐᵒᵖ := by
  refine isLeftNonsingular_of_exists fun x hx => ?_
  obtain ⟨p, hp, hkey⟩ := h x.unop (fun h0 => hx (by
    rw [← MulOpposite.op_unop x, h0, MulOpposite.op_zero]))
  refine ⟨MulOpposite.op p, fun h0 => hp (by simpa using congrArg MulOpposite.unop h0),
    fun y hy => ?_⟩
  have hy' : x.unop * (p * y.unop) = 0 := by
    have := congrArg MulOpposite.unop hy
    simpa [mul_assoc] using this
  have := hkey y.unop hy'
  have hgoal : (y * MulOpposite.op p).unop = 0 := by simpa using this
  simpa using congrArg MulOpposite.op hgoal

end Abstract

section DivisionRing

variable {K ι : Type*} [DivisionRing K] {S : Type*} [Ring S]
  (φ : S →+* Module.End K (ι →₀ K))

include φ

/-- **A subring of `End K (ι →₀ K)` containing every rank-one map is semiprimitive.**

This is the standard fact that a (left) primitive ring has zero Jacobson radical, specialised so
that the proof is a single application of quasi-regularity: if `x` is in the radical and `φ x ≠ 0`,
pick `v` with `φ x v ≠ 0` and a rank-one `φ y` carrying `φ x v` back to `v`; then `1 - y * x` is a
unit killing `v`, so `v = 0` — a contradiction. -/
theorem jacobson_eq_bot_of_rankOne (hφ : Function.Injective φ)
    (hrank : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) :
    Ring.jacobson S = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot _).mpr (hφ ?_)
  rw [map_zero]
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v : ι →₀ K, φ x v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (LinearMap.ext hcon)
  obtain ⟨i, hi⟩ : ∃ i, (φ x v) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (Finsupp.ext hcon)
  obtain ⟨y, hy⟩ := hrank i (((φ x v) i)⁻¹ • v)
  have hyx : φ (y * x) v = v := by
    rw [map_mul, mul_apply_eq_comp, hy, rankOne_apply, smul_smul,
      mul_inv_cancel₀ hi, one_smul]
  obtain ⟨u, hu⟩ : IsUnit (1 - y * x) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_left _ y hx)
  have hinv : ((u⁻¹ : Sˣ) : S) * (1 - y * x) = 1 := by rw [← hu, u.inv_mul]
  have hv0 : v = 0 := by
    have h1 : φ (((u⁻¹ : Sˣ) : S) * (1 - y * x)) v = v := by
      rw [hinv, map_one, one_apply_eq_self]
    rw [map_mul, mul_apply_eq_comp, map_sub, map_one, LinearMap.sub_apply, hyx,
      one_apply_eq_self, sub_self, map_zero] at h1
    exact h1.symm
  exact hv (by rw [hv0, map_zero])

/-- **Left nonsingularity from rank-one maps.**  If for every index `i` the subring contains some
nonzero rank-one map `rankOne i w`, then it is left nonsingular: given `x ≠ 0`, pick `v` and `i`
with `(x v) i ≠ 0`; the left ideal generated by `p = rankOne i w` meets `l(x)` only in `0`, because
`y * p * x = 0` forces `φ y w = 0`, i.e. `y * p = 0`. -/
theorem isLeftNonsingular_of_rankOne (hφ : Function.Injective φ)
    (hrank : ∀ i : ι, ∃ w : ι →₀ K, w ≠ 0 ∧ rankOne i w ∈ Set.range φ) :
    IsLeftNonsingular S := by
  refine isLeftNonsingular_of_exists fun x hx => ?_
  have hx' : φ x ≠ 0 := fun h => hx (hφ (by rw [h, map_zero]))
  obtain ⟨v, hv⟩ : ∃ v : ι →₀ K, φ x v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx' (LinearMap.ext hcon)
  obtain ⟨i, hi⟩ : ∃ i, (φ x v) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (Finsupp.ext hcon)
  obtain ⟨w, hw, p, hp⟩ := hrank i
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hp
    exact hw (rankOne_eq_zero_iff.mp hp.symm)
  refine ⟨p, hp0, fun y hy => ?_⟩
  have hyw : φ y w = 0 := by
    have h1 : φ (y * p * x) v = 0 := by rw [hy, map_zero, LinearMap.zero_apply]
    rw [map_mul, map_mul, hp, mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply,
      map_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hi
  refine hφ ?_
  rw [map_zero, map_mul, hp]
  refine LinearMap.ext fun u => ?_
  rw [mul_apply_eq_comp, rankOne_apply, map_smul, hyw, smul_zero, LinearMap.zero_apply]

/-- **Right nonsingularity from rank-one maps.**  If every vector `w` occurs as the nonzero column
of some rank-one map of the subring, then `Sᵐᵒᵖ` is left nonsingular — i.e. `S` is right
nonsingular.  Given `x ≠ 0`, pick `v` with `x v ≠ 0` and take `p = rankOne i v`; then
`x * (p * y) = 0` forces the `i`-th coordinate of every `y u` to vanish, i.e. `p * y = 0`. -/
theorem isLeftNonsingular_mop_of_rankOne (hφ : Function.Injective φ)
    (hrank : ∀ w : ι →₀ K, ∃ i : ι, rankOne i w ∈ Set.range φ) :
    IsLeftNonsingular Sᵐᵒᵖ := by
  refine isLeftNonsingular_mop_of_exists fun x hx => ?_
  have hx' : φ x ≠ 0 := fun h => hx (hφ (by rw [h, map_zero]))
  obtain ⟨v, hv⟩ : ∃ v : ι →₀ K, φ x v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx' (LinearMap.ext hcon)
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  obtain ⟨i, p, hp⟩ := hrank v
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hp
    exact hv0 (rankOne_eq_zero_iff.mp hp.symm)
  refine ⟨p, hp0, fun y hy => ?_⟩
  refine hφ ?_
  rw [map_zero, map_mul, hp]
  refine LinearMap.ext fun u => ?_
  have h1 : φ (x * (p * y)) u = 0 := by rw [hy, map_zero, LinearMap.zero_apply]
  rw [map_mul, map_mul, hp, mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply,
    map_smul] at h1
  have h2 : (φ y u) i = 0 := (smul_eq_zero.mp h1).resolve_right hv
  rw [mul_apply_eq_comp, rankOne_apply, h2, zero_smul, LinearMap.zero_apply]

end DivisionRing

end EndFinsupp

end DartLean
