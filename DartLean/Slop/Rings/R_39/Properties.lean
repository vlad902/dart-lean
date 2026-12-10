module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.Slop.Rings.R_39.Basic
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_144.Meta
public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Rings.R_39.OpIsoR78
public import DartLean.Slop.Rings.R_78.P_79
public import DartLean.Slop.Rings.R_78.P_80
public import DartLean.Slop.Rings.R_39.P_71

@[expose] public section

/-! # `R_39`: ring-property facts

Proofs of `P_m` facts about `R_39` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

section

namespace DartLean

variable {prm : R_39.Param}

/-! ### More entry calculus for `RING_000039`

Additive bookkeeping for `R_39.mk`, and the fact that `I` acts as `0` on the off-diagonal. -/

namespace R_39

theorem res_eq_zero {s : S_39} (hs : s ∈ (I_39 prm)) : res prm s = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hs

theorem entry_add (x y : (R_39 prm)) : (x + y).entry = x.entry + y.entry := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk x
  obtain ⟨a', b', n', rfl⟩ := exists_mk y
  rw [DartLean.R_39.mk_add_mk, entry_mk, entry_mk, entry_mk]

theorem fst_add (x y : (R_39 prm)) : (x + y).fst = x.fst + y.fst := TrivSqZeroExt.fst_add x y

theorem mk_eq_zero_iff {a n : (A_39 prm)} {b : S_39} : mk a b n = 0 ↔ a = 0 ∧ b = 0 ∧ n = 0 := by
  rw [← mk_zero, mk_eq_mk_iff]

/-- The coordinate idempotent `eᵢ ∈ S = ∏F₂`. -/
noncomputable def ei (i : ℕ) : S_39 := Pi.single i 1

theorem ei_mem (i : ℕ) : ei i ∈ (I_39 prm) := by
  rw [mem_I_39]
  have hkey : ({i}ᶜ : Set ℕ) ∈ (U_39 prm) :=
    Ultrafilter.compl_mem_iff_notMem.mpr (U_39_singleton_notMem i)
  refine Filter.mem_of_superset hkey fun j hj => ?_
  simp [ei, Pi.single_apply, show j ≠ i from hj]

theorem mul_ei (s : S_39) (i : ℕ) : s * ei i = Pi.single i (s i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [ei]
  · simp [ei, h]

theorem ei_mul (s : S_39) (i : ℕ) : ei i * s = Pi.single i (s i) := by
  rw [mul_comm, mul_ei]

end R_39

end DartLean

end

namespace DartLean

section

variable {prm : R_39.Param}

/-- **`RING_000039` has nilpotent radical (`PROP_000021`).**  DART's reason: *"the radical
`[[0,R],[0,0]]` has square zero"*.  Both corners `A = S/I` and `S = ∏_ℕ 𝔽₂` are Boolean, hence
semiprimitive, so the radical of the triangular ring is exactly its square-zero off-diagonal
ideal. -/
@[dart_ring_property]
theorem P_21_R_39 (prm : R_39.Param) : P_21 (R_39 prm) := R_39_isNilpotent_jacobson

end

section

variable {prm : R_39.Param}

/-- **`RING_000039` is 2-primal (`PROP_000034`).**  DART's reason: *"the set of nilpotent elements
is the prime radical, which is the set of strictly upper triangular matrices"*.  Both corners are
commutative, so `Triangular.P_34` applies. -/
@[dart_ring_property]
theorem P_34_R_39 (prm : R_39.Param) : P_34 (R_39 prm) :=
  Triangular.P_34 (A := (A_39 prm)) (B := S_39) (N := (R_39N prm)) mul_comm mul_comm

end

section

variable {prm : R_39.Param}

/-! ### `RING_000039` is not directly irreducible (`PROP_000038`)

DART records `PROP_000038` false (reason `LOG_000149`, itself resting on derived cells).  The value
is right: for any idempotent `b ∈ S = ∏_ℕ 𝔽₂`, the diagonal matrix `[[b̄, 0], [0, b]]` (with
`b̄ = b mod I`) is a central idempotent of `T = [[S/I, S/I], [0, S]]` — both corners are
commutative and `S` acts on the off-diagonal `S/I` through `S → S/I`.  Taking `b` the first
coordinate idempotent gives one that is neither `0` nor `1`. -/

/-- The central idempotent `[[b̄, 0], [0, b]]`, `b = (1, 0, 0, …)`. -/
noncomputable def e_39 (prm : R_39.Param) : (R_39 prm) := R_39.mk (R_39.res prm (Pi.single 0 1)) (Pi.single 0 1) 0

theorem e_39_isIdempotentElem : IsIdempotentElem (e_39 prm) := by
  unfold IsIdempotentElem e_39
  rw [R_39.mk_mul_mk, ← map_mul, S_39_boolean]
  simp

theorem e_39_central (y : (R_39 prm)) : (e_39 prm) * y = y * (e_39 prm) := by
  obtain ⟨a, b, n, rfl⟩ := R_39.exists_mk y
  unfold e_39
  rw [R_39.mk_mul_mk, R_39.mk_mul_mk, R_39.mk_eq_mk_iff]
  refine ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  simp

@[dart_ring_property]
theorem not_P_38_R_39 (prm : R_39.Param) : ¬ P_38 (R_39 prm) := by
  intro h
  have hb0 : (Pi.single 0 1 : S_39) ≠ 0 := fun hc ↦ by
    simpa using congrFun hc 0
  have hb1 : (Pi.single 0 1 : S_39) ≠ 1 := fun hc ↦ by
    simpa using congrFun hc 1
  rcases h (e_39 prm) e_39_isIdempotentElem e_39_central with h0 | h1
  · rw [e_39, ← R_39.mk_zero, R_39.mk_eq_mk_iff] at h0
    exact hb0 h0.2.1
  · rw [e_39, ← R_39.mk_one, R_39.mk_eq_mk_iff] at h1
    exact hb1 h1.2.1

end

section

variable {prm : R_39.Param}

/-- **`RING_000039` is a PI ring (`PROP_000051`).**  DART's reason is the Boolean identity
`X⁴ - X²`; the (weaker, and uniform for all triangular rings with commutative corners) identity
`(xy - yx)²` already does the job — `Triangular.P_51`. -/
@[dart_ring_property]
theorem P_51_R_39 (prm : R_39.Param) : P_51 (R_39 prm) :=
  Triangular.P_51 (A := (A_39 prm)) (B := S_39) (N := (R_39N prm)) mul_comm mul_comm

end

section

variable {prm : R_39.Param}

/-- **`RING_000039` is right finitely pseudo-Frobenius** (`PROP_000079`, right side) — Faith–Page,
*FPF Ring Theory*, Example 5.2 (Page's ring).

`R_39ᵐᵒᵖ ≅ R_78` by transposition (`R_39.opEquivR78`), and `R_78` is left FPF
(`P_79_left_R_78`). -/
@[dart_ring_property]
theorem P_79_right_R_39 (prm : R_39.Param) : P_79.right (R_39 prm) :=
  P_79.well_defined (R_39.opEquivR78 (prm := prm)).symm (R_78.FPF.P_79_left_R_78 prm)

end

section

variable {prm : R_39.Param}

/-- **`RING_000039` is right self-injective** (`PROP_000080`, right side).

`R_39ᵐᵒᵖ ≅ R_78` by transposition (`R_39.opEquivR78`), and Page's ring `R_78` is left
self-injective (`P_80_left_R_78`). -/
@[dart_ring_property]
theorem P_80_right_R_39 (prm : R_39.Param) : P_80.right (R_39 prm) :=
  P_80.well_defined R_39.opEquivR78.symm (P_80_left_R_78 prm)

end

section

variable {prm : R_39.Param}

/-! ### `RING_000039` has essential socle on both sides (`PROP_000101`)

Every nonzero one-sided ideal of `T = [[S/I, S/I], [0, S]]` contains a nonzero element `y` whose
principal one-sided ideal has just two elements (`{0, y}`), hence is minimal.  For
`x = [[a, n], [0, b]] ≠ 0`:

* **left**: `E₁₁ x = [[a, n], [0, 0]]` if `(a, n) ≠ 0`, else `[[0,0],[0,eᵢ]] x = [[0,0],[0,eᵢ]]` for a
  coordinate `i` with `bᵢ = 1` (the coordinate idempotent `eᵢ` lies in `I`, so it kills the
  off-diagonal);
* **right**: `x E₁₂ = [[0, a], [0, 0]]` if `a ≠ 0`, else `x [[0,0],[0,eᵢ]] = [[0,0],[0,eᵢ]]` if
  `b ≠ 0`, else `x = [[0, n], [0, 0]]` itself. -/

namespace R_39

open R_39

theorem a_eq_one {a : (A_39 prm)} (h : a ≠ 0) : a = 1 := (A_39_eq_zero_or_one a).resolve_left h

theorem exists_coord {b : S_39} (hb : b ≠ 0) : ∃ i, b i = 1 := by
  by_contra h
  push Not at h
  exact hb (funext fun i => (DartLean.SemiArtinianCompletion.zmod2_cases (b i)).resolve_right (h i))

/-- A right ideal with two elements, read as a left ideal of `Rᵐᵒᵖ`, is minimal. -/
theorem isAtom_span_op {R : Type*} [Ring R] {y : R} (hy : y ≠ 0)
    (h : ∀ c : R, y * c = 0 ∨ y * c = y) :
    IsAtom (Ideal.span ({MulOpposite.op y} : Set Rᵐᵒᵖ)) := by
  refine isAtom_span_singleton_of_smul (fun hc => hy (MulOpposite.op_injective hc)) fun c => ?_
  rcases h c.unop with h0 | h1
  · left
    change MulOpposite.op (y * c.unop) = 0
    rw [h0, MulOpposite.op_zero]
  · right
    change MulOpposite.op (y * c.unop) = _
    rw [h1]

theorem single_cases (i : ℕ) (c : ZMod 2) :
    (Pi.single i c : S_39) = 0 ∨ (Pi.single i c : S_39) = ei i := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
  · left; simp
  · right; rfl

end R_39

open R_39 R_39

/-- **`RING_000039` has essential left socle.** -/
@[dart_ring_property]
theorem P_101_left_R_39 (prm : R_39.Param) : P_101.left (R_39 prm) := by
  intro K hK hbot
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨a, b, n, rfl⟩ := exists_mk x
  -- a nonzero `y ∈ K` with `R y = {0, y}`
  obtain ⟨y, hyK, hy0, hy⟩ : ∃ y ∈ K, y ≠ 0 ∧ ∀ c : (R_39 prm), c * y = 0 ∨ c * y = y := by
    by_cases han : a = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := han
      have hb : b ≠ 0 := fun hb => hx0 (by rw [hb, mk_zero])
      obtain ⟨i, hi⟩ := exists_coord hb
      refine ⟨mk 0 (ei i) 0 * mk 0 b 0, K.smul_mem _ hxK, ?_, fun c => ?_⟩
      · rw [mk_mul_mk, ei_mul, hi, Ne, mk_eq_zero_iff]
        intro h
        simpa [ei] using congrFun h.2.1 i
      · obtain ⟨a', b', n', rfl⟩ := exists_mk c
        rw [mk_mul_mk, mk_mul_mk, ei_mul, hi, show (Pi.single i (1 : ZMod 2) : S_39) = ei i from rfl,
          res_eq_zero (ei_mem i), mul_ei]
        simp only [mul_zero, zero_mul, add_zero]
        rcases single_cases i (b' i) with h | h
        · left; rw [h, mk_zero]
        · right; rw [h]
    · refine ⟨mk 1 0 0 * mk a b n, K.smul_mem _ hxK, ?_, fun c => ?_⟩
      · rw [mk_mul_mk, Ne, mk_eq_zero_iff]
        simp only [one_mul, zero_mul, mul_zero, add_zero, true_and]
        intro h
        exact han ⟨h.1, h.2⟩
      · obtain ⟨a', b', n', rfl⟩ := exists_mk c
        rw [mk_mul_mk, mk_mul_mk]
        simp only [one_mul, zero_mul, mul_zero, map_zero, add_zero]
        rcases A_39_eq_zero_or_one a' with rfl | rfl
        · left; simp
        · right; simp
  apply hy0
  have hmem : y ∈ Ring.socle (R_39 prm) ⊓ K :=
    ⟨le_socle_of_isAtom (isAtom_span_singleton_of_smul hy0 hy)
      (Ideal.mem_span_singleton_self y), hyK⟩
  rw [hbot] at hmem
  exact (Submodule.mem_bot _).mp hmem

/-- **`RING_000039` has essential right socle.** -/
@[dart_ring_property]
theorem P_101_right_R_39 (prm : R_39.Param) : P_101.right (R_39 prm) := by
  intro K hK hbot
  obtain ⟨X, hXK, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨x, rfl⟩ : ∃ x : (R_39 prm), X = MulOpposite.op x := ⟨X.unop, rfl⟩
  have hx0 : x ≠ 0 := fun h => hX0 (by rw [h, MulOpposite.op_zero])
  have hmulK : ∀ w : (R_39 prm), MulOpposite.op (x * w) ∈ K := fun w => by
    rw [MulOpposite.op_mul]
    exact K.smul_mem (MulOpposite.op w) hXK
  obtain ⟨a, b, n, rfl⟩ := exists_mk x
  obtain ⟨y, hyK, hy0, hy⟩ : ∃ y : (R_39 prm), MulOpposite.op y ∈ K ∧ y ≠ 0 ∧
      ∀ c : (R_39 prm), y * c = 0 ∨ y * c = y := by
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hn : n ≠ 0 := fun hn => hx0 (by rw [hn, mk_zero])
        refine ⟨mk 0 0 n, hXK, hx0, fun c => ?_⟩
        obtain ⟨a', b', n', rfl⟩ := exists_mk c
        rw [mk_mul_mk]
        simp only [zero_mul, zero_add]
        rcases A_39_eq_zero_or_one (res prm b') with h | h
        · left; rw [h, zero_mul, mk_zero]
        · right; rw [h, one_mul]
      · obtain ⟨i, hi⟩ := exists_coord hb
        refine ⟨mk 0 b n * mk 0 (ei i) 0, hmulK _, ?_, fun c => ?_⟩
        · rw [mk_mul_mk, mul_ei, hi, Ne, mk_eq_zero_iff]
          intro h
          simpa using congrFun h.2.1 i
        · obtain ⟨a', b', n', rfl⟩ := exists_mk c
          rw [mk_mul_mk, mk_mul_mk, mul_ei, hi,
            show (Pi.single i (1 : ZMod 2) : S_39) = ei i from rfl, res_eq_zero (ei_mem i), ei_mul]
          simp only [mul_zero, zero_mul, add_zero]
          rcases single_cases i (b' i) with h | h
          · left; rw [h, mk_zero]
          · right; rw [h]
    · refine ⟨mk a b n * mk 0 0 1, hmulK _, ?_, fun c => ?_⟩
      · rw [mk_mul_mk, Ne, mk_eq_zero_iff]
        simp only [mul_zero, mul_one, map_zero, zero_mul, add_zero, true_and]
        exact ha
      · obtain ⟨a', b', n', rfl⟩ := exists_mk c
        rw [mk_mul_mk, mk_mul_mk]
        simp only [mul_zero, mul_one, map_zero, zero_mul, add_zero, zero_add]
        rcases A_39_eq_zero_or_one (res prm b') with h | h
        · left; rw [h, zero_mul, mk_zero]
        · right; rw [h, one_mul]
  apply hy0
  have hmem : MulOpposite.op y ∈ Ring.socle (R_39 prm)ᵐᵒᵖ ⊓ K :=
    ⟨le_socle_of_isAtom (isAtom_span_op hy0 hy) (Ideal.mem_span_singleton_self _), hyK⟩
  rw [hbot] at hmem
  exact MulOpposite.op_injective ((Submodule.mem_bot _).mp hmem)

end

section

variable {prm : R_39.Param}

open IdealHomExtension

/-! ### `RING_000039` is not left simple-injective (`PROP_000107`, left side)

`K = {[[0, m], [0, s]] : s ∈ I}` is a left ideal, and `f : K → R`, `[[0, m], [0, s]] ↦ [[m, 0], [0, 0]]`
is left linear (the left action of `[[a, n], [0, b]]` on `K` is `m ↦ a m`, because
`s ∈ I` acts as `0` on the off-diagonal `S/I`).  Its range is the minimal left ideal
`R · E₁₁ = F₂ E₁₁`.  An extension would be right multiplication by some `c`, but
`E₁₂ · c` has upper-left entry `0` while `f(E₁₂) = E₁₁`. -/

namespace R_39

open R_39

/-- The left ideal `K = {[[0, m], [0, s]] : s ∈ I}`. -/
noncomputable def K (prm : R_39.Param) : Ideal (R_39 prm) where
  carrier := {x | x.fst.1 = 0 ∧ x.fst.2 ∈ (I_39 prm)}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · change (x + y).fst.1 = 0
      rw [fst_add, Prod.fst_add, hx.1, hy.1, add_zero]
    · change (x + y).fst.2 ∈ (I_39 prm)
      rw [fst_add, Prod.snd_add]
      exact (I_39 prm).add_mem hx.2 hy.2
  zero_mem' := ⟨rfl, (I_39 prm).zero_mem⟩
  smul_mem' r x hx := by
    refine ⟨?_, ?_⟩
    · change (r * x).fst.1 = 0
      rw [fst_mul', Prod.fst_mul, hx.1, mul_zero]
    · change (r * x).fst.2 ∈ (I_39 prm)
      rw [fst_mul', Prod.snd_mul]
      exact (I_39 prm).mul_mem_left _ hx.2

/-- `f([[0, m], [0, s]]) = [[m, 0], [0, 0]]`. -/
noncomputable def f (prm : R_39.Param) : (K prm) →ₗ[R_39 prm] (R_39 prm) where
  toFun x := mk x.val.entry 0 0
  map_add' x y := by
    change mk (x.val + y.val).entry 0 0 = mk x.val.entry 0 0 + mk y.val.entry 0 0
    rw [entry_add, DartLean.R_39.mk_add_mk, add_zero, add_zero]
  map_smul' r x := by
    obtain ⟨a, b, n, hr⟩ := exists_mk r
    change mk (r * x.val).entry 0 0 = r * mk x.val.entry 0 0
    rw [hr, mk_mul, mk_mul_mk, entry_mk, res_eq_zero x.property.2]
    simp

theorem f_apply (x : (K prm)) : f prm x = mk x.val.entry 0 0 := rfl

theorem E12_mem : mk 0 0 1 ∈ (K prm) := ⟨rfl, (I_39 prm).zero_mem⟩

theorem f_E12 : f prm ⟨mk 0 0 1, E12_mem⟩ = mk 1 0 0 := by
  rw [f_apply, entry_mk]

theorem range_f : LinearMap.range (f prm) = Ideal.span {mk 1 0 0} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨mk x.val.entry 0 0, ?_⟩
    rw [f_apply, mk_mul_mk]
    simp only [mul_one, mul_zero, map_zero, add_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨_, f_E12⟩

theorem isAtom_span_E11 : IsAtom (Ideal.span ({mk 1 0 0} : Set (R_39 prm))) := by
  refine isAtom_span_singleton_of_smul (fun h => ?_) fun c => ?_
  · rw [← mk_zero, mk_eq_mk_iff] at h
    exact one_ne_zero h.1
  · obtain ⟨a, b, n, rfl⟩ := exists_mk c
    rw [mk_mul_mk]
    rcases A_39_eq_zero_or_one a with rfl | rfl
    · left; simp
    · right; simp

end R_39

open R_39 in
/-- **`RING_000039` is not left simple-injective.** -/
@[dart_ring_property]
theorem not_P_107_left_R_39 (prm : R_39.Param) : ¬ P_107.left (R_39 prm) := by
  intro h
  have hs : IsSimpleModule (R_39 prm) (LinearMap.range (f prm)) := by
    rw [isSimpleModule_iff_isAtom, range_f]
    exact isAtom_span_E11
  obtain ⟨g, hg⟩ := h (K prm) (f prm) hs
  have h1 := hg (R_39.mk 0 0 1) E12_mem
  rw [f_E12, ← mul_one (R_39.mk 0 0 1), ← smul_eq_mul, map_smul, smul_eq_mul, R_39.mk_mul,
    R_39.mk_eq_mk_iff] at h1
  rw [zero_mul] at h1
  exact zero_ne_one h1.1

end

section

variable {prm : R_39.Param}

/-! ### `RING_000039` is compressible (`PROP_000144`)

An idempotent `e = [[a, n], [0, b]]` of `T = [[S/I, S/I], [0, S]]`
is conjugate, by the unit `u = [[1, n], [0, 1]]`, to the diagonal idempotent `[[a, 0], [0, b]]`
(`T` has characteristic `2`), and compressibility of a corner is invariant under conjugation.
For a diagonal idempotent `e = diag(p, q)`:

* if `p · q̄ = 0`, every `e r e` is `e z e` for a central `z = diag(s̄, s)`: take
  `s = q b' + (1 - q) s₀` with `s̄₀ = a'` for `r = [[a', n'], [0, b']]`;
* if `p = q̄ = 1`, an element `x` of `Z(eTe)` commutes with `e E₁₂ e = E₁₂` and `e E₁₁ e = E₁₁`,
  so `x = diag(β̄, β)` is itself central. -/

namespace R_39

open R_39 PowerSeriesCompressible

theorem neg_eq (x : (A_39 prm)) : -x = x := by
  have := A_39_add_self x
  linear_combination -this

/-- The diagonal elements `diag(s̄, s)` are central. -/
theorem diag_mem_center (s : S_39) : mk (res prm s) s 0 ∈ Set.center (R_39 prm) := by
  rw [Semigroup.mem_center_iff]
  intro g
  obtain ⟨a, b, n, rfl⟩ := exists_mk g
  rw [mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
  refine ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  ring

/-- The unit `[[1, n], [0, 1]]`. -/
noncomputable def uU (n : (A_39 prm)) : (R_39 prm)ˣ where
  val := mk 1 1 n
  inv := mk 1 1 (-n)
  val_inv := by rw [mk_mul_mk]; simp
  inv_val := by rw [mk_mul_mk]; simp

theorem conj_eq (a n : (A_39 prm)) (b : S_39) (h : a * n + res prm b * n = n) :
    conjEquiv (uU n) (mk a b n) = mk a b 0 := by
  rw [conjEquiv_apply]
  change mk 1 1 n * mk a b n * mk 1 1 (-n) = mk a b 0
  rw [mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
  refine ⟨by ring, by ring, ?_⟩
  simp only [one_mul, map_one, neg_eq]
  have h2 := DartLean.A_39_add_self (res prm b * n)
  linear_combination (-1 : (A_39 prm)) * h + h2 + DartLean.A_39_add_self (a * n)

theorem diag_case (p : (A_39 prm)) (q : S_39) (hp : p * p = p) (hq : q * q = q) :
    cornerCenter (mk p q 0) = centerCorner (mk p q 0) := by
  have he : IsIdempotentElem (mk p q 0) := by
    unfold IsIdempotentElem; rw [mk_mul_mk, hp, hq]; simp
  by_cases hpq : p * res prm q = 0
  · refine cornerCenter_eq_centerCorner_of_forall_exists_center he fun r => ?_
    obtain ⟨a', b', n', rfl⟩ := exists_mk r
    obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) a'
    refine ⟨mk (res prm (q * b' + (1 - q) * s₀)) (q * b' + (1 - q) * s₀) 0, diag_mem_center _, ?_⟩
    rw [mk_mul_mk, mk_mul_mk, mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
    have hs₀' : res prm s₀ = a' := hs₀
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, map_mul, map_sub, map_one, hs₀']
      linear_combination (p * (a' - res prm b')) * hpq
    · linear_combination (-(b' - s₀) * q) * hq
    · simp only [mul_zero, add_zero, zero_add]
      linear_combination n' * hpq
  · have hp1 : p = 1 := (A_39_eq_zero_or_one p).resolve_left fun h => hpq (by rw [h, zero_mul])
    have hq1 : res prm q = 1 :=
      (A_39_eq_zero_or_one (res prm q)).resolve_left fun h => hpq (by rw [h, mul_zero])
    subst hp1
    refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
    rintro x ⟨⟨r, rfl⟩, hcomm⟩
    obtain ⟨a', b', n', rfl⟩ := exists_mk r
    have h12 := hcomm (mk 1 q 0 * mk 0 0 1 * mk 1 q 0) ⟨_, rfl⟩
    have h11 := hcomm (mk 1 q 0 * mk 1 0 0 * mk 1 q 0) ⟨_, rfl⟩
    simp only [mk_mul_mk, mk_eq_mk_iff, hq1] at h12 h11
    simp only [mk_mul_mk]
    simp only [one_mul, mul_one, mul_zero, zero_mul, map_zero, add_zero, zero_add, map_mul,
      hq1] at h12 h11 ⊢
    refine ⟨mk a' (q * b' * q) 0, ?_, ?_⟩
    · have : a' = res prm (q * b' * q) := by
        rw [map_mul, map_mul, hq1, one_mul, mul_one]
        exact h12.2.2
      rw [this]
      exact diag_mem_center _
    · dsimp only
      rw [mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
      simp only [one_mul, mul_one, mul_zero, add_zero, hq1]
      refine ⟨trivial, ?_, h11.2.2⟩
      linear_combination (q * q + q) * b' * hq

end R_39

open R_39 R_39 PowerSeriesCompressible in
/-- **`RING_000039` is compressible**: `Z(eTe) = e Z(T) e` for every idempotent `e`. -/
@[dart_ring_property]
theorem P_144_R_39 (prm : R_39.Param) : P_144 (R_39 prm) := by
  intro e he
  obtain ⟨a, b, n, rfl⟩ := exists_mk e
  have hid : mk a b n * mk a b n = mk a b n := he.eq
  rw [mk_mul_mk, mk_eq_mk_iff] at hid
  obtain ⟨ha, hb, hn⟩ := hid
  have hconj := conj_eq a n b hn
  have key := diag_case a b ha hb
  rw [← hconj, ← DartLean.image_cornerCenter', ← DartLean.image_centerCorner'] at key
  exact Set.image_injective.mpr (conjEquiv (uU n)).injective key

end

end DartLean
