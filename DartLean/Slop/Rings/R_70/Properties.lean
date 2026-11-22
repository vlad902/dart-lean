module

public import DartLean.Slop.Rings.R_70.RowPiece
public import DartLean.Slop.Rings.R_70.MatrixUnits
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.Slop.Rings.R_70.Socle
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Regular.RegularCountablyGenerated

@[expose] public section

/-! # `R_70`: ring-property facts

Proofs of `P_m` facts about `R_70` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000014` (von Neumann regular) for `RING_000070`**, DART's `has_on_left = true` with
the reason *"Goodearl Von Neumann regular rings Example 4.26"*.

The proof follows Goodearl's Example 4.26 for the opposite (row-finite) presentation of the same
ring: the finite-rank part is a regular ideal, the quotient by it is a field, and the two combine
by the standard patch.  See `Regular.lean` for the details — in particular, the field structure of
the quotient is replaced by the concrete statement that an element of order `0` is, modulo finite
rank, the Toeplitz matrix of a power series with invertible constant term. -/
@[dart_ring_property]
theorem P_14_R_70 : P_14 R_70 := by
  intro x
  obtain ⟨Y, hY, hXY⟩ := exists_toeplitz_quasiInverse (x : ↥(R_70sub ℚ)).property
  exact ⟨⟨Y, hY⟩, Subtype.ext hXY.symm⟩

end

section

/-- **`RING_000070` is fully prime** (`PROP_000017`).  Its ideals are `0`, the finite-rank ideal
`I` and `R_70`: `R_70` is prime, so a nonzero ideal meets every minimal left ideal, hence contains
the socle `⊇ I`; an ideal containing some `x ∉ I` contains `1`, since `x` is invertible modulo `I`.
`R_70` and `R_70 / I = ℚ((t))` are prime (`SocleDiv.p17`). -/
@[dart_ring_property]
theorem P_17_R_70 : P_17 R_70 :=
  SocleDiv.p17 R70.prime (fun _ => R70.mem_soc) (fun _ => R70.exists_left_inv)
    (fun _ => R70.exists_right_inv) (fun _ _ => R70.finRk_add) (fun a _ => R70.finRk_mul_left a)
    (fun _ a => R70.finRk_mul_right a) R70.not_finRk_one

end

section

/-! ### `PROP_000052` (clean) fails for `RING_000070`

This is the reason the ring is in DART at all: Bergman's ring is an **exchange ring that is not
clean** (DART's cited source is Camillo & Yu, *Exchange rings, units and idempotents*; the form
used here is Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra 40 (2012)
1595–1604, Example 3.1, which is the opposite ring of Bergman's).

Šter's argument runs through the quotient `R/I ≅ F((X))` by the finite-row matrices.  We use only
the *order* of the Laurent symbol, developed in `Order.lean` with no Laurent series:

1. **Every idempotent has order `≥ 0`.**  If `E` had leading coefficient `c ≠ 0` on the `d`-th
   diagonal with `d < 0`, then `E² = E` would have leading coefficient `c² ≠ 0` on the `2d`-th,
   and `2d < d` contradicts `OrdGe E d`.
2. Hence `U := σ - E` has order exactly `-1` with leading coefficient `1`, where `σ = shiftUp`
   is the subdiagonal shift (`Lead σ (-1) 1`).
3. If `U` is a unit of `R` with inverse `W ∈ R`, then `W` is injective (it has a left inverse in
   `End_ℚ(V)`), so `W` cannot have order `≥ 1`: an eventually *strictly* upper triangular
   column-finite matrix maps `span(e₀,…,e_m)` into `span(e₀,…,e_{m-1})` and so has a kernel
   (`not_injective_of_ordGe_one`).
4. But orders add: `Lead (U W) (-1 + d_W) (c_W)` with `c_W ≠ 0`, and `U W = 1` has order `0`, so
   `d_W ≥ 1` — contradiction.

Therefore `σ = shiftUp` is **not** a sum of an idempotent and a unit of `R_70`, and `R_70` is not
clean.  (Note the same `σ` witnesses `¬ P_41` in `ShiftPair.lean`.)

This proof does **not** use `R_70_jacobson_eq`. -/

/-- **Every idempotent of `R_70` has Laurent order `≥ 0`** — it is upper triangular from some row
on. -/
theorem ordGe_zero_of_isIdempotentElem {E : (E_70 ℚ)} (hE : Toeplitz_70 E)
    (hidem : E * E = E) : OrdGe E 0 := by
  by_contra hcon
  obtain ⟨d, c, hd0, hOrd, hLead, hc⟩ := exists_lead_of_not_ordGe hE hcon
  have hsq : Lead E (d + d) (c * c) := by
    rw [← hidem]
    exact lead_mul hOrd hOrd hLead hLead
  have := le_of_lead_of_ordGe hsq (mul_ne_zero hc hc) hOrd
  omega

/-- **`RING_000070` is not clean** (`PROP_000052`, `has_on_left = false`). -/
@[dart_ring_property]
theorem not_P_52_R_70 : ¬ P_52 R_70 := by
  intro hclean
  obtain ⟨e, u, hidem, hunit, hsum⟩ := hclean (u_70 ℚ)
  obtain ⟨v, hv⟩ := hunit
  -- work in the ambient ring `(E_70 ℚ)`
  set w : R_70 := ((v⁻¹ : R_70ˣ) : R_70) with hwdef
  set E : (E_70 ℚ) := (R_70sub ℚ).subtype (e : ↥(R_70sub ℚ)) with hE
  set U : (E_70 ℚ) := (R_70sub ℚ).subtype (u : ↥(R_70sub ℚ)) with hU
  set W : (E_70 ℚ) := (R_70sub ℚ).subtype (w : ↥(R_70sub ℚ)) with hW
  have hEmem : Toeplitz_70 E := (e : ↥(R_70sub ℚ)).property
  have hWmem : Toeplitz_70 W := (w : ↥(R_70sub ℚ)).property
  have hEidem : E * E = E := by
    have h := congrArg (⇑(R_70sub ℚ).subtype) hidem
    rwa [map_mul] at h
  have hUW : U * W = 1 := by
    have huw : u * w = 1 := by rw [hwdef, ← hv]; exact v.mul_inv
    have h := congrArg (⇑(R_70sub ℚ).subtype) huw
    rwa [map_mul, map_one] at h
  have hshift : shiftUp = E + U := by
    have h := congrArg (⇑(R_70sub ℚ).subtype) hsum
    rw [map_add] at h
    exact h
  -- 1. the idempotent is upper triangular in the tail
  have hE0 : OrdGe E 0 := ordGe_zero_of_isIdempotentElem hEmem hEidem
  -- 2. `U = shiftUp - E` has order exactly `-1`, leading coefficient `1`
  have hUeq : U = shiftUp - E := by rw [hshift]; abel
  have hUo : OrdGe U (-1) := by
    rw [hUeq]; exact ordGe_shiftUp.sub (hE0.mono (by omega))
  have hUl : Lead U (-1) 1 := by
    rw [hUeq]
    have := lead_shiftUp.sub (lead_zero_of_ordGe hE0 (by omega))
    simpa using this
  -- 3. `W` is injective, so it cannot be eventually strictly upper triangular
  have hWinj : Function.Injective W := by
    intro x y hxy
    have h1 : (U * W) x = (U * W) y := by
      change U (W x) = U (W y); rw [hxy]
    rw [hUW] at h1
    exact h1
  have hWnot : ¬ OrdGe W 1 := fun h => not_injective_of_ordGe_one h hWinj
  -- 4. orders add: `U W = 1` forces the order of `W` to be `1`
  obtain ⟨dW, cW, hdW1, hWo, hWl, hcW⟩ := exists_lead_of_not_ordGe hWmem hWnot
  have hprod : Lead (1 : (E_70 ℚ)) (-1 + dW) (cW * 1) := by
    rw [← hUW]; exact lead_mul hUo hWo hUl hWl
  have := le_of_lead_of_ordGe hprod (by simpa using hcW) ordGe_one
  omega

end

section

/-! ### `RING_000070` is left and right hereditary (`PROP_000070`)

`R_70` is von Neumann regular, its finite-rank ideal `I` is contained in the left and in the right
socle, and every element outside `I` is invertible modulo `I`.  A one-sided ideal inside `I` is
semisimple, hence a direct sum of minimal one-sided ideals `R e` (projective); any other one-sided
ideal `L ∋ x`, `x ∉ I`, splits as `R e ⊕ (L ∩ R (1 - e))` with `R x = R e` and `1 - e ∈ I`
(`SocleDiv.p70_left`, applied to `R_70` and to `R_70ᵐᵒᵖ`). -/

@[dart_ring_property]
theorem P_70_left_R_70 : P_70.left R_70 :=
  SocleDiv.p70_left P_14_R_70 (P := R70.FinRk) (fun _ => R70.mem_soc)
    (fun _ => R70.exists_left_inv) (fun a _ => R70.finRk_mul_left a)
    (fun _ a => R70.finRk_mul_right a)

@[dart_ring_property]
theorem P_70_right_R_70 : P_70.right R_70 :=
  SocleDiv.p70_left (DartLean.isVonNeumannRegular_op P_14_R_70)
    (P := fun x : R_70ᵐᵒᵖ => R70.FinRk x.unop) (fun _ => R70.mem_soc_op)
    (fun _ => R70.op_hinv) (fun a _ hx => R70.finRk_mul_right a.unop hx)
    (fun _ a hx => R70.finRk_mul_left a.unop hx)

end

section

/-! ### `RING_000070` is not left simple-injective (`PROP_000107`)

Šter/Bergman's ring contains all matrix units `E_{ij}`.  Let `L` be the left ideal of elements
with only finitely many nonzero columns (it contains every `E_{ii}`) and
`f : L → R_70`, `f(x) = x · (E_{00} + E_{10} + ⋯ + E_{n-1,0})` for any `n` past the last nonzero
column of `x` (column `0` of `f x` is the sum of the columns of `x`).  Its image lies in the
minimal left ideal `R E_{00}` (the column-`0` matrices) and contains `E_{00}`, so it is simple.
An extension would be right multiplication by some `a`, and `E_{ii} a = f(E_{ii}) = E_{i0}`
forces `a_{i0} = 1` for every `i` — column `0` of `a` would be infinite. -/

namespace R70

open MatrixUnits

/-- `E_{00} + E_{10} + ⋯ + E_{n-1,0}`. -/
noncomputable def colSum (n : ℕ) : R_70 := ∑ i ∈ Finset.range n, R_70.matrixUnit i 0

theorem val70_matrixUnit (i j : ℕ) : val70 (R_70.matrixUnit i j) = mu i j := rfl

/-- Only finitely many nonzero columns. -/
def ColFin (x : R_70) : Prop := ∃ n, ∀ j, n ≤ j → val70 x (e_70 j) = 0

theorem mul_matrixUnit_eq_zero {x : R_70} {i : ℕ} (h : val70 x (e_70 i) = 0) (k : ℕ) :
    x * R_70.matrixUnit i k = 0 := by
  refine val70_injective (LinearMap.ext fun v => ?_)
  change val70 x (mu i k v) = 0
  rw [mu, EndFinsupp.rankOne_apply, map_smul, ← e_70, h, smul_zero]

theorem mul_colSum_stable {x : R_70} {n : ℕ} (hn : ∀ j, n ≤ j → val70 x (e_70 j) = 0) {m : ℕ}
    (hm : n ≤ m) : x * colSum m = x * colSum n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [colSum, Finset.sum_range_succ, mul_add, ← colSum, ih,
      mul_matrixUnit_eq_zero (hn m hnm), add_zero]

/-- The left ideal of elements with finitely many nonzero columns. -/
def colL : Ideal R_70 where
  carrier := {x | ColFin x}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun j hj => ?_⟩
    change val70 x (e_70 j) + val70 y (e_70 j) = 0
    rw [hn j (le_of_max_le_left hj), hm j (le_of_max_le_right hj), add_zero]
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    refine ⟨n, fun j hj => ?_⟩
    change val70 c (val70 x (e_70 j)) = 0
    rw [hn j hj, map_zero]

theorem colFin_of_mem {x : R_70} (hx : x ∈ colL) : ColFin x := hx

/-- `f(x) = x · colSum n` for `n` past the columns of `x`. -/
noncomputable def fun107 (x : colL) : R_70 := x.val * colSum (colFin_of_mem x.property).choose

theorem fun107_eq (x : colL) {n : ℕ} (hn : ∀ j, n ≤ j → val70 x.val (e_70 j) = 0) :
    fun107 x = x.val * colSum n := by
  have hc := (colFin_of_mem x.property).choose_spec
  rw [fun107, ← mul_colSum_stable hc (le_max_left _ n), ← mul_colSum_stable hn (le_max_right _ n)]

/-- The map `f`. -/
noncomputable def f107 : colL →ₗ[R_70] R_70 where
  toFun := fun107
  map_add' x y := by
    obtain ⟨n, hn⟩ := colFin_of_mem x.property
    obtain ⟨m, hm⟩ := colFin_of_mem y.property
    have hxy : ∀ j, max n m ≤ j → val70 (x + y).val (e_70 j) = 0 := fun j hj => by
      change val70 x.val (e_70 j) + val70 y.val (e_70 j) = 0
      rw [hn j (le_of_max_le_left hj), hm j (le_of_max_le_right hj), add_zero]
    have e1 := fun107_eq (x + y) hxy
    have e2 := fun107_eq x (n := max n m) (fun j hj => hn j (le_of_max_le_left hj))
    have e3 := fun107_eq y (n := max n m) (fun j hj => hm j (le_of_max_le_right hj))
    change fun107 (x + y) = fun107 x + fun107 y
    rw [e1, e2, e3]
    exact add_mul _ _ _
  map_smul' c x := by
    obtain ⟨n, hn⟩ := colFin_of_mem x.property
    have hcx : ∀ j, n ≤ j → val70 (c • x).val (e_70 j) = 0 := fun j hj => by
      change val70 c (val70 x.val (e_70 j)) = 0
      rw [hn j hj, map_zero]
    rw [fun107_eq _ hcx, fun107_eq x hn]
    change c * x.val * _ = c • (x.val * _)
    rw [smul_eq_mul, mul_assoc]

theorem matrixUnit_mem_colL (i j : ℕ) : R_70.matrixUnit i j ∈ colL := by
  refine ⟨j + 1, fun k hk => ?_⟩
  rw [val70_matrixUnit, e_70, mu_apply_single, ite_eq_right (by omega)]

theorem matrixUnit_mul_colSum (i : ℕ) :
    R_70.matrixUnit i i * colSum (i + 1) = R_70.matrixUnit i 0 := by
  rw [colSum, Finset.mul_sum]
  simp_rw [R_70.matrixUnit_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem colSum_mul_E00 (n : ℕ) : colSum n * R_70.matrixUnit 0 0 = colSum n := by
  rw [colSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R_70.matrixUnit_mul, ite_eq_left rfl]

theorem isAtom_E00 : IsAtom (Ideal.span ({R_70.matrixUnit 0 0} : Set R_70)) := by
  refine EndFinsupp.isAtom_span_smulRight_sub (R_70sub ℚ).subtype Subtype.val_injective
    smulRight_mem_range_70 (ψ := Finsupp.lapply 0) (u := e_70 0) ?_ (e_70_ne_zero 0) rfl
  intro h
  have := congrArg (fun θ : V_70 ℚ →ₗ[ℚ] ℚ => θ (e_70 0)) h
  simp [e_70] at this

theorem range_f107 : LinearMap.range f107 = Ideal.span ({R_70.matrixUnit 0 0} : Set R_70) := by
  have hle : LinearMap.range f107 ≤ Ideal.span ({R_70.matrixUnit 0 0} : Set R_70) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := colFin_of_mem x.property
    change fun107 x ∈ _
    rw [fun107_eq x hn, ← colSum_mul_E00, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rcases isAtom_E00.le_iff.mp hle with h | h
  · exfalso
    have hmem : f107 ⟨_, matrixUnit_mem_colL 0 0⟩ ∈ LinearMap.range f107 := ⟨_, rfl⟩
    rw [h] at hmem
    have h0 : fun107 ⟨_, matrixUnit_mem_colL 0 0⟩ = 0 := (Submodule.mem_bot _).mp hmem
    rw [fun107_eq _ (n := 1) (fun j hj => by
      change mu 0 0 (e_70 j) = 0
      rw [e_70, mu_apply_single, ite_eq_right (by omega)]), matrixUnit_mul_colSum 0] at h0
    exact R_70.matrixUnit_ne_zero 0 0 h0
  · exact h

end R70

/-- **`RING_000070` is not left simple-injective** (`PROP_000107`). -/
@[dart_ring_property]
theorem not_P_107_left_R_70 : ¬ P_107.left R_70 := by
  intro h
  have hsimple : IsSimpleModule R_70 (LinearMap.range R70.f107) := by
    rw [isSimpleModule_iff_isAtom, R70.range_f107]
    exact R70.isAtom_E00
  obtain ⟨g, hg⟩ := h R70.colL R70.f107 hsimple
  set a := g 1
  have hga : ∀ x, g x = x * a := fun x => by
    have := g.map_smul x 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  have key : ∀ i, R_70.matrixUnit i i * a = R_70.matrixUnit i 0 := by
    intro i
    rw [← hga, hg _ (R70.matrixUnit_mem_colL i i)]
    change R70.fun107 _ = _
    rw [R70.fun107_eq _ (n := i + 1) (fun j hj => by
      change MatrixUnits.mu i i (e_70 j) = 0
      rw [e_70, MatrixUnits.mu_apply_single, ite_eq_right (by omega)]),
      R70.matrixUnit_mul_colSum]
  -- column `0` of `a` is all ones
  have hcol : ∀ i, val70 a (e_70 0) i = 1 := by
    intro i
    have := congrArg (fun x : R_70 => val70 x (e_70 0) i) (key i)
    change MatrixUnits.mu i i (val70 a (e_70 0)) i = MatrixUnits.mu i 0 (e_70 0) i at this
    rw [e_70, MatrixUnits.mu_apply_single, ite_eq_left rfl] at this
    simpa [MatrixUnits.mu, EndFinsupp.rankOne_apply, e_70] using this
  classical
  set w := val70 a (e_70 0)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ w.support := ⟨w.support.sup id + 1, fun hmem => by
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega⟩
  exact one_ne_zero ((hcol i).symm.trans (Finsupp.notMem_support_iff.mp hi))

end

section

/-! ### `RING_000070` is compressible (`PROP_000144`)

The rank-one argument: a ring `F·1 + (rank-one maps) ⊆ R ⊆ End_F(V)` is compressible.  `R_70`
contains the scalars (`toeplitz_70_algebraMap`) and every rank-one column map
(`toeplitz_70_rankOne`), so `ScalarFR.p144` applies to `R_70` viewed as a `ℚ`-subalgebra of
`End_ℚ(ℚ^{(ℕ)})`. -/

namespace R70

/-- Scalar matrices are Toeplitz. -/
theorem toeplitz_70_algebraMap {F : Type*} [Field F] (c : F) :
    Toeplitz_70 (algebraMap F (E_70 F) c) := by
  refine ⟨0, fun i j _ => ?_⟩
  simp only [entry_70, e_70, Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h]

/-- `R_70sub F` as an `F`-subalgebra of `End_F(F^{(ℕ)})`. -/
def subAlg (F : Type*) [Field F] : Subalgebra F (E_70 F) :=
  { R_70sub F with algebraMap_mem' := toeplitz_70_algebraMap }

/-- The subalgebra is the same ring as `R_70`. -/
noncomputable def subAlgEquiv : ↥(subAlg ℚ) ≃+* R_70 where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end R70

/-- **`RING_000070` is compressible** (`PROP_000144`), by RO. -/
@[dart_ring_property]
theorem P_144_R_70 : P_144 R_70 :=
  P_144.well_defined R70.subAlgEquiv
    (ScalarFR.p144 (K := ℚ) (ι := ℕ) (R70.subAlg ℚ).val Subtype.val_injective
      fun i w => ⟨(⟨EndFinsupp.rankOne i w, toeplitz_70_rankOne i w⟩ : ↥(R70.subAlg ℚ)), rfl⟩)

end

section

/-- **`RING_000070` is a left max ring** (`PROP_000148`): the `CornerChain` criterion with the chain
`0 < I < R` (`SocleDiv.p148_left`).  A module is either generated by images of the minimal left
ideals, or modulo that part it is a nonzero module over the field `R_70 / I = ℚ((t))`. -/
@[dart_ring_property]
theorem P_148_left_R_70 : P_148.left R_70 :=
  SocleDiv.p148_left (P := R70.FinRk) (fun _ => R70.mem_soc) (fun _ => R70.exists_left_inv)

/-- **`RING_000070` is a right max ring** — the same argument on `R_70ᵐᵒᵖ` (right socle, right
inverses modulo `I`). -/
@[dart_ring_property]
theorem P_148_right_R_70 : P_148.right R_70 :=
  SocleDiv.p148_left (P := fun x : R_70ᵐᵒᵖ => R70.FinRk x.unop) (fun _ => R70.mem_soc_op)
    (fun _ => R70.op_hinv)

end

end DartLean
