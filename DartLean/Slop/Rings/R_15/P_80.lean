module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Rings.R_15.SelfInjective

@[expose] public section

namespace DartLean

/-! ## `R_15` is not left self-injective

Write `V = ℚ^{(ℕ)}`, `R = End_ℚ(V) = R_15` and let `b i = single i 1` be the standard basis.
Reading `f : R` through its columns `i ↦ f (b i)` identifies `R` with `∏_ℕ V` as a left
`R`-module; the *column-finite* endomorphisms (finitely many nonzero columns) form the left ideal
`Ifin ≅ ⨁_ℕ V`.  On `Ifin` the "sum of all columns" map `colSum` is defined, and it is left
`R`-linear because every `r : R` commutes with finite sums.  Composing it with a fixed rank-one
map gives

  `gmap : Ifin →ₗ[R] R`,  `gmap x = (v ↦ v 0 • colSum x)`.

Any left-`R`-linear `h : R →ₗ[R] R` is right multiplication by `c = h 1` (because `h x = h (x • 1)
= x * c`).  Testing `h` against the coordinate projections `E i (b i) ∈ Ifin` (whose only nonzero
column is `b i`, so `colSum (E i (b i)) = b i`) forces `(c (b 0)) i = 1` for **every** `i`, which
is impossible since `c (b 0) : ℕ →₀ ℚ` has finite support.  Hence `gmap` has no extension and `R`
is not injective as a left module over itself. -/

namespace R_15.NotLeftSelfInjective

/-- `V = ℚ^{(ℕ)}`. -/
abbrev V := ℕ →₀ ℚ

/-- `R = End_ℚ(V)`, the underlying ring of `R_15`. -/
abbrev Rg := Module.End ℚ V

/-- The standard basis vector `b i ∈ V`. -/
noncomputable def b (i : ℕ) : V := Finsupp.single i 1

theorem b_apply_self (i : ℕ) : b i i = 1 := by simp [b]

theorem b_apply_of_ne {i j : ℕ} (h : j ≠ i) : b j i = 0 := by simp [b, h]

/-- `E i w : v ↦ v i • w`, a rank-`≤ 1` endomorphism of `V`. -/
noncomputable def E (i : ℕ) (w : V) : Rg := LinearMap.smulRight (Finsupp.lapply i) w

@[simp] theorem E_apply (i : ℕ) (w v : V) : E i w v = v i • w := rfl

theorem E_add (i : ℕ) (w w' : V) : E i (w + w') = E i w + E i w' :=
  LinearMap.ext fun v => by simp [smul_add]

theorem E_mul (i : ℕ) (r : Rg) (w : V) : E i (r w) = r * E i w :=
  LinearMap.ext fun v => by simp [mul_apply_eq_comp]

/-- The set of indices at which the corresponding column of `f` is nonzero. -/
noncomputable def colSupp (f : Rg) : Set ℕ := Function.support fun i => f (b i)

theorem mem_colSupp {f : Rg} {i : ℕ} : i ∈ colSupp f ↔ f (b i) ≠ 0 := Iff.rfl

/-- The **column-finite** endomorphisms: a left ideal of `R`, isomorphic to `⨁_ℕ V`. -/
def Ifin : Ideal Rg where
  carrier := {f | (colSupp f).Finite}
  add_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun i hi => ?_
    by_contra hcon
    simp only [Set.mem_union, not_or, mem_colSupp, not_not] at hcon
    exact hi (by simp [hcon.1, hcon.2])
  zero_mem' := by
    refine Set.Finite.subset (Set.finite_empty) fun i hi => ?_
    exact absurd (by simp : (0 : Rg) (b i) = 0) hi
  smul_mem' c f hf := by
    refine hf.subset fun i hi => ?_
    rw [mem_colSupp, smul_eq_mul, mul_apply_eq_comp] at hi
    exact mem_colSupp.mpr fun h0 => hi (by rw [h0, map_zero])

theorem mem_Ifin {f : Rg} : f ∈ Ifin ↔ (colSupp f).Finite := Iff.rfl

/-- The finset of indices of the nonzero columns of a column-finite endomorphism. -/
noncomputable def cols (x : Ifin) : Finset ℕ := (mem_Ifin.mp x.property).toFinset

theorem mem_cols {x : Ifin} {i : ℕ} : i ∈ cols x ↔ (x : Rg) (b i) ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem eq_zero_of_notMem_cols {x : Ifin} {i : ℕ} (hi : i ∉ cols x) : (x : Rg) (b i) = 0 :=
  not_not.mp fun hne => hi (mem_cols.mpr hne)

/-- The sum of all (finitely many nonzero) columns of a column-finite endomorphism. -/
noncomputable def colSum (x : Ifin) : V := ∑ i ∈ cols x, (x : Rg) (b i)

/-- `colSum` can be computed over *any* finset containing the nonzero columns. -/
theorem colSum_eq (x : Ifin) {t : Finset ℕ} (ht : ∀ i, (x : Rg) (b i) ≠ 0 → i ∈ t) :
    ∑ i ∈ t, (x : Rg) (b i) = colSum x :=
  (Finset.sum_subset (fun i hi => ht i (mem_cols.mp hi))
    (fun i _ hi => by simpa using fun hne => hi (mem_cols.mpr hne))).symm

theorem colSum_add (x y : Ifin) : colSum (x + y) = colSum x + colSum y := by
  have hco : ∀ i, ((x + y : Ifin) : Rg) (b i) = (x : Rg) (b i) + (y : Rg) (b i) := by
    intro i; rw [Submodule.coe_add]; rfl
  rw [← colSum_eq x (t := cols x ∪ cols y) (fun i hi => Finset.mem_union_left _ (mem_cols.mpr hi)),
    ← colSum_eq y (t := cols x ∪ cols y) (fun i hi => Finset.mem_union_right _ (mem_cols.mpr hi)),
    ← colSum_eq (x + y) (t := cols x ∪ cols y) ?_]
  · simp only [hco]
    exact Finset.sum_add_distrib
  · intro i hi
    by_contra hcon
    simp only [Finset.mem_union, not_or] at hcon
    rw [hco i, eq_zero_of_notMem_cols hcon.1, eq_zero_of_notMem_cols hcon.2, add_zero] at hi
    exact hi rfl

theorem colSum_smul (r : Rg) (x : Ifin) : colSum (r • x) = r (colSum x) := by
  have hco : ∀ i, ((r • x : Ifin) : Rg) (b i) = r ((x : Rg) (b i)) := by
    intro i; rw [Submodule.coe_smul]; rfl
  rw [← colSum_eq (r • x) (t := cols x) ?_, colSum, map_sum]
  · exact Finset.sum_congr rfl fun i _ => hco i
  · intro i hi
    refine mem_cols.mpr fun h0 => hi ?_
    rw [hco i, h0, map_zero]

/-- The left-`R`-linear map `Ifin → R` that has no extension to `R`. -/
noncomputable def gmap : Ifin →ₗ[Rg] Rg where
  toFun x := E 0 (colSum x)
  map_add' x y := by rw [colSum_add, E_add]
  map_smul' r x := by rw [colSum_smul, E_mul, smul_eq_mul]; rfl

theorem E_self_mem (i : ℕ) : E i (b i) ∈ Ifin := by
  refine mem_Ifin.mpr ((Set.finite_singleton i).subset fun j hj => ?_)
  rw [mem_colSupp, E_apply] at hj
  rw [Set.mem_singleton_iff]
  by_contra hne
  exact hj (by rw [b_apply_of_ne hne, zero_smul])

theorem colSum_E_self (i : ℕ) : colSum ⟨E i (b i), E_self_mem i⟩ = b i := by
  rw [← colSum_eq ⟨E i (b i), E_self_mem i⟩ (t := {i}) ?_]
  · simp [b_apply_self]
  · intro j hj
    refine Finset.mem_singleton.mpr ?_
    by_contra hne
    exact hj (by
      rw [show ((⟨E i (b i), E_self_mem i⟩ : Ifin) : Rg) = E i (b i) from rfl, E_apply,
        b_apply_of_ne hne, zero_smul])

/-- **`R_15` is not left self-injective.** -/
theorem not_injective : ¬ Module.Injective Rg Rg := by
  intro hinj
  obtain ⟨h, hh⟩ :=
    hinj.out (X := ↥Ifin) (Y := Rg) Ifin.subtype (Submodule.injective_subtype Ifin) gmap
  set c : Rg := h 1 with hc
  have hmul : ∀ x : Rg, h x = x * c := by
    intro x
    have hx := h.map_smul x 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul, ← hc] at hx
  have key : ∀ i : ℕ, (c (b 0)) i = 1 := by
    intro i
    have h1 : E i (b i) * c = E 0 (b i) := by
      have := hh ⟨E i (b i), E_self_mem i⟩
      rw [← hmul (E i (b i))]
      simpa [gmap, colSum_E_self i] using this
    have h2 := congrArg (fun m : Rg => (m (b 0)) i) h1
    simpa [mul_apply_eq_comp, b_apply_self, Finsupp.smul_apply] using h2
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (c (b 0)).support
  rw [Finsupp.notMem_support_iff] at hi
  exact absurd (key i) (by rw [hi]; exact zero_ne_one)

end R_15.NotLeftSelfInjective

/- `P_80 R := Module.Injective R R` uses the default `Module R R` instance (`Semiring.toModule`,
`r • x = r * x`), whose submodules are the LEFT ideals of `R` — so this is "left self-injective".
DART records `has_on_left = false` for `R_15` (RING_000015), i.e. `Module.End ℚ (ℕ →₀ ℚ)` is *not*
left self-injective, while the right-handed statement `P_80.right R = Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`
holds.

The **right** half is proved separately: `R_15_module_injective_op`
(`DartLean/Slop/Rings/R_15/SelfInjective.lean`), by Baer's criterion in `R_15ᵐᵒᵖ`.

The **left** half is `R_15.NotLeftSelfInjective.not_injective` above: the column-finite
endomorphisms form a left ideal `⨁_ℕ V ⊆ ∏_ℕ V = R`, and "sum of all columns" is a left-`R`-linear
map on it that no right multiplication can reproduce. -/
@[dart_ring_property]
theorem not_P_80_left_R_15 : ¬ P_80.left R_15 := by
  dsimp [P_80, RingProperty.left, R_15]
  exact R_15.NotLeftSelfInjective.not_injective

/-- **`PROP_000080` ("self-injective") holds for `RING_000015` on the right.**  Proved by Baer's
criterion in `R_15ᵐᵒᵖ`, `R_15_module_injective_op`
(`DartLean/Slop/Rings/R_15/SelfInjective.lean`). -/
@[dart_ring_property]
theorem P_80_right_R_15 : P_80.right R_15 := R_15_module_injective_op

end DartLean
