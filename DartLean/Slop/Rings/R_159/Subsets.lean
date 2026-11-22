module

public import DartLean.Slop.Rings.R_159.Properties
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_159.NormalForm
public import DartLean.Slop.Radicals.JacobsonKerNil

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_159_idempotents_eq : idempotents R_159 = {0, 1} := exteriorAlgebra_idempotents_eq

/-- **Nilpotents** of the Grassmann algebra `⋀(V)`, `dim V = ℵ₀`: the augmentation ideal, i.e. the
elements with zero constant term. -/
@[dart_ring_fact]
theorem R_159_nilpotents_eq : nilpotents R_159 = {x | ε159 x = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have : ε159 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · exact isNilpotent_of_ε159_eq_zero

/-- The prime radical of `R_159`: its nilpotents, `R_159` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_159_primeRadical_eq : (primeRadical R_159 : Set R_159) = {x | ε159 x = 0} :=
  (T_100030 P_34_R_159).trans R_159_nilpotents_eq

/-- **The Jacobson radical of the Grassmann algebra** `⋀(V)`, `dim V = ℵ₀`: the augmentation ideal
(the kernel of the constant-term map `ε159 : ⋀(V) → ℚ` is nil and `ℚ` is a field). -/
@[dart_ring_fact]
theorem R_159_jacobson_eq : Ring.jacobson R_159 = RingHom.ker ε159 :=
  jacobson_eq_ker_of_isNilpotent ε159 (fun q => ⟨algebraMap ℚ R_159 q, by simp ⟩)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le) fun x hx =>
      isNilpotent_of_ε159_eq_zero hx

theorem R_159_mem_units_iff (x : R_159) : x ∈ units R_159 ↔ ε159 x ≠ 0 :=
  have : IsLocalRing R_159 := P_23_R_159
  isUnit_iff_ne_zero_of_jacobson_le_ker ε159 fun x hx => by
    rw [R_159_jacobson_eq] at hx; exact hx

/-- `units R_159` as a set (`R_159_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_159_units_eq :
    (units R_159 : Set R_159) = {x : R_159 | ε159 x ≠ 0} :=
  Set.ext fun y => R_159_mem_units_iff (x := y)

/-- **Zero divisors** of the Grassmann algebra: every non-unit is nilpotent, so the zero divisors
are the elements with zero scalar part. -/
@[dart_ring_fact]
theorem R_159_zeroDivisors_eq : zeroDivisors R_159 = {x | ε159 x = 0} := by
  have h : ∀ x : R_159, ¬ IsUnit x → IsNilpotent x := fun x hx => by
    have : x ∈ nilpotents R_159 := by
      rw [R_159_nilpotents_eq]
      exact not_not.mp fun h => hx ((R_159_mem_units_iff x).mpr h)
    exact this
  rw [zeroDivisors_eq_compl_units_of_nonunits_nilpotent h]
  ext x
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact (not_congr (R_159_mem_units_iff x)).trans not_not

/-! ### The singular ideals (`SUB_5`, `SUB_6`)

Both are the augmentation ideal.  For `ε x = 0` let `T` be the union of the monomials of `x`;
every monomial of `x` is a nonempty subset of `T`, so `E W · x = x · E W = 0` once `T ⊆ W`.  And
every nonzero `y` has a left (resp. right) multiple `E W` with `W ⊇ T`: pick a monomial `s₁` of
`y` minimal for `⊆`, and multiply by `E u`, `u = (T ∪ supp y) \ s₁`; only the `s₁`-term of `y`
survives. -/

/-- The union of the monomials occurring in `x`. -/
noncomputable def supp159 (x : R_159) : Finset ℕ := (basis159.repr x).support.sup id

theorem subset_supp159 {x : R_159} {s : Finset ℕ} (hs : s ∈ (basis159.repr x).support) :
    s ⊆ supp159 x :=
  Finset.le_sup (f := id) hs

/-- `E W` kills an augmentation-zero `x` on both sides as soon as `W` contains all its monomials. -/
theorem E159_mul_eq_zero_of_supp {x : R_159} (hx : ε159 x = 0) {W : Finset ℕ}
    (hW : supp159 x ⊆ W) : E159 W * x = 0 ∧ x * E159 W = 0 := by
  classical
  have hne : ∀ s ∈ (basis159.repr x).support, ¬ Disjoint W s ∧ ¬ Disjoint s W := by
    intro s hs
    have hs0 : s.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      rw [ε159_eq_repr] at hx
      exact (Finsupp.mem_support_iff.mp hs) hx
    obtain ⟨i, hi⟩ := hs0
    have hiW : i ∈ W := hW (subset_supp159 hs hi)
    exact ⟨Finset.not_disjoint_iff.mpr ⟨i, hiW, hi⟩, Finset.not_disjoint_iff.mpr ⟨i, hi, hiW⟩⟩
  constructor
  · rw [← basis159_sum_repr x, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [mul_smul_comm, E159_mul_of_not_disjoint (hne s hs).1, smul_zero]
  · rw [← basis159_sum_repr x, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [smul_mul_assoc, E159_mul_of_not_disjoint (hne s hs).2, smul_zero]

/-- A monomial `s₁` of `a ≠ 0` minimal for `⊆`, and the set `u = (T₀ ∪ supp a) \ s₁`: every other
monomial of `a` meets `u`. -/
theorem exists_minimal_monomial159 {a : R_159} (ha : a ≠ 0) (T₀ : Finset ℕ) :
    ∃ s₁ ∈ (basis159.repr a).support, ∀ s ∈ (basis159.repr a).support, s ≠ s₁ →
      ¬ Disjoint ((T₀ ∪ supp159 a) \ s₁) s ∧ ¬ Disjoint s ((T₀ ∪ supp159 a) \ s₁) := by
  classical
  set f := basis159.repr a with hf
  have hne : f.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact ha (by simpa [hf] using congrArg basis159.repr.symm (Finsupp.support_eq_empty.mp h))
  obtain ⟨s₁, hs₁mem, hs₁min⟩ := f.support.exists_minimal (α := Finset ℕ) hne
  refine ⟨s₁, hs₁mem, fun s hs hne' => ?_⟩
  have key : ¬ Disjoint ((T₀ ∪ supp159 a) \ s₁) s := by
    intro hd
    have hss₁ : s ⊆ s₁ := by
      intro i hi
      by_contra hni
      have hiu : i ∈ (T₀ ∪ supp159 a) \ s₁ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (subset_supp159 hs hi), hni⟩
      exact Finset.disjoint_left.mp hd hiu hi
    exact hne' (le_antisymm hss₁ (hs₁min hs hss₁))
  exact ⟨key, fun h => key h.symm⟩

theorem supp159_union_sdiff_eq {a : R_159} {s₁ : Finset ℕ} (hs₁ : s₁ ∈ (basis159.repr a).support)
    (T₀ : Finset ℕ) : (T₀ ∪ supp159 a) \ s₁ ∪ s₁ = T₀ ∪ supp159 a :=
  Finset.sdiff_union_of_subset (Finset.subset_union_right.trans' (subset_supp159 hs₁))

/-- **Every nonzero element has a left multiple `E W` with `W ⊇ T₀`.** -/
theorem exists_mul_eq_E159_superset {a : R_159} (ha : a ≠ 0) (T₀ : Finset ℕ) :
    ∃ (r : R_159) (W : Finset ℕ), T₀ ⊆ W ∧ r * a = E159 W := by
  classical
  obtain ⟨s₁, hs₁mem, hmin⟩ := exists_minimal_monomial159 ha T₀
  set u := (T₀ ∪ supp159 a) \ s₁ with hu
  have hexp : E159 u * a = basis159.repr a s₁ • (E159 u * E159 s₁) := by
    conv_lhs => rw [← basis159_sum_repr a]
    rw [Finset.mul_sum, Finset.sum_eq_single s₁]
    · rw [mul_smul_comm]
    · intro s hs hne'
      rw [mul_smul_comm, E159_mul_of_not_disjoint (hmin s hs hne').1, smul_zero]
    · intro h; exact absurd hs₁mem h
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint (Finset.sdiff_disjoint : Disjoint u s₁)
  have hfs₁ : basis159.repr a s₁ ≠ 0 := Finsupp.mem_support_iff.mp hs₁mem
  refine ⟨(basis159.repr a s₁ * c)⁻¹ • E159 u, u ∪ s₁, ?_, ?_⟩
  · rw [hu, supp159_union_sdiff_eq hs₁mem]; exact Finset.subset_union_left
  · rw [smul_mul_assoc, hexp, hcm, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hfs₁ hc), one_smul]

/-- **Every nonzero element has a right multiple `E W` with `W ⊇ T₀`.** -/
theorem exists_mul_eq_E159_superset_right {a : R_159} (ha : a ≠ 0) (T₀ : Finset ℕ) :
    ∃ (r : R_159) (W : Finset ℕ), T₀ ⊆ W ∧ a * r = E159 W := by
  classical
  obtain ⟨s₁, hs₁mem, hmin⟩ := exists_minimal_monomial159 ha T₀
  set u := (T₀ ∪ supp159 a) \ s₁ with hu
  have hexp : a * E159 u = basis159.repr a s₁ • (E159 s₁ * E159 u) := by
    conv_lhs => rw [← basis159_sum_repr a]
    rw [Finset.sum_mul, Finset.sum_eq_single s₁]
    · rw [smul_mul_assoc]
    · intro s hs hne'
      rw [smul_mul_assoc, E159_mul_of_not_disjoint (hmin s hs hne').2, smul_zero]
    · intro h; exact absurd hs₁mem h
  obtain ⟨c, hc, hcm⟩ :=
    E159_mul_of_disjoint (Finset.sdiff_disjoint.symm : Disjoint s₁ u)
  have hfs₁ : basis159.repr a s₁ ≠ 0 := Finsupp.mem_support_iff.mp hs₁mem
  refine ⟨(basis159.repr a s₁ * c)⁻¹ • E159 u, s₁ ∪ u, ?_, ?_⟩
  · rw [Finset.union_comm, hu, supp159_union_sdiff_eq hs₁mem]; exact Finset.subset_union_left
  · rw [mul_smul_comm, hexp, hcm, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hfs₁ hc), one_smul]

/-- **`SUB_6` (left singular ideal) for `RING_000159`**: the augmentation ideal. -/
theorem R_159_mem_singularIdeal_iff (x : R_159) : x ∈ singularIdeal R_159 ↔ ε159 x = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h
    by_contra hx
    obtain ⟨r, hr, hrx⟩ := h 1 one_ne_zero
    rw [mul_one] at hr hrx
    exact hr ((isUnit_of_ε159_ne_zero hx).mul_left_eq_zero.mp hrx)
  · intro hx y hy
    obtain ⟨r, W, hW, hry⟩ := exists_mul_eq_E159_superset hy (supp159 x)
    exact ⟨r, by rw [hry]; exact E159_ne_zero W,
      by rw [hry]; exact (E159_mul_eq_zero_of_supp hx hW).1⟩

/-- `singularIdeal R_159` as a set (`R_159_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_159_singularIdeal_eq :
    (singularIdeal R_159 : Set R_159) = {x : R_159 | ε159 x = 0} :=
  Set.ext fun y => R_159_mem_singularIdeal_iff (x := y)

/-- **`SUB_5` (right singular ideal) for `RING_000159`**: the augmentation ideal. -/
theorem R_159_mem_singularIdeal_op_iff (x : R_159ᵐᵒᵖ) :
    x ∈ singularIdeal R_159ᵐᵒᵖ ↔ ε159 x.unop = 0 := by
  rw [← MulOpposite.op_unop x, DartLean.op_mem_singularIdeal_iff_forall, MulOpposite.unop_op]
  constructor
  · intro h
    by_contra hx
    obtain ⟨r, hr, hrx⟩ := h 1 one_ne_zero
    rw [one_mul] at hr hrx
    exact hr ((isUnit_of_ε159_ne_zero hx).mul_right_eq_zero.mp hrx)
  · intro hx y hy
    obtain ⟨r, W, hW, hyr⟩ := exists_mul_eq_E159_superset_right hy (supp159 x.unop)
    exact ⟨r, by rw [hyr]; exact E159_ne_zero W,
      by rw [hyr]; exact (E159_mul_eq_zero_of_supp hx hW).2⟩

/-- `singularIdeal R_159ᵐᵒᵖ` as a set (`R_159_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_159_singularIdeal_op_eq :
    (singularIdeal R_159ᵐᵒᵖ : Set R_159ᵐᵒᵖ) = {x : R_159ᵐᵒᵖ | ε159 x.unop = 0} :=
  Set.ext fun y => R_159_mem_singularIdeal_op_iff (x := y)

/-- **`SUBSET_000010` for `RING_000159`**: the unique maximal left ideal (the nonunits) is the
Jacobson radical (`T_100031`), `R_159_jacobson_eq`. -/
@[dart_ring_fact]
theorem R_159_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_159 = RingHom.ker ε159 := by
  rw [← IsLocalRing.jacobson_eq_nonunitsIdeal]; exact R_159_jacobson_eq

end DartLean
