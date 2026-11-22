module

public import DartLean.Slop.Rings.R_159.NormalForm

@[expose] public section

namespace DartLean

open Set

/-! # The degree filtration of `RING_000159 = ⋀(V)`

`U159 n` is the `ℚ`-span of the monomials `E s` with `|s| ≥ n`, i.e. `⋀^{≥ n}(V)`.  It is a
two-sided ideal, `U i · U j ⊆ U (i + j)`, `U 0 = ⊤`, `U 1 = ker ε = J`, every `U n` is nonzero and
`⋂ U n = 0`.  This feeds `P_176` (semi-Noetherian), `P_178` (not subdirectly irreducible) and the
graded-lowest-term argument for `P_156` (McCoy).

We also record that a nonzero element is never killed by *every* generator on either side
(`exists_mul_g159_ne_zero`, `exists_g159_mul_ne_zero`), which kills the socle (`P_100`). -/

/-- `⋀^{≥ n}(V)`: the span of the monomials of degree at least `n`. -/
noncomputable def U159 (n : ℕ) : Submodule ℚ R_159 :=
  Submodule.span ℚ (basis159 '' {s | n ≤ s.card})

theorem mem_U159_iff {n : ℕ} {x : R_159} :
    x ∈ U159 n ↔ ∀ s : Finset ℕ, s.card < n → basis159.repr x s = 0 := by
  rw [U159, Module.Basis.mem_span_image]
  constructor
  · intro h s hs
    by_contra hne
    have := h (Finsupp.mem_support_iff.mpr hne)
    simp only [Set.mem_ofPred_eq] at this
    omega
  · intro h s hs
    simp only [Set.mem_ofPred_eq]
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hs) (h s (by omega))

theorem E159_mem_U159 {n : ℕ} {s : Finset ℕ} (hs : n ≤ s.card) : E159 s ∈ U159 n :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem U159_zero : U159 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_U159_iff]
  intro s hs
  omega

theorem U159_anti {m n : ℕ} (h : m ≤ n) : U159 n ≤ U159 m := by
  intro x hx
  rw [mem_U159_iff] at hx ⊢
  intro s hs
  exact hx s (by omega)

theorem E159_mul_mem_U159 {i j : ℕ} {s t : Finset ℕ} (hs : i ≤ s.card) (ht : j ≤ t.card) :
    E159 s * E159 t ∈ U159 (i + j) := by
  by_cases hd : Disjoint s t
  · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
    rw [hcm]
    refine Submodule.smul_mem _ _ (E159_mem_U159 ?_)
    rw [Finset.card_union_of_disjoint hd]; omega
  · rw [E159_mul_of_not_disjoint hd]; exact Submodule.zero_mem _

theorem U159_mul {i j : ℕ} {y z : R_159} (hy : y ∈ U159 i) (hz : z ∈ U159 j) :
    y * z ∈ U159 (i + j) := by
  have h : U159 i * U159 j ≤ U159 (i + j) := by
    rw [U159, U159, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro w ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact E159_mul_mem_U159 hs ht
  exact h (Submodule.mul_mem_mul hy hz)

theorem U159_mul_left {j : ℕ} (y : R_159) {z : R_159} (hz : z ∈ U159 j) : y * z ∈ U159 j := by
  simpa using U159_mul (i := 0) (by rw [U159_zero]; trivial) hz

theorem U159_mul_right {i : ℕ} {y : R_159} (hy : y ∈ U159 i) (z : R_159) : y * z ∈ U159 i := by
  simpa using U159_mul (j := 0) hy (by rw [U159_zero]; trivial)

theorem eq_zero_of_forall_mem_U159 {x : R_159} (h : ∀ n, x ∈ U159 n) : x = 0 := by
  apply basis159.repr.injective
  ext s
  simpa using mem_U159_iff.mp (h (s.card + 1)) s (by omega)

theorem U159_ne_bot (n : ℕ) : U159 n ≠ ⊥ := by
  intro h
  have hm : E159 (Finset.range n) ∈ U159 n := E159_mem_U159 (by simp)
  rw [h, Submodule.mem_bot] at hm
  exact E159_ne_zero _ hm

theorem repr_algebraMap_159 (q : ℚ) :
    basis159.repr (algebraMap ℚ R_159 q) = Finsupp.single ∅ q := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← E159_empty, ← basis159_apply,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mem_U159_one_iff {x : R_159} : x ∈ U159 1 ↔ ε159 x = 0 := by
  rw [mem_U159_iff, ε159_eq_repr]
  constructor
  · intro h; exact h ∅ (by simp)
  · intro h s hs
    rw [Nat.lt_one_iff, Finset.card_eq_zero] at hs
    subst hs; exact h

/-- `x - ε(x) ∈ U 1`. -/
theorem sub_algebraMap_ε159_mem (x : R_159) : x - algebraMap ℚ R_159 (ε159 x) ∈ U159 1 := by
  rw [mem_U159_one_iff, map_sub]
  have : ε159 (algebraMap ℚ R_159 (ε159 x)) = ε159 x := by
    simp [ε159_apply, ε159A]
  rw [this, sub_self]

/-- `U n` as a left ideal. -/
noncomputable def U159Ideal (n : ℕ) : Ideal R_159 where
  carrier := U159 n
  add_mem' := (U159 n).add_mem
  zero_mem' := (U159 n).zero_mem
  smul_mem' c _ hx := U159_mul_left c hx

theorem mem_U159Ideal {n : ℕ} {x : R_159} : x ∈ U159Ideal n ↔ x ∈ U159 n := Iff.rfl

/-- `U n` as a two-sided ideal. -/
noncomputable def U159Two (n : ℕ) : TwoSidedIdeal R_159 :=
  TwoSidedIdeal.mk' (U159 n) (U159 n).zero_mem (U159 n).add_mem (U159 n).neg_mem
    (fun {x} {_} hy => U159_mul_left x hy) (fun {_} {y} hx => U159_mul_right hx y)

theorem mem_U159Two {n : ℕ} {x : R_159} : x ∈ U159Two n ↔ x ∈ U159 n := by
  simp [U159Two]

/-! ### Generators do not all kill a nonzero element -/

/-- A nonzero `x` survives right multiplication by some generator. -/
theorem exists_mul_g159_ne_zero {x : R_159} (hx : x ≠ 0) : ∃ i, x * g159 i ≠ 0 := by
  classical
  obtain ⟨r, W, hW⟩ := exists_mul_eq_E159 hx
  obtain ⟨i, hi⟩ := W.exists_notMem
  refine ⟨i, fun h => ?_⟩
  have hd : Disjoint W {i} := Finset.disjoint_singleton_right.mpr hi
  apply E159_mul_ne_zero hd
  rw [← g159_eq_E159, ← hW, mul_assoc, h, mul_zero]

/-- The reversal anti-automorphism of `⋀(V)`. -/
noncomputable def rev159 : R_159 →ₗ[ℚ] R_159 :=
  CliffordAlgebra.reverse (Q := (0 : QuadraticForm ℚ V_159))

theorem rev159_mul (x y : R_159) : rev159 (x * y) = rev159 y * rev159 x :=
  CliffordAlgebra.reverse.map_mul x y

theorem rev159_rev159 (x : R_159) : rev159 (rev159 x) = x :=
  CliffordAlgebra.reverse_reverse x

theorem rev159_g159 (i : ℕ) : rev159 (g159 i) = g159 i :=
  CliffordAlgebra.reverse_ι _

/-- A nonzero `x` survives left multiplication by some generator. -/
theorem exists_g159_mul_ne_zero {x : R_159} (hx : x ≠ 0) : ∃ i, g159 i * x ≠ 0 := by
  have hx' : rev159 x ≠ 0 := fun h => hx (by rw [← rev159_rev159 x, h, map_zero])
  obtain ⟨i, hi⟩ := exists_mul_g159_ne_zero hx'
  refine ⟨i, fun h => hi ?_⟩
  rw [← rev159_g159, ← rev159_mul, h, map_zero]

end DartLean
